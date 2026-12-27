import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s30701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154362794036) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 123158188081248) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 1071971067906097184) (lf 991349) (lf 991349))) (node (node (lf 684626317392527492) (lf 1026904284635758616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416508055) (lf 1144039658134208596) (lf 12416508055) (lf 12416508055)) (node (lf 50033349713947) (lf 1130525566220091472) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099733975230) (lf 8781587038866296668234) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14161240211) (lf 136350985551924) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922744) (lf 138001058430984) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474425509) (lf 8191020978444014092300) (lf 128108474425509) (lf 128108474425509)) (lf 3408169)) (node (node (lf 8043618171440365453450) (lf 1026932871938015284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028805) (lf 1130496975025029142) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261609002) (lf 7674539171474529533974) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506533))) (node (node (node (lf 1335429) (lf 13422362635) (lf 1335429) (lf 1335429)) (node (lf 1333122666856742920) (lf 126457259802696) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040714443) (lf 1130534359494672422) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 7674737338654227218470) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 1143997876692402200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 675614713043927048) (lf 14832853149) (lf 14832853149)) (lf 3326211)) (node (node (lf 85771907383428) (lf 13423181896) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 1130534357481406472) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 828753600296828940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351)) (node (node (lf 990895282651873420) (lf 119853881704500) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1044949476249747652) (lf 1130494776270176282) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735143) (lf 7674701301061115166742) (lf 8523735143) (lf 8523735143)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 15436177510) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 112157300260940) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 138002669437008) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056379) (lf 936859785516154954) (lf 2056379) (lf 2056379))) (node (node (lf 1187979) (lf 981890282352754716) (lf 1187979) (lf 1187979)) (node (lf 12953559227) (lf 9371981940512506298464) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479630) (lf 8560027915313891016712) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244303)) (node (node (lf 18143619768329) (lf 15302230116) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 1103509461450686476) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394310) (lf 6125012668180596998164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195211)) (node (node (lf 14966579355) (lf 12482936890) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 16443179040) (lf 120410416455883) (lf 120410416455883)) (node (lf 860241) (lf 101165404782618) (lf 860241) (lf 860241)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1008900884732313624) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 9372062994310682837068) (lf 16040583343) (lf 16040583343)) (node (lf 6510256201) (lf 1130525565414785092) (lf 6510256201) (lf 6510256201)) (node (lf 9445858999802391134396) (lf 8781541999571487998020) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14026940557) (lf 9371927859933582409756) (lf 14026940557) (lf 14026940557)) (node (lf 12953575583) (lf 1130480481410842632) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668560) (lf 8560181037701221892104) (lf 140752589668560) (lf 140752589668560)) (lf 3195163)) (node (node (lf 1269787) (lf 1117019162968784998) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 1103490770289606676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032805) (lf 7305793440084505690132) (lf 8121032805) (lf 8121032805)) (lf 3227993)) (node (node (lf 15235063971) (lf 1117004870659801164) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 1130496975964553252) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 8781650062872800903194) (lf 2023669) (lf 2023669)) (lf 85770967089180)))) (node (node (node (node (lf 548869) (lf 1008908577555300359) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 136352327729258) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 1103489671985922086) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 8560036937906308562980) (lf 2040053) (lf 2040053))) (node (node (lf 900803498022609030) (lf 1143997876692221976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12013854871) (lf 139646433312852) (lf 12013854871) (lf 12013854871)) (node (lf 12765696388194831515674) (lf 1130534362313244752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249067233)) (node (node (lf 46731190542357) (lf 1026922981165400122) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 1130511267736879112) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 8559964867118130970636) (lf 130307497435301) (lf 130307497435301)) (lf 3195179)) (node (node (lf 18143888236557) (lf 119852807913524) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416009) (lf 1103489670912180246) (lf 5436416009) (lf 5436416009)) (node (lf 7315742821) (lf 936831191234117654) (lf 7315742821) (lf 7315742821)) (lf 3391851))) (node (node (node (lf 1335431) (lf 1117004866834595916) (lf 1335431) (lf 1335431)) (node (lf 1342130965958639626) (lf 981894677043822664) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1712209) (lf 1130512369530224682) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284712) (lf 7674728333653995716650) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 95118293082253) (lf 1026915283510263836) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576115755) (lf 15435907174) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 7231799291609604079624) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 112161729445964) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55530505183301) (lf 1130488178260787212) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 8560181039900245147660) (lf 135805726957799) (lf 135805726957799)) (lf 3547567)) (node (node (lf 2214846491) (lf 1117018059967332404) (lf 2214846491) (lf 2214846491)) (node (lf 1044949476249747592) (lf 1130511268944838682) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438291535) (lf 8560172038198548529174) (lf 69826438291535) (lf 69826438291535)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 126457528238156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 138004682702958) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 1071971072872398928) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 900805693018800156) (lf 1695889) (lf 1695889)) (node (lf 12953559197) (lf 1117018059967381604) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621381278) (lf 7674593206973476683784) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3178773)) (node (node (lf 2214797333) (lf 17047060606) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 1130485979774369812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 738671705165398036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 999903581552459926) (lf 981886980462428218) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 981897982156300426) (lf 138001863180320) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 1071941381091754010) (lf 958547) (lf 958547)) (lf 3506559))) (node (node (node (lf 188423) (lf 102264782405656) (lf 188423) (lf 188423)) (node (lf 1532083) (lf 15435874388) (lf 1532083) (lf 1532083)) (node (lf 5704851481) (lf 1130514570432561222) (lf 5704851481) (lf 5704851481)) (node (lf 69826438225983) (lf 8781587035567761784900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 9371981903129110954012) (lf 1812111379) (lf 1812111379)) (node (lf 12819325103) (lf 1130485978969063432) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323)) (lf 3440925)) (node (node (lf 85231410240267290920763402) (lf 1144050656337707128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453701) (lf 1103503964429336596) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 8560181044298291658772) (lf 128108608659657) (lf 128108608659657)) (lf 3473755)) (node (node (lf 15235113123) (lf 136352327729236) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301381) (lf 1103490771363348516) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 127555697704992) (lf 2007219) (lf 2007219)) (lf 102266125213754)))) (node (node (node (node (lf 548875) (lf 1572875) (lf 548875) (lf 548875)) (node (lf 7046750245) (lf 9150503904843137646664) (lf 7046750245) (lf 7046750245)) (node (lf 7449731143) (lf 1103492970520854566) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 126454038577176) (lf 352267) (lf 352267)) (node (lf 855785096216887446) (lf 14630600794) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (lf 17248821441)) (node (node (lf 83418980732527781374738436) (lf 109964049088584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 1130514566271811592) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7674539165976971395084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 136347495596084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 110514274869385) (lf 1103496267982045206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 7674611229068567592982) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 1597579) (lf 1138772) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 9150611991234194735176) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223433) (lf 1130531061228175402) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410180968632) (lf 8781541985277836836906) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 112710479093893) (lf 1116978477548339228) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104749883086422042) (lf 17046683754) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 747672307484590088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217)) (node (node (lf 10268893331) (lf 1117004869317623884) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 1103473177566429196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 675621310113693716) (lf 135805324288167) (lf 135805324288167)) (lf 3260741)) (node (node (lf 2080595991) (lf 981890284366020666) (lf 2080595991) (lf 2080595991)) (node (lf 58829174317131) (lf 1130525562596212762) (lf 58829174317131) (lf 58829174317131)) (node (lf 139654017630382) (lf 8781541974282720559126) (lf 139654017630382) (lf 139654017630382)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 702645110390882328) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 9150593979034708475980) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6107603027) (lf 1103496270666399806) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 7674737351848366751806) (lf 2105565) (lf 2105565))) (node (node (lf 1302663) (lf 10469670940) (lf 1302663) (lf 1302663)) (node (lf 1432213954964701214) (lf 1144050653250650218) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6510338081) (lf 1044936277747367944) (lf 6510338081) (lf 6510338081)) (lf 3326229)) (node (node (lf 101715094462613) (lf 1144034163663290458) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027628456416746422278) (lf 1103472078591655956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274597) (lf 1044916484389994516) (lf 7047274597) (lf 7047274597)) (lf 3244369)) (node (node (lf 1297089471455674392) (lf 9371981919621785370682) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 44535388921925) (lf 134704133701664) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 8781415875692177211418) (lf 974899) (lf 974899)) (lf 837753102634795032))) (node (node (node (lf 1237127) (lf 105563317682200) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 1008926169741606996) (lf 12550824083) (lf 12550824083)) (node (lf 8120967193) (lf 1103509465343000646) (lf 8120967193) (lf 8120967193)) (node (lf 14093884496544365527102) (lf 8781560015069509140550) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 109962706092084) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866527) (lf 137997836353544) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (lf 3211553)) (node (node (lf 102815008792731) (lf 123158187999284) (lf 102815008792731) (lf 102815008792731)) (node (lf 5436416071) (lf 1130534358286712852) (lf 5436416071) (lf 5436416071)) (node (lf 136355080093896) (lf 8781559987581718446100) (lf 136355080093896) (lf 136355080093896)) (lf 3277151)) (node (node (lf 125905692565667) (lf 15436611686) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 1044942872669356064) (lf 2023603) (lf 2023603)) (lf 125355869397092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844280247222279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303113) (lf 1144024264971288648) (lf 303113) (lf 303113)) (node (lf 14966989007) (lf 1130525563401519142) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 999900283486847014) (lf 2040055) (lf 2040055))) (node (node (lf 1400971) (lf 8412724187497681911832) (lf 1400971) (lf 1400971)) (node (lf 1107989974287171734) (lf 126458870415456) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029609626) (lf 6051198663690790535176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 702645114753925252) (lf 12886311018) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13624729795) (lf 1130525561388253192) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 936825693675978764) (lf 61029942616103) (lf 61029942616103)) (lf 3506485)) (node (node (lf 103914386137229) (lf 15435874356) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107132035269) (lf 1130531059885998102) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 15033171979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1144024264971468872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 134703463465030) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 1044942878038360132) (lf 1007707) (lf 1007707))) (node (node (lf 7526974222789667537028) (lf 837755299711893532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9224227824150620029082) (lf 1035947768177016922) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 828752500516749320) (lf 140202833862875) (lf 140202833862875)) (lf 3260685)) (node (node (lf 1253401) (lf 11543593044) (lf 1253401) (lf 1253401)) (node (lf 125907571876035) (lf 1130511268005314572) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7674521155976508391444) (lf 127008828350631) (lf 127008828350631)) (lf 3227975)) (node (node (lf 6375596055) (lf 1144019870951653434) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 137999715434528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712428351662) (lf 8781587010278994346006) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 9150287705672744402968) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 9150621000632472748108) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1130534361105285182) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 8560199081786545356862) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 106115691405487) (lf 138001997799494) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 8191237149027105013768) (lf 141302345490641) (lf 141302345490641)) (lf 3277079)) (node (node (lf 84122707067016) (lf 1144037462198173792) (lf 84122707067016) (lf 84122707067016)) (node (lf 12027736546106338197510) (lf 1130496974890811412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032807) (lf 999900282278887444) (lf 8121032807) (lf 8121032807)) (lf 3490133)) (node (node (lf 2886000675) (lf 13423345736) (lf 2886000675) (lf 2886000675)) (node (lf 12249124497688531386436) (lf 134705744511008) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091)) (lf 1026904286984699928))) (node (node (node (lf 4899020805) (lf 9371846792941266337816) (lf 4899020805) (lf 4899020805)) (node (lf 1387172460461588500) (lf 123152416637012) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449651839000) (lf 1130517869235929162) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 141304358756543) (lf 8781650087062056714310) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403111059) (lf 119858310889524) (lf 10403111059) (lf 10403111059)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304280644) (lf 7231790286609372577804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326241)) (node (node (lf 120409073868947) (lf 13422362676) (lf 120409073868947) (lf 120409073868947)) (node (lf 4899528713) (lf 1103472078725873686) (lf 4899528713) (lf 4899528713)) (node (lf 61030076801099) (lf 8781650059574266019860) (lf 61030076801099) (lf 61030076801099)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 1008926176184107098) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 1103512761596231716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 1071965570347876384) (lf 1859795) (lf 1859795)) (lf 136350985674872))))) (node (node (node (node (node (lf 90117) (lf 123154631229492) (lf 90117) (lf 90117)) (node (lf 1324114368157466630) (lf 1117015865776078944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436465223) (lf 101166210834470) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1071978764487606304) (lf 958565) (lf 958565))) (node (node (lf 7379382255801213173892) (lf 1035911484024717336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16577405095) (lf 126450951569492) (lf 16577405095) (lf 16577405095)) (node (lf 12765696389844703002698) (lf 1103509466014089296) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099197104318) (lf 8560289160376162697290) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7748434236364146507923) (lf 139649520484404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441906360) (lf 1103486371437723656) (lf 140750441906360) (lf 140750441906360)) (node (lf 125909316706469) (lf 8559955859918876213260) (lf 125909316706469) (lf 125909316706469)) (lf 3457321)) (node (node (lf 8043618172539877081226) (lf 1117004865827602484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4899512329) (lf 134702523662358) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261412394) (lf 8559982887014198624278) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539301))) (node (node (node (lf 1597573) (lf 13422911560) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 13422641224) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 138001058709546) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 8560181054193896308774) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9887797112474035109892) (lf 94568469397532) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 136902151184537) (lf 15301689444) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 6051207670890045292552) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 85772108734596) (lf 981894681473007688) (lf 85772108734596) (lf 85772108734596)) (node (lf 8338874188302428700867) (lf 1103463281961631756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 1044936278015803404) (lf 131407277777123) (lf 131407277777123)) (lf 3277119)) (node (node (lf 8117414155484147122316) (lf 123152416636980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 936859236700815496) (lf 1130496975293464602) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735119) (lf 8560145016600784257046) (lf 8523735119) (lf 8523735119)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 1117004865827668044) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 138003608961118) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 208915397509228) (lf 1044946176573243466) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1187975) (lf 105563586117660) (lf 1187975) (lf 1187975)) (node (lf 12685107373) (lf 1144037459111002208) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260687)) (node (node (lf 2214797335) (lf 15436447846) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311429) (lf 1103512759985618956) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244363)) (node (node (lf 12819095703) (lf 1116994970223018042) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 16845832224) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657385143260479568) (lf 855768595756744730) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 10200973336) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 14630469716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967253) (lf 1103509465208782916) (lf 8120967253) (lf 8120967253)) (node (lf 2089087) (lf 7674755369545411149892) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 9150593952646429409308) (lf 14026940553) (lf 14026940553)) (node (lf 17114341567) (lf 1103463281693196296) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652176) (lf 7674755336560062316552) (lf 140752589652176) (lf 140752589652176)) (lf 3244315)) (node (node (lf 50031738724379) (lf 1144040760733057126) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177416278150) (lf 1130512368053829652) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 991337) (lf 7674728321559367811092) (lf 991337) (lf 991337)) (lf 3277145)) (node (node (lf 11476983971) (lf 1572948) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 134702523777060) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056437) (lf 747687700647411744) (lf 2056437) (lf 2056437)) (lf 85770967351324)))) (node (node (node (node (lf 155655) (lf 1116994971229945914) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 139650862661738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1130511269750145062) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1044936279626416164) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (node (lf 12819161239) (lf 1144050653250650196) (lf 12819161239) (lf 12819161239)) (node (lf 122610379350171) (lf 1130534363252768862) (lf 122610379350171) (lf 122610379350171)) (lf 17249067201)) (node (node (lf 46732801155093) (lf 102266124976186) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 8781325796003048243212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260715)) (node (node (lf 15944730714125) (lf 123151745450036) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028745) (lf 1130511268676403222) (lf 7047028745) (lf 7047028745)) (node (lf 7315742797) (lf 1044917583901622294) (lf 7315742797) (lf 7315742797)) (lf 3441003))) (node (node (node (lf 1597575) (lf 688135) (lf 1597575) (lf 1597575)) (node (lf 1342130966965346314) (lf 1008916274808094792) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510223439) (lf 1130514568553513002) (lf 6510223439) (lf 6510223439)) (node (lf 9445854497302812360888) (lf 8781532978078582079530) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112710479126669) (lf 94568469839900) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 7305586267904576503816) (lf 69825498701915) (lf 69825498701915)) (lf 3211529)) (node (node (lf 1252013892092182534) (lf 1008918478260535372) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 55531042054213) (lf 137998104789004) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8781541968785162420236) (lf 131407277777095) (lf 131407277777095)) (lf 3178821)) (node (node (lf 2214846487) (lf 139646433312820) (lf 2214846487) (lf 2214846487)) (node (lf 1044949476249731208) (lf 1130512368456482842) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773452495) (lf 8781532967083465801750) (lf 140203773452495) (lf 140203773452495)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 1117015860944044039) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 13691076684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322158224) (lf 1130511271360757822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 1044957171689521246) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 109961632350236) (lf 1302667) (lf 1302667)) (node (lf 12684992669) (lf 1117019159479009382) (lf 12684992669) (lf 12684992669)) (node (lf 1144036915530023070) (lf 8560036922513145774088) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195157)) (node (node (lf 1677893641) (lf 1008926174841929818) (lf 1677893641) (lf 1677893641)) (node (lf 1026932878448541828) (lf 1130488178797658132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 747678904554356756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 1297054836638056472) (lf 9371927876426256826426) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 981896882577490058) (lf 134703462531104) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 828753601236353050) (lf 1007735) (lf 1007735)) (lf 702645113813434392))) (node (node (node (lf 319495) (lf 837753100688637976) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 868436) (lf 1466531) (lf 1466531)) (node (lf 8120868889) (lf 1103496271203270726) (lf 8120868889) (lf 8120868889)) (node (lf 14093884496544902529118) (lf 8781650085962545086532) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 1116978477548781596) (lf 1812127763) (lf 1812127763)) (node (lf 12819325087) (lf 1103466580228128776) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 109964048269364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528773) (lf 1103509461987557396) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 8781541973183208931348) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 14631305306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 1103492970386636836) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 936853181466918944) (lf 2056439) (lf 2056439)) (lf 11543830612)))) (node (node (node (node (lf 286739) (lf 1573003) (lf 286739) (lf 286739)) (node (lf 319497) (lf 13422461000) (lf 319497) (lf 319497)) (node (lf 7449862223) (lf 1130514568285077542) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 891813892429758502) (lf 8523800679) (lf 8523800679))) (node (node (lf 614411) (lf 10201415704) (lf 614411) (lf 614411)) (node (lf 1107989974287270054) (lf 136354072559706) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 5534689829625983565832) (lf 120410684874907) (lf 120410684874907)) (lf 1157564758855778496)) (node (node (lf 83418980840614172431630340) (lf 12886310996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13624713411) (lf 1103496267042521096) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041038983332) (lf 8559982881516640485388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391797)) (node (node (lf 86322065875085) (lf 139646433132596) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035271) (lf 1130517865746268182) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 8560054944608236683286) (lf 15906676941) (lf 15906676941)) (lf 3375473))) (node (node (node (lf 1335443) (lf 123154362794068) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1035937872572366920) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292552) (lf 1130534359763107882) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056315) (lf 7674755355251759988778) (lf 2056315) (lf 2056315))) (node (node (lf 112711552835717) (lf 864793393505976348) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932668928030) (lf 101164196823048) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178765)) (node (node (lf 10671562903) (lf 1409108) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 1130494775330652172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 828744804740546580) (lf 128108608413863) (lf 128108608413863)) (lf 3342661)) (node (node (lf 4228112411) (lf 1008911882130292794) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1130531060154433562) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 8560199059796312801302) (lf 131407076245678) (lf 131407076245678)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1026932872340865100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 1130517868430622782) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 8560181067388035842110) (lf 2105533) (lf 2105533))) (node (node (lf 1433735) (lf 85769021194268) (lf 1433735) (lf 1433735)) (node (lf 174830805049374) (lf 137997837049864) (lf 174830805049374) (lf 174830805049374)) (node (lf 53332689952801) (lf 1071957875511640072) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)) (node (node (lf 101715094462601) (lf 1026943871886327904) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217785703672605851654) (lf 1130493676355878932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 6125057704176870785044) (lf 8121032807) (lf 8121032807)) (lf 3260753)) (node (node (lf 1297089471455658008) (lf 1144016568390074426) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 44535388921869) (lf 138002668584992) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 936849887898239002) (lf 1007715) (lf 1007715)) (lf 918817895927611416))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (node (lf 1387172460461703204) (lf 119853881704532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120770585) (lf 1130531063107223622) (lf 8120770585) (lf 8120770585)) (node (lf 141304358953183) (lf 8191291226307494019142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10403094675) (lf 112161729380404) (lf 10403094675) (lf 10403094675)) (node (lf 17114325167) (lf 1103472077786349576) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (lf 3244321)) (node (node (lf 102814874558611) (lf 12885770292) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729796874311) (lf 1130488178931875862) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080077512) (lf 8560226080294565445652) (lf 136355080077512) (lf 136355080077512)) (lf 3318163)) (node (node (lf 125905692565637) (lf 1572970) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132676) (lf 1103503965503078436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 1071964470836232224) (lf 2056419) (lf 2056419)) (lf 126455381024870)))) (node (node (node (node (lf 1106053) (lf 109956800512007) (lf 1106053) (lf 1106053)) (node (lf 860197) (lf 119860189937736) (lf 860197) (lf 860197)) (node (lf 16040730831) (lf 1103509463195516966) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 1044936279760633894) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 8486511163792654336024) (lf 1663115) (lf 1663115)) (node (lf 1107989973884518550) (lf 15033253984) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224362949183415074970) (lf 828743704423596040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3219847)) (node (node (lf 702645114753925252) (lf 136352328155256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 14161600707) (lf 1103509461182251016) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 999876089398689804) (lf 57731273252903) (lf 57731273252903)) (lf 3522869)) (node (node (lf 846763051944411276) (lf 868404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912455598217) (lf 1130534358420930582) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 1044936278686892054) (lf 7449960551) (lf 7449960551)) (lf 3482023))) (node (node (node (lf 1089541) (lf 15033524320) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 13690896460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085556937) (lf 138001998348358) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 936857586492899398) (lf 1007675) (lf 1007675))) (node (node (lf 7527046280383705464964) (lf 9150422815860589019164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9224227824150619963546) (lf 1117012562409242714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195679) (lf 7231862342004387381256) (lf 123710025195679) (lf 123710025195679)) (lf 3326221)) (node (node (lf 18143619768341) (lf 136350985551956) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 1130512367516958732) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 8559964871516177481748) (lf 135805726941383) (lf 135805726941383)) (lf 3260743)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 137999849668640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944145) (lf 8560289131788860375062) (lf 7449944145) (lf 7449944145)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 837764098891923480) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 9371981929517390020684) (lf 16040452267) (lf 16040452267)) (node (lf 119860928987282) (lf 1103490773510832196) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941725) (lf 8781587032269226901566) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (node (lf 106115691405471) (lf 138003608412254) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958095056) (lf 8560172030501967134728) (lf 123709958095056) (lf 123709958095056)) (lf 3293463)) (node (node (lf 101165338640532) (lf 125355869159524) (lf 101165338640532) (lf 101165338640532)) (node (lf 127007083520195) (lf 134702523645972) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 1044936278552674324) (lf 8121032805) (lf 8121032805)) (lf 3539285)) (node (node (lf 11208532131) (lf 1144024269400817736) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 138004682096672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811059) (lf 8560181047596826542106) (lf 811059) (lf 811059)) (lf 1116976279532273688))) (node (node (node (lf 9740205143286557491204) (lf 112160387203096) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416606375) (lf 1144037459110920276) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 1130525565817438282) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 8781695123058330501190) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 123156845822004) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 1103475376321282056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304280612) (lf 7305577262904345001996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 112155823800372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729259986953) (lf 1130493676490096662) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 8781695095570539806740) (lf 61030076604459) (lf 61030076604459)) (lf 3391845)) (node (node (lf 125355399856260) (lf 119859653197914) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 1130534359360454692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 936859778536783904) (lf 1859763) (lf 1859763)) (lf 136350985707640))))) (node (node (node (node (node (lf 155653) (lf 136348502523956) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 1144037463540351072) (lf 127005338427555) (lf 127005338427555)) (node (lf 6376005711) (lf 138001058676774) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 828753601907441700) (lf 958549) (lf 958549))) (node (node (lf 900799099506311300) (lf 83569997938712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819259559) (lf 1144040757645852756) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844703002650) (lf 1130531063778312272) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9408965512754617893054) (lf 8781695125257353756746) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1220629) (lf 105565599924282) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1130507969201946632) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 8781316788803793485836) (lf 130307766132901) (lf 130307766132901)) (lf 3522857)) (node (node (lf 1286173) (lf 1144026463994478644) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 138001058545686) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 101165136347158) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383))) (node (node (node (lf 1138823) (lf 1117002667811340360) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 1130507971483648042) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 8781650069469870669862) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1207006482449645572) (lf 105564660269084) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136352328261784) (lf 136354743648356) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101304989) (lf 6124994647185017716744) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 1237015) (lf 1117002670294368328) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1130484879725854732) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 8560145011103226118156) (lf 128108608643271) (lf 128108608643271)) (lf 3309887)) (node (node (lf 990895282651824268) (lf 1117015860944044084) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8560226109437932765320) (lf 138001058578458) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438324327) (lf 8781505945485701529622) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 134705745166440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 999913478834339920) (lf 2105595) (lf 2105595))) (node (node (lf 1302673) (lf 1116998271174115356) (lf 1302673) (lf 1302673)) (node (lf 12685107357) (lf 9372063005305799114848) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621479582) (lf 7231871349203642138632) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293455)) (node (node (lf 1677910025) (lf 1409130) (lf 1677910025) (lf 1677910025)) (node (lf 1026932878649893058) (lf 1130534357749841932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 8559982885914686996500) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342667)) (node (node (lf 14966579351) (lf 12483117114) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 138001460477984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 936833390257373210) (lf 974965) (lf 974965)) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 83569997676568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 15033172052) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 1103512763743715396) (lf 6510256153) (lf 6510256153)) (node (lf 69826975227967) (lf 8560199085085080240196) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1204243) (lf 9150611967044938924060) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 1130484879457419272) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 50031738740763) (lf 136350985551978) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177349128326) (lf 1130514567077117972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860233) (lf 8781532965983954173972) (lf 860233) (lf 860233)) (lf 3342681)) (node (node (lf 15235080355) (lf 126456722931796) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 101166210138144) (lf 2007267) (lf 2007267)) (lf 1116978478555529244)))) (node (node (node (node (lf 155659) (lf 1572871) (lf 155659) (lf 155659)) (node (lf 319525) (lf 1144050657679884408) (lf 319525) (lf 319525)) (node (lf 7449731147) (lf 1103490771497566246) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 106507) (lf 123155503644696) (lf 106507) (lf 106507)) (node (lf 16577454231) (lf 123159932829786) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066955) (lf 1103512766159634536) (lf 122610245066955) (lf 122610245066955)) (lf 17249018081)) (node (node (lf 46732801187861) (lf 1116994973712973882) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 1130512367248523272) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 6051225687487578062860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309867)) (node (node (lf 18143888187405) (lf 126450682986548) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912455614661) (lf 1130512368188047382) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 1071939182068498454) (lf 893029) (lf 893029)) (lf 3457387))) (node (node (node (lf 1204363) (lf 1106004) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 9150593976835685220424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436448841) (lf 1130517867088445482) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315284664) (lf 7674737340853250474026) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112711552868493) (lf 1116987276057837596) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576050203) (lf 139653412798566) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026382) (lf 8559964864919107715080) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227913)) (node (node (lf 1252017190694215686) (lf 1026932876770050124) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 55531042086981) (lf 1103472078054785036) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 8191291194421656813580) (lf 131407277777063) (lf 131407277777063)) (lf 3195205)) (node (node (lf 4228128799) (lf 1144050653250650164) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 1130514567479771162) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 7674737329858134196246) (lf 140203773452463) (lf 140203773452463)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 136353133035596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1008921229187940496) (lf 1130512370872401982) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 7674728344649111994430) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 8043681221830785957916) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 1144040757645885542) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 828755799051681800) (lf 1843297) (lf 1843297)) (lf 3227925)) (node (node (lf 2214797321) (lf 119858311020634) (lf 2214797321) (lf 2214797321)) (node (lf 1026932878649892996) (lf 134700106776596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 101165002129428) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 10625756950164884652056) (lf 1026922976736215098) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 981897982089117834) (lf 138001997414432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 8191120065332397817882) (lf 974947) (lf 974947)) (lf 94568201642008))) (node (node (node (lf 581639) (lf 12886147096) (lf 581639) (lf 581639)) (node (lf 1466515) (lf 16643981396) (lf 1466515) (lf 1466515)) (node (lf 8120967241) (lf 1130517868967493702) (lf 8120967241) (lf 8120967241)) (node (lf 14093884496544902529086) (lf 7674755370644922777670) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 1144000075715657756) (lf 3422773267) (lf 3422773267)) (node (lf 17114325179) (lf 1130488177992351752) (lf 17114325179) (lf 17114325179)) (node (lf 15369789635) (lf 666609712812425228) (lf 15369789635) (lf 15369789635)) (lf 3522845)) (node (node (lf 85232590957989897477251082) (lf 12885590068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 7674755343157132083220) (lf 136904835899593) (lf 136904835899593)) (lf 3162463)) (node (node (lf 1351717) (lf 15033958496) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1130514568150859812) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 936856480001851424) (lf 2023651) (lf 2023651)) (lf 1409163)))) (node (node (node (node (lf 548883) (lf 123158187999243) (lf 548883) (lf 548883)) (node (lf 860199) (lf 109958277005384) (lf 860199) (lf 860199)) (node (lf 14027448523) (lf 1103496269055787046) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 909828290939273254) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155211) (lf 136349643374616) (lf 1155211) (lf 1155211)) (node (lf 1107989974287270038) (lf 139652607492186) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675210) (lf 5682263782215928414216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 86321931657363) (lf 1573036) (lf 86321931657363) (lf 86321931657363)) (node (lf 14161584323) (lf 1130517864806744072) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 738667307118886924) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 103914386186389) (lf 15033172020) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912455614601) (lf 1130525562327777302) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 8781415873493153955862) (lf 15906676909) (lf 15906676909)) (lf 3408241))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 9371981927318366765128) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912858317001) (lf 138001461477438) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 8560199070791429079082) (lf 1040507) (lf 1040507))) (node (node (lf 112711552966797) (lf 7527109337371195686940) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 1008926170412744794) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357382577569822) (lf 936823494652723208) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195149)) (node (node (lf 10671546515) (lf 119858310889556) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943860034904068) (lf 1130496974353940492) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 7010438369321756573716) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)) (node (node (lf 6375596059) (lf 105565599383610) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654017433774) (lf 8191291199919214952470) (lf 139654017433774) (lf 139654017433774)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 8264843990133075312664) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 9150611993433217990732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107586579) (lf 1130525565012131902) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 8781541996272953114686) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 1116978477548601372) (lf 1695879) (lf 1695879)) (node (lf 1432213954964701214) (lf 137999716098084) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393)) (lf 3211543)) (node (node (lf 101715094446217) (lf 123156845903968) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736542807803314182) (lf 1103473178103300116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 828753600833699860) (lf 7047274569) (lf 7047274569)) (lf 3342673)) (node (node (lf 1335331) (lf 9372062984415078187066) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 134705073340448) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 1044936278955327514) (lf 1007699) (lf 1007699)) (lf 83571944095768))) (node (node (node (lf 1630343) (lf 8043681219631762702360) (lf 1630343) (lf 1630343)) (node (lf 1387172460461703188) (lf 1026943867054456916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549291054011318296) (lf 1103512763877933126) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358953151) (lf 8560226107782356140102) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013707411) (lf 11543412788) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 1130493675550572552) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 120407060603027) (lf 136352327729204) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453641) (lf 134700240994326) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 8781587009179482718228) (lf 61030211084363) (lf 61030211084363)) (lf 3342687)) (node (node (lf 94569074278532) (lf 16644571256) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 1130525563267301412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 936857579513495584) (lf 2056403) (lf 2056403)) (lf 11543830634)))) (node (node (node (node (lf 1138821) (lf 13422362631) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 123158724870216) (lf 7046733833) (lf 7046733833)) (node (lf 13893198023) (lf 1130531060959739942) (lf 13893198023) (lf 13893198023)) (node (lf 2089207) (lf 1071957877524906022) (lf 2089207) (lf 2089207))) (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (node (lf 12953526425) (lf 136354475212896) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 7231790284410349322248) (lf 15101305051) (lf 15101305051)) (lf 3252619)) (node (node (lf 85772108734610) (lf 139650863038590) (lf 85772108734610) (lf 85772108734610)) (node (lf 15235342531) (lf 1130531058946473992) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 1044912086343483404) (lf 65428391780423) (lf 65428391780423)) (lf 3359035)) (node (node (lf 990878240020267148) (lf 16643981364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595131529) (lf 137999044313114) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735147) (lf 7231979443291280621590) (lf 8523735147) (lf 8523735147)) (lf 3359091))) (node (node (node (lf 872488965) (lf 15301959780) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 1008918473160163404) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724066449) (lf 138002266783818) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089211) (lf 1044943977549987910) (lf 2089211) (lf 2089211))) (node (node (lf 647199) (lf 900825489059938332) (lf 647199) (lf 647199)) (node (lf 9224218816401005428890) (lf 1144034160576118874) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862863) (lf 7305649318299359805448) (lf 140202833862863) (lf 140202833862863)) (lf 3162383)) (node (node (lf 13745439023113) (lf 139649520484436) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 1130514566540247052) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 8781325800401094754324) (lf 135805726941351) (lf 135805726941351)) (lf 3342663)) (node (node (lf 10671579287) (lf 112162668904506) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 134701583253536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909417) (lf 8781695096670051434518) (lf 909417) (lf 909417)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 11543969816) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 1117004865827848268) (lf 12819226791) (lf 12819226791)) (node (lf 5704818709) (lf 1130512371275055172) (lf 5704818709) (lf 5704818709)) (node (lf 1941693) (lf 7674737355146901635140) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 10469851164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 140200686117051) (lf 138004682154094) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589668572) (lf 7674737322161552801800) (lf 140752589668572) (lf 140752589668572)) (lf 3326231)) (node (node (lf 101165338640520) (lf 1117018063457157220) (lf 101165338640520) (lf 101165338640520)) (node (lf 927851487757353094) (lf 138001058529300) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047258185) (lf 7674701299961603538964) (lf 7047258185) (lf 7047258185)) (lf 3178841)) (node (node (lf 11476967587) (lf 13691781196) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 1103473179177041956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 679987) (lf 8781541976481743814682) (lf 679987) (lf 679987)) (lf 1143997877296545816))) (node (node (node (lf 110511187370117) (lf 10201235480) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819308711) (lf 1035953265466703956) (lf 12819308711) (lf 12819308711)) (node (lf 52232909905995) (lf 1130534361910591562) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099734106334) (lf 8191291228506517274698) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161207443) (lf 125355869110324) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231151800) (lf 1130496974085505032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076771388835266596) (lf 7453151215494289850380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 13690830900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436416069) (lf 1103473178237517846) (lf 5436416069) (lf 5436416069)) (node (lf 58830516477995) (lf 693636808134836246) (lf 58830516477995) (lf 58830516477995)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 1144034165005467738) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 1130496976098770982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 999913472794427424) (lf 1728691) (lf 1728691)) (lf 9060384820))))) (node (node (node (node (node (lf 286725) (lf 102263641767994) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 1144040762075234406) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1130507971215212582) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 7305658340891777351716) (lf 958517) (lf 958517))) (node (node (lf 900803497552822404) (lf 1116976278525345816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819259543) (lf 136347495776340) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844702937114) (lf 1103512764549021776) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067257) (lf 8781650092559614853200) (lf 17249067257) (lf 17249067257))) (node (node (lf 29139004497941) (lf 918836590108311610) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749)) (lf 3162411)) (node (node (lf 18143888236565) (lf 688180) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047094345) (lf 1130507970141470742) (lf 7047094345) (lf 7047094345)) (node (lf 893035) (lf 855766396733489174) (lf 893035) (lf 893035)) (lf 3359083))) (node (node (node (lf 1204359) (lf 112159246417996) (lf 1204359) (lf 1204359)) (node (lf 1342104577679573002) (lf 139651399532616) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16040845519) (lf 1130511270018580522) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 7674701312056231444522) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1207006483456303114) (lf 94568469659676) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 828744803935240200) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 1144024268058640456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 46734412161093) (lf 1130485979237498892) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239)) (lf 3350935)) (node (node (lf 1302559) (lf 1144037459110920244) (lf 1302559) (lf 1302559)) (node (lf 1044945627757707400) (lf 1130507970409906202) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324303) (lf 7674728322658879438870) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 125358016593996) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 134706147819630) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 1044949475108126800) (lf 2056429) (lf 2056429))) (node (node (lf 1433745) (lf 1144019868938387484) (lf 1433745) (lf 1433745)) (node (lf 12953559213) (lf 9150621013826612281444) (lf 12953559213) (lf 12953559213)) (node (lf 9371954918371161129118) (lf 7305658325498614562824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326223)) (node (node (lf 18143619751945) (lf 16644407416) (lf 18143619751945) (lf 18143619751945)) (node (lf 918844288368394372) (lf 1103464382010146836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 8781343814799604269076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375437)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 134703328296992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 1044919782924877850) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 73735) (lf 1116976278525083672) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 15301640276) (lf 3959857203) (lf 3959857203)) (node (lf 8120868937) (lf 1130534361507938372) (lf 8120868937) (lf 8120868937)) (node (lf 69826975096895) (lf 8560226106682844512324) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 1103464381204840456) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 8560226073697495678984) (lf 7181475939) (lf 7181475939)) (lf 3293467)) (node (node (lf 50031738707987) (lf 139649520484458) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 1130517865612050452) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 7674737328758622568468) (lf 136904835916005) (lf 136904835916005)) (lf 3359067)) (node (node (lf 12013887651) (lf 12885770324) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1130511269615927332) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 891803990382395424) (lf 2007251) (lf 2007251)) (lf 11543830580)))) (node (node (node (node (lf 286731) (lf 1572999) (lf 286731) (lf 286731)) (node (lf 2617548809) (lf 112163608428616) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 1130512369261789222) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 125354526933016) (lf 221195) (lf 221195)) (node (lf 16577257623) (lf 125358956118106) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066907) (lf 1130534363923857512) (lf 122610245066907) (lf 122610245066907)) (lf 17249018049)) (node (node (lf 83417800140907063963435012) (lf 1144016571477246010) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6644359235) (lf 1103492968507588616) (lf 6644359235) (lf 6644359235)) (node (lf 9003056068993060733092) (lf 828747003226963980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326251)) (node (node (lf 1279039888305635348) (lf 7114227764) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128106595147973) (lf 1130514567211335702) (lf 128106595147973) (lf 128106595147973)) (node (lf 893005) (lf 828753600967917590) (lf 893005) (lf 893005)) (lf 3506539))) (node (node (node (lf 1335435) (lf 688139) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 9371954905720602493000) (lf 96218878664867) (lf 96218878664867)) (node (lf 6510223437) (lf 1130525563669954602) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933496) (lf 8560181056392919564330) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95118293049477) (lf 1144008873822109724) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104751532957909018) (lf 16643981418) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 738665108095631368) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260681)) (node (node (lf 1252017190627065862) (lf 112161729626188) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97926090784102505085681668) (lf 1130493675819008012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 8560226075896518934540) (lf 135805324288199) (lf 135805324288199)) (lf 3227973)) (node (node (lf 6375612447) (lf 12886425658) (lf 6375612447) (lf 6375612447)) (node (lf 50033081294923) (lf 1130517866014703642) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654017630414) (lf 8560181045397803286550) (lf 139654017630414) (lf 139654017630414)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 774704908015468568) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 139651667968076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1130514569895690302) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 8781532989073698357310) (lf 2105581) (lf 2105581))) (node (node (lf 1695883) (lf 112160655638556) (lf 1695883) (lf 1695883)) (node (lf 174826577149982) (lf 9372063008604333998182) (lf 174826577149982) (lf 174826577149982)) (node (lf 6510338129) (lf 909828288926007304) (lf 6510338129) (lf 6510338129)) (lf 3277077)) (node (node (lf 84122774184073) (lf 1117012565899018330) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 137998641659924) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 936830091722489876) (lf 7047274597) (lf 7047274597)) (lf 3211601)) (node (node (lf 1297089471455674396) (lf 1035930175990972474) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1679437) (lf 138002265882656) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8560054946807259938842) (lf 974931) (lf 974931)) (lf 83571943833624))) (node (node (node (lf 1122439) (lf 1008911879848591384) (lf 1122439) (lf 1122439)) (node (lf 12550824099) (lf 17046683732) (lf 12550824099) (lf 12550824099)) (node (lf 6510157849) (lf 1130525565549002822) (lf 6510157849) (lf 6510157849)) (node (lf 14093884496544902398014) (lf 8560199086184591867974) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570256915) (lf 9372062967922403770396) (lf 5570256915) (lf 5570256915)) (node (lf 140200551866543) (lf 134699301470216) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 1572916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 40136939708425) (lf 1103512760522489876) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 8560199058696801173524) (lf 136355080093924) (lf 136355080093924)) (lf 3211615)) (node (node (lf 6778429477) (lf 15302393956) (lf 6778429477) (lf 6778429477)) (node (lf 130306155323533) (lf 1103496268921569316) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 999906875724562464) (lf 2023635) (lf 2023635)) (lf 123156846141536)))) (node (node (node (node (lf 548899) (lf 12885770247) (lf 548899) (lf 548899)) (node (lf 7046750217) (lf 1117002666804412488) (lf 7046750217) (lf 7046750217)) (node (lf 14027448519) (lf 1130517866820010022) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 936849888703545382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 139648178307096) (lf 1269899) (lf 1269899)) (node (lf 1107986675349635222) (lf 125359358771296) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675162) (lf 666607513789169672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 86321931657349) (lf 119859653738586) (lf 86321931657349) (lf 86321931657349)) (node (lf 15235326147) (lf 1103503963624030216) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 101164465258508) (lf 61029942616135) (lf 61029942616135)) (lf 3473717)) (node (node (lf 121506572230805) (lf 15301640244) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147913) (lf 1103509462121775126) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 891813891356016662) (lf 15906480301) (lf 15906480301)) (lf 3441009))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1117002666804592712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 134703329247300) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 8781650071668893925418) (lf 1007723) (lf 1007723))) (node (node (lf 6346382602072256233604) (lf 8043618171436002656284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9224227824150620029098) (lf 1026940568922259546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195727) (lf 6125057697579801018376) (lf 123710025195727) (lf 123710025195727)) (lf 3244301)) (node (node (lf 711652314142883974) (lf 123156845822036) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 112713432342723) (lf 1130507969470382092) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 7305586274501646270484) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)) (node (node (lf 4228112407) (lf 1116998273187381306) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 134701180551200) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144045712428351662) (lf 8560226081394077073430) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 702645111867277336) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1035940071595622476) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130531062570352702) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 7674755366246876266558) (lf 2007261) (lf 2007261))) (node (node (lf 1433759) (lf 119857237147676) (lf 1433759) (lf 1433759)) (node (lf 12953575611) (lf 138000118751274) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212113) (lf 7674728314962298044424) (lf 123710025212113) (lf 123710025212113)) (lf 3227927)) (node (node (lf 828746454143238280) (lf 1117015864433901664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736546106405347334) (lf 1130494775867523092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 860263) (lf 936849887495585812) (lf 860263) (lf 860263)) (lf 3424597)) (node (node (lf 2885984291) (lf 918844288031883336) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 138003608223776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 7674728324857902694426) (lf 1007667) (lf 1007667)) (lf 10201653272))) (node (node (node (lf 1122313) (lf 900803495471939608) (lf 1122313) (lf 1122313)) (node (lf 11363716796102272647188) (lf 1035951066443415636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956157976) (lf 1130534361642156102) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 141304358887647) (lf 8781587036667273412678) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14161191059) (lf 1409076) (lf 14161191059) (lf 14161191059)) (node (lf 9371810785588751483038) (lf 1103473177297993736) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139018789) (lf 7010429357724455305228) (lf 57731139018789) (lf 57731139018789)) (lf 3293473)) (node (node (lf 120409073885339) (lf 109956800512052) (lf 120409073885339) (lf 120409073885339)) (node (lf 7047028807) (lf 137998775877654) (lf 7047028807) (lf 7047028807)) (node (lf 59930564976683) (lf 8560289130689348747284) (lf 59930564976683) (lf 59930564976683)) (lf 3514795)) (node (node (lf 125355869642914) (lf 17047224446) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707800064226900869260) (lf 1103509463061299236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 1044943972181000224) (lf 2056371) (lf 2056371)) (lf 136350985551879)))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (node (lf 860169) (lf 125357748158536) (lf 860169) (lf 860169)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 7305793449980110340134) (lf 2023655) (lf 2023655))) (node (node (lf 42333143932933) (lf 9371981900930087698456) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 7305577260705321746440) (lf 14832853197) (lf 14832853197)) (lf 3260675)) (node (node (lf 83572884127876) (lf 109962706190408) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161633475) (lf 1103512759717183496) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1071933684510359564) (lf 61029808136231) (lf 61029808136231)) (lf 3440955)) (node (node (lf 990895282651873428) (lf 17046683700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128107132035209) (lf 1130493676758532122) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 7305766419586253045782) (lf 7449960527) (lf 7449960527)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 1035940071327039564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 134704134553680) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 1071965575314260038) (lf 2056411) (lf 2056411))) (node (node (lf 1216014782356865030) (lf 12886179868) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 9224227823600260169882) (lf 1026943867457142880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862815) (lf 7674584199774221926408) (lf 140202833862815) (lf 140202833862815)) (lf 3211535)) (node (node (lf 1677910037) (lf 15033794656) (lf 1677910037) (lf 1677910037)) (node (lf 112713432342661) (lf 1130525561656688652) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 6051225691885624573972) (lf 131407143297191) (lf 131407143297191)) (lf 3162443)) (node (node (lf 12819095707) (lf 9150503897146556252218) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 138000118136864) (lf 113813212455107) (lf 113813212455107)) (node (lf 909393) (lf 738675003700281370) (lf 909393) (lf 909393)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 981879286968041496) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 1144026463994724428) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 1103496271069052996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1810621) (lf 8560181070686570725444) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 12953575599) (lf 1103458883646619656) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 8191246156226359771144) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162395)) (node (node (lf 101165338624136) (lf 126455380787302) (lf 101165338624136) (lf 101165338624136)) (node (lf 8486430125394151096454) (lf 1130507970007253012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 860261) (lf 8781505944386189901844) (lf 860261) (lf 860261)) (lf 3211609)) (node (node (lf 12013838499) (lf 1008918479602712652) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 1130494776941264932) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 7674755346455666966554) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94568470077468))) (node (node (node (lf 110511187435657) (lf 1008889885857841176) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819308695) (lf 1117018059967332436) (lf 12819308695) (lf 12819308695)) (node (lf 52232909840411) (lf 1103503968455868496) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099734106302) (lf 8560226109981379395658) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013756563) (lf 11543593012) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922748) (lf 134702523547656) (lf 140750441922748) (lf 140750441922748)) (node (lf 107598678076773038304034852) (lf 7674512144379207122956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3326247)) (node (node (lf 8043618172539944263818) (lf 1008918473160097844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 7010456384819777716246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457381)) (node (node (lf 125355869642884) (lf 1035951072483262560) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 101166210785318) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1044949469739221024) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138740))))))
set_option maxRecDepth 524288 in
private def p30701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69c0e381c3037e3d227c4cf87017d3e163cf86d69e9302547a48f3f1f0a016c039808102723de65c28ba500d203ac0938f791f0f1b5c3cf86c09f0b3cfc5c28b01960201a45e18ba51ef205040758f429f073b6c093491184ba192c32286410c7a24427c0c5bf16293dfe2df8bae9efb06c40da8b949e7f023c0488ba29883097432586450c8218f46208f3e9eef1eb43694c4184ba02547a48f13018a069c0e381c3037e3ddc0488c4100e62dec5cf8bb917ea104c7a38139027605045a98af500b202027a3c0691e8d3dee05f8f1d9e3a1aa2620cf1304ba02547a48f7703ae070c0d380d904fa31027bccb85188601a420980be9883025431f85bf170a31040348f751e5a30f27bbc27d18451b963c886e49eeb02442068f738af63dc611487090d363dbe35f80be9ed7192c12e86450c8218f479f4f558c961914320863d018a24427a4c64103c608fa789cf130989258639a86ee898b13145fd820d184113167b58f49098a090402d8c330122258406881a7038e070c0df8c8b17362ed44b48069017e3c4c61082131642020409c8f5492c3192c32286410c7a258412e8f3f85ee09f4181496192c23cf459049619ed625840c28f4d176a016c7a48c4900de02040aa8bdb030e2dc2793c1b1024d25864b08bda9e4715a40fd49618c7e18f47938f3f01a6036c12e8c2100d63dc45908f6f0272312413f8b9b12c2049c36986970dde073426684d11e453dc679f825d1e793dbe7b5805b1e92020279fcf6b00b63d2432586450c8218f417b8303053a3cfc5908f6d80de02027b5cf6509893da63d786e09ecb192c323864104a2095404c82591ec93d26262864b0c8e190406080c71e9209447b3c2551ecb077411f4f498c82031431e80c705ee192c32280df1e920c0a633c63f0c7a3bc41f383e518ee319c644830706d23d846458f63883e132a39ac7ad0e693d86201806d036a3d7e05f8f5d8d821a7439c83509eb71ebc35f4f598d2e3d5e37781cc9eab03ac0348f42924b192c32286410c7a24927a9c1cb1ea302fc7a7cf1d0ddd3d36320863f1e97025c0bf4f499e7e2c827a3c0eb1e8b02fc7a1c6c11e831a7436b81289e7f09f479ec21318413cee02d80950c96192406f81f5016e02040198155033e3ce60df8f189e6f05540404f358db21e4437e4f338de23cc63d786ca898b312426281f717f6083413e8c209e5f1904794c0991e513cb61f283c892c3039407589609d9b026c7664f2b8f861e263da87889e3f190431f8f1e9e53096411d41f783ee00840ff4f27834e190431f81a903562ed45cd8f25812e3c7a791c4c719153c862658c8a9e3f03e40c14f1d8f5a1af24b4c63f081e102c4a1cc771de231f23ccc06f010d1a963528798924b031c488c30305ed1fee32385f30bc6015402b8510898b191c32285f30bd6178c16689430ff61314286850b0c52323c0318925070e0e2c6448eb3164113164b482cd12861fec785856712221314644837106fa31dc633807506220d82262c6470be6178c78e8c7700ea13141b08511004600dc0fa4f1d86f20dac5908c6715bb015c75949699286251a4b0cf1917691fee56e863d0c661fec2b6856912ca25a44b085870c263c6e33686a78f7e1a9c3d8c7b10c851fee32386450c7e17cc2f585e30a1618a419e833912ca253c3fd893107960ecc63e4f198c8218fc78ac0970305250e78985f30bd60b3478a8c8f0a86250a78bc4230995250e2ac89429e2b2b7431e86330a9a2524748c60f1d213c4e13e8c489e073c0c38e40ab81560ff20c7c163031d3c163078f049e231e8c787c7b50e253c3606d84c89e171864304868f053e18b2784c1e100713c1e0ee805b03f13c1631a866e9e071f043884ed184ea1c563218ed10e291d5e3d387569e0318f430a867e8ecf1f043b34eff8ece1f043d04efd8c820ae415d826f04711ba63748efb8f4e1c5277cc0ab03413bde1648660889b095c11c44438886032422641df83be07747764ef585723bb404c81dd04b208e2779c2dd05713ae618c8eb89de3026c20e831907993bbe2a7855b14b118c634686309dc73b8c673837719b90af632082c305793bb632082bc9dd7031406484c29dd3108c0e284c29dcf18f43458ee5858e1982771c38706e23382770c07506b93b7e00480050002100c1b8835102523b7639d8edb8f221b62297c35f0a4b149429785fe9db318742604ed7819e035401c4ed58b1a180c27f8ed38c861df4768c7a70f6d07860ef81e10bfd3b3e03a841d06b93b3620f83cc9d97109c06e4ec989460fe2763c68f0c613b1630b862e9d8700d4090476d8f5a1db2760c4a307f93afe037839f01093af630486150c593aee037839d01093ae604d841d07893ade322864909c5136626c84d70cc13ad6588847f16313abe04d83131d5d131620b8075071a0c441af44c1898a03642604eab882e3aaa759c06f01c60e6c0424eb180de038c1cd80829d5f0f7c20a83c49d5b105c1ca835c9d570e542254ea9894e0b2c3304ea7894e1982752c6390766162c751c4831d43190c3b38e9f8f821ec22c1c6390b160ecc2c14e9d8c02188c27d87a30ef71ed43bd4e9b8c720ecc2444e9981ee3a5e080819e9d2b10e422080dc9d27180430786350a8e152c2a685991d23188c33687a11d1f1f043df4e8d820205f2745c58f07b13a26216843114a1) (ReplayFast.packedGroup 6 0x5fc7c6826104fe1bf4487894f04fa2dfc5dd8ba112a22be410c814117be017c0fa80330d392546029885e929f09fc13e864b0c92067c5bf8bbb17422d5c09d8187109d243e7c682611e7200cc00f827d10be2be40fa890b84322f7a481c0df1f5522be13088a78c7a16d242dc0f31e711bf60bf86fd1f191e760ed81f483ff07fc3ce8b25030e2ca23cec18d03122d2a0ffcb4f173a062c595417f859a192c324817f0b3209840ff885b02aa0a843ce81bf033e22bc453479d8c7a19043ce48af8b320b3431f86330c820834457894f121a24040b187078c0e1c1a457c6010c7e18cc31e8641041a0854748890f12a2240c0b18706914f18cc31e88a3115e22b410a86071d21216e0ff817f04c2217c00f805300aa3f2c79c827f10b608345a9813b16f5216e106885a90bf01bc31e8081019216d242dc64110b618fc42f80551f4e2e7c0b1884e83ff192c32481ff003e3ce4453827f04262bd45788ae900b6017c0d08ae115ca063409d884e914f05fc37ec2610c7a190437e41ff82fe098431e864103fe1bf637e879d853a0bda37ec2610c7a1a5a0ffc27f03fe3ce41098af115d22bb434e813b023e2b92369c63d0b611a7632586490c7e190442f885b02c6213c08f819e8d2f03642da41ff80661b4a0bfc1ff0dfa1a740d38f1901e6007c04b863f0c8205fc3ce806f1e26192c32481a501be02042ce86968ff72f3c0d58b8e8f3b07fc0d3863f0c822534485820d02ca1e7434ec27f0d391e76320890b059a18cc78c8033003e07d456a88ff0e0f099c78146fd83fe069c13f869d1e3200cc00f86d383ea2bd234ec79d16e606a45bb45a9834e2efc0d481ab17462f0c5c041ff84263c4c1008f2f03fe2bf47eb8fda83ff0834043869702723c4c13f806b1e5e05540ff8be116f62d4c04881d901ce3e0c2d441ff80de3cbc0ff8091011a3cec59a41ff810e04e4789827f00d63cbc0ff8b81170a049c36c87910d8602fc20684111fa907fe02a80870c920554037869d042a1a5c09c8f1304fe01ac325863f0c82076479d81ff03ea06940178033030216a43c886d90da62e645a4850717161174593818d114d1b4e09380eb01ce2d2a2d4c06b0d861bf405f85a904051a761068213010e04e413f806b1e5e192c324863f0c822ddc5df8af11f962ee4048806f02aa2d3c07381270da63cec0fa87ad1656069401780330d6601140c080a103162e7234dc7ad0e0d1a5e31e829d1239021e7898f8d00d61a6c7ef8fb3012602fc35e86970d66021c01d805100aa015c1068b2f17ce0f540524087922217ac2f9869b1e263e347ef8fb300d6024c05f87fb0a961b0434e86fb00de191c320863d0bc6020404380c5018e037c07182f71eca0a7c7978fbf0ade0e7428881f503aa080c28f8f7518511fee0378f130ff6020404380e3072e3efa3fdcf130ff60e5c1ca8fbe8ff71fec011806f1222190431e85f30bd6022406280c701920bdc1af829f0ae6150a7d9c69b1e263ecc2df8fd89f6701bc7c689111e261924323863f0be617ac2a58fbd1f663f8404d83cd0792008c18983fd1fc7037c0404fe18b7e31e27d9c06f0c8218f406480d901b6020417b80510ff60a7c7b2856f1f653ef648885eb0be6152c0378f1301c602040448051073e3d947d9cfbd1f653f7e31f863d07fe101c206841308223f646378fdd838e132a7ecc06f0c7e3bc463c80e3072a022234dcf131f1a084c34d8fd7881a10447dd469b9e263e34109806b12223f5c57e8091017e1afc34d87091fb23f727edc06b1e26024405f86bf0d361c240ec8fda9fbb07640488fdb8c7e17cc2f582290af62c447dd8ef10a3e152c7d94fd983b202447b282290af62c447968f809faf190404c825904763d941208af49fab18fc6158ef118513f4e31f83c91d3e0f3c01e80a29fa31e7c37d4fcf97022d6457e8fcd827a049a57ac20d04262bd27e5c055041a2ee27e4c6f30d5b1e7c3564fbb8c7e2c447788b0c9f1b09fc4888f8d16fe3eec0d58bba9f1b1904045808f01222e845fe81bf1f193eee4888b7f00d23c4c7e080bf0d821a7436b8fbb17753f1e2df8c169f77050c7dd8fc580d2049a7e1c14103953f0631f840d0822304c7788c0e9f0f01a405f8f87025d3eee07280eb1f753c0e1398f03055d1c763e0871c9f7f16fc2de8c849f7b146428f8c729f773ce45d04e9f8c7e026c77883c916760f94636479d835606c45ce46b58f5e1ad22efc5df0c863a7c3ce466f8d4e19ba7dcc6010d4e3c127dbc7af0e113ed62118f909f6718f44af859d12c53ec60d481891f5f02fc0518fad8d7a1eb43594fab812a014405b4fa98c8218f44e8859d139d3e9e325864900a2014c0d14f2d882a3cb27d2c40d082231a2351c73d017e1a8c3634fa38d3a3e8636080be9f3f16fc6164f9d817e0d4c3608f9b8f3e1ce27ccc06b00da303a7cbc27f18853cb604a863f1e593e562fb85eb052d3e4e18583589f2318fc31e84ca9f1f147c1a94f8d9e3209647bcc033047d3c7e12c823e9787025c78f4b019de231ba488c9111eca3cbc13e8b0118452e1607280eb1e722e8a580cf1304fa0974039864b0c8a190431e809106060bdc14580c5034e071c0df8b8517863de45808139027602040298b5c9f172eac7788bac9eab015475f4f4980a60202620c09b082a0372488c27d188209747898f551222)) (q (ReplayFast.packedGroup 6 0x1e46108c59191625a4619823f03ba083c5fd496996562ed404781a700ce25a405f86bf0f5e1c2415681d9044d01e65b981c3201a2cac31f8079183231545d88be7185e0ab45fa840d08222c065808c7a97eb2f9c61781d916562ec404781a701b2032c033863f017e1afc36087af0f3e1c2439c822d0af631ec77883cd18de0c14189851f1ffa31825f3c0d70196190411f8b3983ba083c5fa407996e6070c0d380670c9618fc31e864508260bfc03c8be7011e02fc360879f0e722ce41098c0718263e3e334847f13f92f9e5958b3a80f32cac03c8b3b84262e8259cc0d901ae032c033863f0c820eb41e68037060a0c4c11f8c2717fa3e547ea40798826069c033808f017e1b0c3c887230d821e7c39c86bf0f5e1c2435e87ad0d662dcc0e180d9019618fc5f38ef107920f341e783051f1e0c4c2148f2d1fe22ce403c8b3b03123f4a59cc08f18162ccc0218189014501e604780670a3e0d4c03c836f1f622ce27f8c06717762f345e48f958a3e3ff27c7c0cb01b218fc5b981c30826069c033808f017e1afc3d787090d861e443918be7079a0c1477886c10f3e1ce47ca8bbb17a62f341ba8f8e9f2b2dcc065863f01b2070c20981a700ce023c05f86bf0f5e1c2436187910e462f9c1e483cf1de21af43d6874d1e76314c62684d306ea10ca5f3c08f034e3cec6038be7189e3dce2bd82289e7719a45c5c2ad05a92dee2bd89c896e73e5406b80cb0c822dfc5b98b81047e07741078b7a96e73e5406c80d70c7a3cec7ca8b7f201a2e547f88fff16562dcc04781a700ce2e2c7b98b8e97172cac5b9808f034e036406580670c7e3bc41e68b8d060a0c4c28f8b8b06de3e72806c5f70bd6071c803c1c505353ffe06b80cb0c8207540ec823f17013fd631f840d08223fd27fcc0d70b693e567fc8213024a036406b863d1f2a16d47c64ff9824a2f825f3c0d7019619040ea81d917cd3fbe28a85b8965717dc2f58b85037e0a6c0e080d901ae18f47d58fef16963ffc5954b4b8c921914048808d01262efc59a8c2b1e5a137c61684d310712cae7fc8b85034e032c033863f0c82401c5a5814116562d3c01e80f3017e060435e81850f5a1acc050500b81ca3d12804c6c3017d401e0d38067017e3fe40d380670d821e7c36b812c96572cac5a98b4e9f5b3eb40504fef9f563fe40e081a700ce2f5c6178091200e02fc35e86c10f5a1e7c37786d71fdd401e0e080d901ae18fc31e900518f63bc463784110b6a322a802c0d901ae18f4204840d18de322c801c53f0b7140060338043070a01ea7ffc4130b6a25a27fec36f06a53fee28a820a9ff32e140e08b951fe206fc5c38ff916fe3eac5c081a700ce024405f86c30f221c8c10f82d3173219a45cd80d901ae18f429685b89ff306fc5c285f70bd6080414d4ff7882625a27facbcf1de22f327f9c7910e453fbe0d380cb00ce18fc3208141024e072c0728fee9e9f02fc7a781d09fe318fc205840f171e3bc45c64fef830a06027f6c40b017d3d6e7c286e28d33006405f8f5b0d311c363b9870c9fd33fa45da4feb80e2071409b4fe9855a30ca7f2c1b3011e3f92397c79f0e5d3f9e0ee82508e7b1c9c39e4fe5859e05a439287730dcd3eb67d680be9fbf016c12081dd03e93eae04c8870969704f45a54f8384fa0bfa4b9c067014201ec442c6ad0d6d2196075812690b70ab411347138122089a0abc07710ae086442d8865110a055c14e87128e071c0c3d447138c02087c79787a30f6a1c4c4b94f759f5602fa4b9c641136a2f7c4b94f2f8c023cba782cf1901e60692442c86510ae01dc0ab82a1053a2822438c6411109216e42b807710ca055c31e829d1415055e5c285f70bd6055c42d829490cb215c43281bf1eea21c25d2c06703562d260e5812710d73e14379486590e2215c59488650c8221ac32586330c8a0bfc10c82cd0e0d2ca678c80f3170a2ca45a48b4b828e2dda438c85710e22e144a8c0771f05215e32586451e0a2e7442b8aed04262e945d0827d05020bfc5b9814110e1215e7828857169601bc0298081018e038c4a88fdb975e16fc5da4f05974a0a744f949e78eaa1c9c35d435d80ea105c188835c91a7017c08f48578c961924082819f10ae2e9414e88c310ae2e9414e8973021a279a42bcf0511a6215c57648d391a6052c4384857820a215c037864b0c92068c7d38fe29e0b25cc469c8d31e0a2192469c8d31e0b2e940828f051ee9234e319864110d6234c5d0820d0e0e0b347ba48d3974a09f47ba488583c6095c11f485790ae041c08588d290af221408688569fb313342604fd78c463f2e32187a30f6a1eca381c79b0e053efe1ba8f1d817e3c7403d4fbd803e01440d281809f673d440e74fab8f221b0a7c1cf8316ee05345744f83828a050c5784f49818a03447a44f758c96191417f4f3b8b6a2e6a797c60f0c453c165a58b9d027609fc5b947a58f4e1e92362c6c5017d3c0e5d38b85170d3ad6303826704e92f9e11f8c2497c317dc2f5829a97bf099c1394bc3989e103462c4bb9812e190411e823b0066035c78c4b85837a2f0a5a9c0970c7e1904079819303012ca60a0813d169d2c9e31e826115ab106c2da47bf8f821efc78246cb8d961ebc355494f974615ec5d64925818a2492487ceb515d91bf621385b482ff05fc32586450606245234ec069185e2e140dc812e82ff) (ReplayFast.packedGroup 6 0x316234ec0a702ca3fdc0da808f00ce30947d186d70d3a2e0413f8c22814f059c04d81651fee06d404780670c7e219406d83c9079a0f3c1828313014e3eac7a08c272026010c7fe88a7817e1af43d686b30149029e0b3809b0c7e219406d83cd006e1904453823d02ca17ac31f81671de217cc2a5809b079a0c4c1e48ff7036a18f43208f3d0cd223a479689d1011e019c05f86bd0f5a1acc04d863f07920f3c0b180a704262cca474c6490c7a191c32083fd016a3e5c31e88e8914f05944538c3290cb059c04d81651fee06d404780670c7e21940398fab1e8202fc80f8eaf082a309c5d283cca03f3eac807cc2d18cf16fc619486582ca17ac31f81671de217cc2a5809b1fee06d404780670c7a190405f86bd0f5a1acc4328669114e08ec11f803703ba0f2c6338f9782c627464e9859b13a13cee01e80a498cf0f3c03380bf0d7a1eb435985eb0be6152c31e80a7165e02d4474c8ed0b3623a2597cb33041e2cba453c66902ca3fdc04781b500ce02fc360879f0e721af43d686b30bd618fc0b38ef10be6152c04d863d0c823d045fe851f13a2058c4538c2d1ffa105401e8c490145229e033837506ad219604d808f00f218fc3208c33047e00dc0ee83cb17f60f3c6338041014a2d120b3c47f02ce2194627825d1879219623f88a71856059463e8ff7036a023c03382ad0cd22192453c16708fe03344388c3c82cf05947fb81b5011e019c05f816508fe059c61588a7189e084c4888c12914f1b0c3c88723114d059e23f8166914f229c63e41678c82059a453c1b51e7505960b288a7201e407a453c165201e229c0b28f97201f097c806c21318313e5e31e8f970b693ebe200806706163eba7e9c0671f5f0dd41a94f9782ca31ec640842518de3f4c62a8faf1f2e3df27d7c63d06ea059463d830b0802019c7d78c7b0802023c03386a29fa705942128c6f06ea0c2c200808f00ce18f40d980bf0d821e7c39c8faf86a6302e28a85b082cb3ebc0b2825f01b6033423f81b5011e18fc7e98ef107920f7c1e683050c7a16bc28a8fad00ce103c7d180670e720d4c1b7821318153fee1098bfc9fa7097c61e4faf82ca097c06d80cd08fe18fc61e8ef1079a0c147d78fb18426305a7d7d0131f5b084c6074c3d8426304a59cc0eb1f0d059631e8ad50c7a3ebc59c847f036a059404780670c7a31e420280bf0d7e1b043d7879f0e121ce42da8c79080a03542128c6906ea30f41134f9580f604e409b4c3d80ce075400b81d906a63fec6094b3988fe2ce480e8fb11fa92ce63208c2b02cf0264438900e82cb058c0b38b3902ca2e545c38bd682cb058c0b2808f00ce403461e84291fa6098461a8969007a3eb2453c41b114d3d8601580dc987b403404786490c7e191c61e809b08420f241e6830506260ff404e8fd304c230d47b08f949fa7407c61ec47f1672059c0b18fd3170e2f3a59ccc3d16723e5c62a4b398c820ab4617809910e2096c11f8b39183130f68068c3d1f2a09848104faf884216d261ed00d08fe058c0b2808f00ce18fc2078c3d0852106c5938c35189e00f404d83c9079e3eba61ec47f201a192431f8647187a026c21083c9079a0c1418983fd013a408413090131869408623f8c3d203f1084453501584c216d261ecc4f04fe30f2806c47f0c820ab480a8f41013221c412d823f03ba403480ec6410132096c11f80370c7e10841e6500da01a304a80ac2ad1f63103c23f808f00ce18fc80a84290836406c6158bbf1ffa026c1e4803d079e3ec280dc41b203318f480bc25b0b69405623f86490c7e191c3209011013610841e483cd006e0c1418983fd013a404c7fe825b047d404e0478f6186ea3d82808c64118560264438825b201f08fc60981dd201b083c5f650038c7e18f46128c2f186619a454a4fff968a3cb46444c3598aa314c59b847f18693ff66178b35185a11fc7968c2a9d3f31dc5e68f8b080e062474f46c78d8e02fa7fac2ad1fe315ec1154fd3972a11fc5c74fa5973610345c749438c7e250a7cac63f189a3154778847f189d3d067ea847f185d31261e783c89887019c0a0812897cf03c40904bc982ae253e4a78bb4877b15ec1de48e18c7e18f4334847f11c12e96360879f0e720c1401b806706de3fec1a94b2b84fa310a4a8c6ad0ea1168e31e9002876f0ab400a801702de0edc11642d58cd20b5203cc0d901ae18f42da85a300f224445e280791f5624442d18b2b1e7e069c033864b0c7a19143208bdb1fea02fc3608b9d177e0bfc3cf82ad137226d439c857b12a1282e05f86c30f221c8c16749519fea036406580670c7e16945e78ef1079a2f34182831306a60dbc5e44865817e1b0c3c8872305a9168e03c80d90c7a035c2da89110c8a192c17f88650b4601e47d58b2b1fd22ed40d3806718920a041678b9b0e4205040758f408b472cac03c8fab1e7e069c03385a3017e1b0c3c887230d7a1eb4377863f05a60b3c2ce885713f60ab40b18c2303960a044a84865965601e47d58f3f034e019c5d38c590b46219405f45a38c7a167c2d18a0a970f05045d248658d822f9c3cf8b870dae05044324f8b9f4a31dc2048c7c98c31af405f4c359e5a313a5fac2ad12092f9e1408c3480f3036406b863d0b6a01e24d9c2ad09a626ca5b9c63f0816103c7c549698c7e102c2078c4f1de2313203ccb730386403406b80cb0c82))) (q (q (ReplayFast.packedGroup 6 0x23c56c44c5965e029c2628ba5011e019c05f86c30f221dc41098c2117fa242c61a84b51831242e06d890a9877023c03380bf0d7e1ebc38486e1014e2b62262c4c5174b06cc0d48bc4898b1314053808f00ce02fc35f87af0dc21c241098c0715b30ab474f44c5898a406c7fd48cd879e111a262cfb101db03b4201840708023e5c0b38942845b084c5d240ed8b7e03b42628fab011e019c63c81b3017e1afc3d787090dc2058411644c581da3162116cc331fd23df2076c22d01da13144e8827d1875131626288ae81db08b4053808f00ce18fc319863d0c8223347d589d1084e10842128c5d15b231a46378c4d01da30a2466c22d00f218fc31e84c51ffa2cbc0478067017e1afc3d787090dc223345bdc2ad1ef9233631e822d098a16d412d8ffa898b10947d6422d845a233448885bf0989233646680790c7e18f47fe822d16f63eac6334b7b98b208b6466863d202a23344e880790c7e18f47fe808f00ce08b405f86bf0f5e1b843848f7d055a2cba116c8cd011e019c31e80bf1ff6407412d8fef045923364668f3d16f63eac4668c67811e019c05f86bf0f5e1b843848c671efa0ab463c4f7d814e023c74fc16f0026089a466cb7b084e233462e828b1ef923362108b7b119a0a2c1ba808f00ce02fc360879f0e721b5c74f4f3d836631e25bdcb7b18b316fc79e4b7b884e2dec0da900c96f7023c06d842100ce02fc360879f0e721b4c28a82131f5e304a466c42101b6023c033863d119a02fa1e4cfb50791272e62c8fff2022404c80f89cb16f5407e62984171899272e31f863d0c820ab433489caa0273ffc644841718ed4046616841718513ffe20d842518d915e605f8fa30d7d15d62bc85750bbd03b615680ec9ffb132c62e4b7b8c7e19046378c2f19163bc41568b7b18f51a76053808f191630bc34e8ff118f530ee2128c3a9feb21ac0e84ff186160ef274fc351002a0c2c0978b8e81db27244e580bf0aee15f433386bf0f5e1b84076816e98bb06cc0da8c54919b302c116c6c10f3e1ce435f87af0dc23ebc7e9822d189d0f2631f83ff0c7a01e426380a702c2192c3248f8b18da026c1e48f2d1d5e10ec0d08c5d1d3e0e0c4664fe1879e1122077c18911c103b607780ed0bbd3ea639b8fa38f5e1d027cfc09b07913e5e31f840508022c0225ac669096908b60d980a7011e0054185816f055a4042053c0a70c7e18f403c822d09953e3605f86bd0d821eb43cf86a90e7201ec00483509ec318fc7a0c09b07993c5e31e86411e8108b611680a7084e106478b8c5312223ec27a0cfa90b42274a78bc0a7084e08b463cc5bf10c9316620c842318d90b5663c8c890af60b524e7c709139d0b561a785f30bd6190416a8c16845b18fc053863d00f23d8c1164c4986fe10ca116c0a700f218fc31e822d07fe132a2d1c25f0b4521c67e481d0845b21c40d980a7011e01e4033863f0c7a02fc35f87af0e1208b462c89cf1891316611680a700f218fc31e8c590995274631e89d098b3108c2138c76845b029c03c863f0c7a132c438808f0366019c05f86bf0f5e1c2411689cf014e10647f049cf855a023c7f8422d814e18f411689cf18fa309e21389d184be16d2116c22d1879273e438808f0366019c05f86bf0f5e1c2435e87ad0e9a0ab405389d1139e0ecc115422d90e2023c0d98067017e1afc3d787090d7a1eb43a682ad014e274403c863f0c7a273c1d9822d099607642138c2093a301e431f863d099610642138c88939f18fc31e83751fb210ca438c0a7139e21c245ec09b0c7e107c1e683130c7a01e426383c9075a0b340b0864b0c9219147ea8c2708060dbc6168f2d08762cd40d08bbf05fe062445e49cf8c7e18f403c8f6290e3029c03c816710e2273c05389d11f5630d420c8f9e986b01e47c849d1939e029c61a89d098933c5c6344c3580f218fc31e821312162cae06d84ca92170264320823f03ba242a4e8c08f0366019c05f86c10f3e1ce403c863f0c7a30ac5fe89d11e2e30a24e8c0790c7e18f428f8faf185a106426549cf814e059c39148719f6a3e2a391cc33013221c479e42d18812100c615901b18f1059e31f863d00f2059621384ca814f0594053816705a21a7604781b3191618fc7788c6f0822026c03380bf0d7a1eb435985bf19023cb420a8c23167d0b562a5851f139d059e0538c7b02ce0b4662a8213165630620b3c165014e322c206808f00ce06cc05f86bf0f5e1c240b38fab1fea30ba0b3d00d014f029c0b2816713a20b44432809b1fee06d404780670c7e02fc35e87ad0d6624442df8c53189230d2168c1b5011e0ab47fb8067017e1b0c3c8872305aa3fdc03380bf0d861e4439186c10f3e1ce435e87ad0e9a1acc31f8ef118ee316434e82d098b3026c31f8fff1912312620a8c2398923cea4e8c16513a2084c6038ba59f1a30124e8c1650bd618fc0b38ef10be6152c05381b5011e18f432082ad174a19a44e84ba5984207647fb8067017e2cce35f87af0e12089a474cf6107991a760338375013618fc255835108660c141e783ca814f0594053869d1f562444612469d814e1a744748259165f084c60348e98d3a0594053886502ce18fc04d8641047e00dc1e583cf079a10540ee823b0bd63bc42f9854b1fee06d40478067017e1af43d686b31e762cbc1f380b511d2239e2ce85a11f52058c47348659e26) (ReplayFast.packedGroup 6 0x199c36b88af80a201bc2fb85eb0cca0a6c391c1531fc51b5e32586490c8e190412881a117ea18fc59a8bbf185e1b3e0c4847f1181199e00b863f0c822bf448782ad1361177e2ef8bfd055a192c31f863d0c8a190417f89b108fe059460c46658bee17ac14945df8c9618fc31e864505fe059403581b3011e15d415681d9166616a62cf8fed1901167e20080be8aeb191432484df0c7e2efc6178c2d090311fc26989f881df03bc570447d89c613021e6c05101090aae15584810cca15d2154c667055211f2168c94f10ad059e0a7808081db01447f140799816080a00bc0ed0bbe01e431f8641002e026c0b38183006a0f3420f859e802f03b403c863f0c82059c04b818300663c7c0b38b8501da1b5c00b8f1282af1e44367401785a2005c0ab85a90af61fea36bc0790c7e18f40b2859f8c7e190404b8079030603947a68185170a0b442cf8b8703722f5a2cfcb77035e2e52168c0ed0b3e0b441e4891085a3167c04d80790c7e19040b38183006a0f3406d83ff05a1167e076859f0bbf01e47b5459f8bbe03b400b81570dae167c78946d78bbe0ffc45780ec8bbf005c0ab80ed02ce0b4412c82611e263fec2bd8c3c85a318fc320809700f2060c07280331e9a06145c28067047e2ca44b48091017e1af436087ad0f3e1bbc36b81cb024e2dda076c01700f2019c31f864101da2e9c7818097170a060c01a80e501e6177c62783cd01b60ffc2108415083e0b444328c55012206e439180be8bbf005c0768f03174e18fc320809700f2060c0798b5f027a03940ab80930426301c7d58c250af6219411685df0372315445ec42713a1177e0338b01017d08b61ff84090b463132076c01700f218fc31e80ed0bbe01cc7d583c9045a18fc778809b075a005c03c8641117a250c5d58183006a0f3420a85bf18d922f631f809b00f2019c3208ad9117a060c01a80e501e60f341ff8415083e2cbc39180bf01222d2c617472380ce1b043cf86d70b7e1c8c5c94b2f80ce30cc5cd8b711912024401f813d1f7d22f600b80671e7e2ed420880bf0d821e7c39c88bd1ec20c141898ba906de0d4256cc01700f2019c5c28f3f176a104405f86bd0f5a1aa445e8f61006a0c4c5d4804306de3e5245ec017176a10547bf43c988422742116cf63045903b600b815701da177c7d58ad9170a22f407685df1f562b6431f8641012e01e40c180f301ca2e14033863d07922e3c5b28c2b027a024458080bf07fe3fdc2658c7a9603019c7a143c981da177c7d58ad90c7e190404b8079030603cc0728035170a0f24033863d01262c0405f83ff081610347904b01802e055c7d5874100ce01dc360879f0dae2c042bd8fce96031af43d686a900e6019c5b88c77007e04f403d821f06ce323c2998360879303b400b81570bbe3eac56c8b85117a2b6431f8641012e01e40c180f301ca2e141a78f8b002e055c03383c9012602fc360879f0dae1d04580857b1f9a2dc2580c0671f9a2d623a0c74117350f260338c2b171e2d9404883c88bbf242c0b340ed81da27440768b0102ce025c03c863f0c82060c01380350426303c1b2852b043e307223ec47d0bbd2c0607689d101da2c0459b8b2f18792cde00b80790c7e18f4265822c965f1024049863f0c82025c03c818301e603945c28067017e1b043cf86d704262dfc7e68b56960303b44e88167802e2cea076c01700f2019c31f8641019e0ffc2138425045a2c045c2818301ca03cc0768c69171a2d8c04983c881db190406d80cf0c7e01e45808183006603cc5c28017084e08b420d80d502ce082c28a852d01da087c642416788363ec461e83ff002e109c11680db02cd2c0600b8427045a106c21283ff01b62eb45d7816717552b6600b8bc8939702447c3496997022e1c5df43c9827a3d12076c37507fe036c067806701da0f245c78b65012200fc09e8f1c92172e145f048bd836e2e6c5c787418af62e02391cfcd16cd131639a86a885a3005c03c863f0c822e9c612809705a10f2600b80790c7e19045d68c2b05a33de40c1422d836e06ec5ca8b851761059e31e8c0b01db019c04986a31f5d029e7b48736802f005c05380ed1e2624441098fc081db029c00b83ff115d029e00b83ff00f218fc31e80a712d2132c62a40a781da029c325863f0c8a190415682ff136103b600b80ed00f2059c7fb8723082210341e4863f1601059e00b822d184a0b447ea840b02ce30ba168c40f05a222f4617422d87fe406200bc017098a244411644c58c7a005c13080ed04262b540478c1705162e4c07584b583623e1a00bc0a7011e019c31f8ba5017e1afc3d786e10e121d0456c84b5098a242c4328c4d1de2313c2bd83bd002e08a2262c4b515b203b45d2808f00ce02fc35f87af0e821af43d686b3014e18fc2628c5310ca3fc4627809b1e5a10546118b36898b12d45d28c3a896b2b6407684c51f56029c6198c2d096a272c614869d0b7a30c234ec073072614cc1b144b5896a131456c80a700f23eac31f863d0996400a25ac4c51f5603b46168c2515b230cc5d2808f00ce02fc36187910ee21afc3d78741014e106425a869c95b303b45d2808f00ce131405f86bf0f5e1c24370863d04be2b645bd8c53083616e4296821f18ad2b6612f8fab0c7a30b420d85b90a5a087c61844c5974a023c03380bf0d7e1ebc3708709098a2cbc053890b974a)) (q (ReplayFast.packedGroup 6 0x97c2d383951f1503b604986450c960bfc03c8b8508fa098c2048fa501da2e3223ecfab00da205c5c680ed0e810aa60498b85002e2ba45788069036e0aa457280e7027611f40e08b1908163d1223ec017170a2ba403480930c7e18f47a6818503961bd43c886c3017e0ffc20584cb16310aa600b8afd15a6192c31f86330c7a191c3208b5301e6094478c8919122e070448e89050aee15f41548b18879b024c2cf84d51eb21af21dbc093017d098e5c28b77035a02fc35e87ad0dde07440e584d1030a2e540e08f4c81030aac037864b0c9202047f180c504c50b5607981551e923c62093c0e70276049a168c90b00f10aae02980970c96192431f86411f79098e0d28f4c847707bc74e422780d201ac5bf407980f23eac1138bad05a203b45d5840906163eac79f8ba7173a06b40768bab00da02fc360879f0e72097c039823b03b6082c28a83588477097c5cf86d3043614b45d9422d806e0d2a113c0791f563cfc03980170c96191c11d8b05189e309411388650af608b40718263010a014c02a80511f4e09340ff88aa84c7219400b8b05073e1bea116c23b189e01e47d58f3f0d9e089e31e825f15aa08b45e281a901da313403680bf0d861e443b88c5313a2109c62a847f044d08ee322864b05fe01e47d5823b18560ab44a7423b80f2191432582ff0902098c23e82ab05aa025424082ad076e038c7d580730c96178c31f85f30c7a191c7598085073e142c11d83b5049a02ec21d84c0876b076c0fd42d59f56192c32382510c822fd20fcc1db03f10aae07186450c960bfc7d5807318660b541ca83cd177e2b5c32586490c7e18cc31e864103420aac59a42d59f562efc16a8c2f081a06cc79f863f0c7a30a403680bf0d7a1eb437783b5012a199426043b580da0b54617864b0c9218fc31e81a11fb20ed22d3c401081a322223ec07904c611f22bac0c50192132a23ecfab0c8a192c17f85750c9218fc31e847c8aeb15d411dc2ad0475098e03c863d04be2b5413143b78c9218fc323864100a601447d3805703fe0fec45b88b9076622d2131c07901da097c322864b05fe12040d98fab1e7e18f44e880c9084e1b5c2ba826300a216a435f86c10f5e1e7c37087090e720edc2d88fab01da098c03985150a5a169c1b380848b4f169c1a98c6d0b8231ca240cfab0cce22f424045a78812100463645a38816103464542638c8a192426f864100da30a46378c6d179a0ab4269880881db10942d1407980f22e8407685a704c63f6a076c079174e191432582ff17422e745d68093035a01ac5d88b73017e1af43d686ef01da098e00b8aed01c6083410a8b9f1eaa2eca076cbb1173a005c576806f175a215c324863f0c8a191c5d784df09a627e40e883b30272277c07683f8847b015c758407980f2313c0478bc50352098c5e188a5180e01ac05f86bf0f5e1c244328017160a01bc36780e3073e22bc0428c25003a08f2457c1d91ee5229643286fb8b7a315a11ec0e300de192c3238641073e3d54042802100a2095411e46cf90ca16fc6294263980e169c131469780de015404245a7884e18f47fc8f9084c7191432582ff18aa11fc131901b002e2c14071864b0c7e191c48b824d042a3d5462b4263978a06a4047806b18aa102c05f86c30f221dc423f8c53044f134c25740ef802e3e0203cc0790c9617dc2f5864505fe089c0778c1300d61a5c8038c7a81df089c2fb85eb200e03bc4a1423b8c7e19044d889b508fe15ec64542278c8a192c17f8079036618fc31e8227182631f403582630d2e31ec11d8bcf011e192c324863f0c7a2cf40d085df0312036c46388c3098e169c2668fb28d2f2f3c63e81b3011e18fc31e86411fee19a405f89fd13721af40b187ad0dde13440e7426398fa191432582ff0c7a190461582ad136a16744dc422780f2089c07786970c7e18f413184cb184210647e342638c7e18f4131823b8996026432080db083208ec12085bf041a2fc2131c63f0c7a098c2654665899a037c028806f039e07440c28139017210ec04142638132190406d823b048208345fd40ef8c8a192c17f807901de22bc00b863f0c7a2c844878263163103be322864b05fe19240d085df01a6031c367864b0c9206840778bdb17ae238433281ff00a63cda367c63f0c6618f432086cf05aa2b6c59f82ab8312230445988c70556230a367c63f19161b3c5a240ef802e2c8457880ef16311a5e31f863d1656177e04c864b0c8e19047b3823a85ab18fc31e8f8e84c719a44fe42278c8a192c17f80790366023c1318943090201bc2ef809501be037420c84231f32403c15682d50b3e1afc3d78709044e07644e78c208bbf191432582ff0c92191c320825103422fd42ef42d585aa31b22efc64b0c8e09445df8b3503122292240c0170c822c8457e857b055a26d203cc5df0c82096c04c823f03ba01e4609820d17d901e62ef825b0c7a1a5c323864b0132096c320823b047e077412a81d5005201e421380dd01be2b6203cc6450c960bfc324863f15b2037c06e841b084a137c7cc8079182e2eec2408c1880f3023c0d985a90d821e7c37d863d00f12b6600b8af515f1177e31e85df12d303647fc45df8bbe30ac156864b0c8a0bfc4a7c641135d177e2ef841b0c7e18f42658942876b06cc047863f166a2efc0c481cf1186230437a83b51ee9250e322864b05fe) (ReplayFast.packedGroup 6 0x7ea595c4a503492ca6021836f06a62c86262807a963b1274251817d003e02e258cc05101712c560de80f902f52c462cb83fa8daf123c36b4b0d8192031c2da44e189c2194426d4b098142277c0e64b0580ae3aea580c04907ae029257ec17b1e96040424a4af980b2047a57ac47b09852bc620c84c88a7700d407a80f7055214d629a853b0bfd0c7618e831b0bfd2bb618b834695d3105c1af4ae5871e0d7a570c4050e7d070e03881c301b92b6e283857295b301ec44280a2916f014c45b42f785ee2b5e1628ad682d30ab40d9816895af09a477642db85b60372569c1c713712ae626a843293fb0c1c1a849f9806a3b824efc6b50de12476213891c939f108c15449b984c23b2a4dac42306c526c636686b692e7070c3e0494f8622250e2118ee0923b19ec460490f9f0a3f12485c3d7014524160718ebe91db105c77048e789aa0732457c507115d1a7e76d869e91c3105c22248c79f0a1c8a123c249048e1982383c3111dc1043e383810e90d713440e6886b1f89230e39f8f56918309842db48bd88ba044245cc1df03e922de0aa8f6c916b3f147ad816a916700a40fa45058a0a07f2127c30706a5092e127865d049522be188838f0691229e3a68432914b03841f680ba90cb0c441a44317862e0c542ff43f180b609241f880ba90b706d439f48578d0e3af240bc0531ed920261cb86968ff71d2c3a047c181e204da14cc1410e450a4614885f105311ef60118ec28f770234453466f8c6a19ba297c0750a5d1ee6048885a877b024c1de47b788163e4a3dac6351f711ece04689728f5f18d474847ad8a9a3b8a3d3c6411de9049e0d581268f3f06ac621479b88063f4a3c8c08d1e751c1e31d87068f1b005c487478780be07d23c2c6411de501ee033807a8b0b18dc2c245818c6e16022bfc6370afd121e31c8486890718e424144fd8c0613f20b4c08f02d1029604680a484530244114416b811e05aa0b7c08f02dd0d56036835486a701b41a940a1811a02821ddc09307750d46036835086b301b41ac435780da0d5a0b6c08f02d9080e0358202825f01a4097412b80d204aa096c06902590ee604983b881470234051477d885e3a2a13bc60704ed09d6303827484f3181c13c445f8c0a117a139c60704e5188e30086228cd718d433544898c721222242c63909090ac631d82b0855f18ec157466d8c6a19b2338c6350ce108ae048822a89ff180c27f44f98c0613e227dc60309f502fe03880be8eef1e9c3be47398f6a1ce23b0c79f0ec11b363cf86cc8e7f1eb463046958f5a1a52394c7ad0e7d1c6e394871a8e0b1ca438246ed8e521bb23b5c7770ed51d663bb87588e971ddc3a546eb8eee1baa3bfc79b0f191dd63cd87848e931e6c3a447738f361dfa3b8c7c10f0d1c9e39387748ecb1c9c3b247558e4e1d52399c7270e651d8e3c887708e8b1e443b146f58f221bd2396c7af0e59190e3de86428e831eec32147398f66190a392c7b90c851a863db864280331a8400c469f8d3e006234ac69500311c8e07580691e4d1c8606f80511ed91a7620b869c8e13181c5ef444d81321132318c6090c611bee3048ec48dc3182476346df80ea3ab236cc0e31d550f1604d83c48177025405d450d8c1614321e3c09b078d0f2e04d83ca841701cc105423f813208fa11bc099046d08e604c82388d0b18f434246838c7a1a0a33fc63d0cfd0ae632082b88cfb18f433e46818c7a1a02314c6090c51125e31f8496893318fc24c449b8c7e126a24ac63f09290d7e03a835e810701bc041408980de022205cc095017102de04a80b6826f01c409b450b8c16142a289c60b0a25143e305850e8a23182c288408580de0212315c6090c5518be304862e8c5b182431642bf8c820afa15dc64105750ade32082b68daf025c746417d812e05f20bdc09702f5060604b818086c301d41b0436380ea0d8a369c0171f751b3e18c8ece8d87038c7aa46c1802e2c8235fc01716311af600b8b148ccf005c5884665802e2c322f1c017161116a600b8afc8b4f005c57c459f802e2bc22bec01715d115de00b8ae08903005c576447d802e2c121dbc01716390d9634486608603164c330419d829a07320cdc19d0cbe066a17cc59704990b5602880710e450b462cb83f28557016408c42a980ea0d92131cf850e41060e3b9872482cf0c0432982f88253215c31f863d02523c5c31e816311ce23b2094cabd0b422ae2076c7270e8902fe029816681031eb436f407980f202042fb85eb170a0a52040c07902c2005c16880811e062c146278bc500d206ac16a809316be039c09d80bf038211f47a240bf80f205847818bc516be04ec6278093002e2c1415581ab00d201cc04b864b0c923d340c281a5079a037c62980851d660e541b382631896313405f83091eb90206322864b05fe01e400b864901da2c445e782d50102070463d84dd09a227b2040cb85171e2d9407380171622020409c8069179e1fec7a68185169103b61688fab0c8a192c17f807905520b54040813901da01a40db8183038211f41db8b4f01ce04a21dbc1b7076d11f62059004876f01a404980970c7e19041db8181030a3d4a1dbc0690126402a0c1c0790c8a192c17f8fab0552020409c80ed036e01a41558073012e192431f86411e9a060c0d280e501be0214131812982521b643c886c3076d098e03983ff01ba)))) (q (q (q (ReplayFast.packedGroup 6 0x7f41c583eb00ea01cc1098e2287d707f41c183eb00ea01cc1098e1e87d734dc0fe80290a92084c7da41fd9a6e01d4037802903fa1eb41f58e2119ba33841be8cd50a92083465e43eb80ea01bc3d6807300520dc41b58cc919ce335c2a4820d197d0fa63df8f2e83fb0d9c06a80c3088e20cc69b83e907d607f403a806f0e2a32f40398787841a331a38ac36b00de32ec0378073041a33120fec7f5004e006c01481fd0f0e2cbc26c82cb02410fae69b883307d20fac1b38cd90fea1364013801b0e2a0b1409047159a6e0d9c66c83eb10660fa43fa84d9004e006c09082cb0e29337e30a86288feb03540688f908fd7050c0d581d08e2b1fac3f487e70fea181431d8eb50b0e1c5266cc02b0036182c1a443e986ce01d40378cdf06e20dac6728cd907d23f3626e8691101d0fa6015801b07d20d1a7cac61d1f2920ce7e68d33109a119c4194fb38ba209d2710c07500e63ecc7104d3780de01d47f68c9f00e234dc0ac81450fad3e261b38f889fdb0de4793806f00e2324c64b81430fad3fa639d8f9b1db63e840068fc49fc7139c2c484fa9fb713ac2864fd9804e006c2538120999708346654fd58ae615c427585108a93141c59e45458a9217b42a24fcd9a663f327e9c01106b13e2e2838f8a936306344d84fcf8c1e19aa7e6c46d10853f2e2cb80b507f93f1e18583b89f8306c47a34fbf9e1e09ca64ac189192926c605189b102213ef659d80a29dcf16547734ebb8c320a7c75d4fbb83f63ee62ca866096530c1c5944fb580ea01cc0378cc71c0f08647034fb380ea01cc03783710712331a7d8ce9f04e53eb63eb883708de207a699cd33053e203a6a6c56d03f534ce30c862d0d1e203a653c13b194d04f609e8141028e34ca09ecd4d027a361279ac2031e6a04ba7d3c0270036047a7d2c5a10cd507f600d80290b26165c0fe4bb185962ec2790c2dd05820bfa3f0c7e11e413e5e0f787f09f2b01cc03882ed04d20a6a7c9c5950a253e3e27585469f17006c01481fa9f130354061844a9f0301cc03882e305213dfe357873b06ea0d44004807a9efb06b41674f7984d23dd616182b89ee70c1c1b583509ed7014406f80828e8710041e883b9065e1cbc3a14f67884a0d7a7b1c53318693d761f38f5b86260f127acc61d0cfd3d5e2478f149d4f0b147534f5588fe05ba7a9c3210bfd3d3606180c10626018401c4f4989223ae27a2c0df01093d0e02f85109e7f0b2c0d08b2b01e63c5279ec42106420f1a79dc7250efe15fa79bc77f0ed12ece1608bb29e4f01c403781589e431f2c3ea810d0f9d1f8678f87e102161f8a78fc109020e1ff278ec073041600bc06e4f178c820b043304ee58d223b92781c0530f313bd627384f89de7129426f4c6f8c3a0b8c6374ecf8b0e12ac76785d90b9e15fc795866a9dc718f478982610b613b3e255858717761fea765c65d0cb606840cf805901753ace2758eb2972716342ce84e7172615fa3fdc4ab09051df63fd877c9d8f166c274857e9d8b0b2c2cb80b504a13b0e19c834100713a2e3038e8a9d7f383470a857b1c393af630b8ebb8d1e18aa759c5690a153ac621d84e29d5b0254016801d012e047c0d14eab894e0fe274fc7730e2d3a461648c4c9d1b35240c48cee8ddb1bb43214e8b8e2a1c226f7c7a31e1e1c22645c6011915344627384fa99173f2c640c5630c4531f61d9857e98f7157c27d4c798766120a639c3b30b091d6e38d875a98df1a2c34045238a4617fa634c7250d4a170a633c7250ee613e2630c77f0b01317600e802f03f531665ac858098ab18ec39c4c5388960fe2627c2671da1221625584848f2300f403d88850f21313604a8097094a0682625c18d030e3442621c25703c6082a0f3c1e703d217fa61ec6530c9a191413785ff03d23bb261dc0910d8930d60ed820a98672e3c16580b895cb0c445724c318a3e0d5a617c09308161cfa259c4cf096530b626784d51bdd30ae309866c985310941b14c259a4601146ad4c238b1a2ea23dfc7bf0f4130862288484983b0f4c1e88cf896a72d4c2c04b2196420d4260cc14519d1305e01e83d30145304e23f83b8981f15ec1dd4c0b88a23a9245ec04d1179301e04c825901b91b2e1c1845d0d9601ea5fec0e701d633aa365c6cb02212fee07f8f1497eb01a47a24bf180c62fb628381fa97c3018c01c4bdf8d1219f25ebc4f1179f187c2ff41d783ae08a25e6c4110a2e0d4a5e4c0db0192082c0108084972b10745ca4bc583563e240964bc38b022efe1668223056d2eee3b587c90ed21dfc2ce857f0b9a19aa5d9c2d704d20ada5d8c4a7016a06925d7c5630abe26a25d4c4e509f5048e3478660823b048c00f811c974f16743364b9f8c0a1c925cec0e108912e6e151862c972b0c641af46ed8dda06425c9c4f90eee1e2a1a6c6070e490d161a2802306992e3e07080ba971b01741f38b8186260d1a5bfc7590e812dee392877f0b092dde2fc850d0a16018c18a83468e3f1c7c77d8eb496e712840bb849696e313bc01c4b658956121a1edc58f07b52d8e27784ed00712d7e161866096b31dfc39242b184ce0ac25abc1dd04712d4e3d2878a969f11442444b4b8126103439f4b49893e126a4efc1cb13be02825a2c05d01712cfe7cf8f4106263b0259ec05f03f52cee35a8736966f01140348b33024e2cd67bb86b2966706340504b2f8c16) (ReplayFast.packedGroup 6 0x17fa811d0230471424e788829b053a04da055c4a70155424630287389da73b4c77a502389de408a845c71b21153a9e3208ea6a11f018c1a4508d8b4a184c335508b8ba209ca844c5e10bca15027c4c2dd1f11421e1118bb2a10b09a45d982d70c320a7c226829296e3144c286834316e1420e74f8278a1030b1424f8177092e17e42fe87a70a220f9c0d0507f8bf61e9a83ec461144d41ee2338a1ca0f32efc33650778cfa16642bf4fcd89420b147e64f53863e3d4a1f5c3eb0c8541d6392877f20e52a5e2318a96a0db1624836507389d216942bf48f38b1623ca7dacfb5058a05dc0d05071858209a416b82b8957f134c55f506f92b61644497506d8b1624b2835c05b01711e063c087830e361d64834c2770bba117a2eac7190e361d6432185d508bd419e176861d0d013f667ec845ea0cb19041348bd6a0c70c6420e83c69f133e2434050618c6e139c2c48ed309f53cee31b84e70b123cea82fc31f02023b5c7a04b5f8c822d7a822c0c70192411282ecf41082a0ff277fceff0911048e16381229ffb1e2c3bb8ef49353180430189a8904b1a1c7fe41fd83fa209282dcfd50a25416606b80d92089415e0718084a0ab10c42b285c2a0a710f406e50518c121a34330504f82e20682826c3211e81412e176861d0d09313e31d8607189d41263ac87809fdb3fb42e385c90b0a3cdc2444fed8f622dec3b38feca08f0c84189850a83d307a40ee850ca08b08fc01b8f40a0672624819898ea087154c7d29019a0321f12820c467144540fe19e8eb2a07b06f407c817c8d070b74341500d8c6a403281dc7a30c4540ce81989929f671ce435087a31df63ecc31145498ace15225bfcb7f08bd40e63c490378f2a170a81ac4310b853e963098fa4a0673b3c4c5503189ce31ea817c2eb052935660868d58a05b16845414ff988ca3fe2236c46d142540ae22887faa007400c4ca423b8ac208ea814c02303f5409e01480d3047d1a0e34586828247182409150258b362a12811c1dd0a2140862a585430ad63b8280fc0d3007140762308a22867f0cfc1fe501b868607cc28850198f4a3cba809c6010c0a2642808c5a11855403e0f68278a01b1ce43d18f2e978b01a45e24b7b8c6e2dea805c60f1915401e2318842a00b180c7e5500388c225e27ffc1e304ae08fa341c6830d02186c6734ffd8c2a1a027fdc46108c628927fcc46110e52f5626784d517a93f2e31b85891f953f662ee82749f97139c5bd46ed8c0a04343764ac98b1a2b227c8c46313393d5631a863713553cfe2528f3e90d706bc4354113809a044a654c40f19511d0e184874289671014259453b884a14ea63dc58d18f526e604a89b89d9f16747674ec7836a3d525ddc587177530c62088c30963b129458e4b33808a2cca1dec40d07791ede03687b68f6700f43d947af8c021eba65dc4a11fb130ce2008cba898f07042634c238382327a419c04510652ed62538fca975b161c7634bab8a9e308a5d1c0e11865049e03481268f0b0b043c24ba1811e18fc0498bad1de22eac0488ba31f562e8480e8bb50be617ac7c84ff18c7e19040c080351e9603647a081bf00f11e36068806f0c7e035431e878d09961afa710c68b1c4133260e08cc899bf1a1c66f4f4580a23d1236bc1c10dad3c063438f009f6b3ed405d8021004608e47f7c0db078d3fb62ec84889fb305dc24c4fcd82ee125c2fe8eec9f6b031c0648239006e0f1a7d6c42704b603727c8c51f0a9620fa7c6c2b305fd3e2e303863b0e493e262f882b69ecf0b7417f4f578ace18ac13e854296b3181c5ac4f1184d20a4a63dc1ef18f5388e16e867e9c430b8c7ac411388ba044a70fc033003e07ea703cf8d000600445904de78bfa0a5a6b0c6a900f51e7602a879c9a6f0c1c1aa4ce78842096c2d94ce583b2080a529c6890d0128e602f8120946b161c2c7858d14a528ce5198a350b3628e2519c5a10b3a28ca670c61f09d6150266cc5650ac628c2664c1011ead26e603780df1371331e028839f1e892c6606f8b18998b014c078814f023532fe2ff8317197b13cc01c4cbb86120f441dc48a98a563d9a226c1e30899228e1098e06898f107c24884c68b63228c0f788a88b5f16bc06d85b0996b0b24656c68b05f932a6047806d036a1a8c7b94ca580ae0e740414ca381121e6406480231dc120de2c884f88feb20b4231883683fb1fd40fe837900e201bc0398ca506d60ddc6548cad1f1608346514cab894e069264fc49102f930ee0fa85108faf1c4c3868c3a83fb07f409f87d6993b0f7c2234c5b83723f1241ac3df068d0e161c28c5a8feb1fd441a807500e6084c6f349b18d6a0282459c01b116520d60fe87f5028e1f5e037810500e21f5a3fac7f503f920ce0c680a28feb01bc03a8071195604fc08287d782b21f5a3dfc6cd0dc51eb602289b08f1b12a406a80d100de00ac013863f1ec23c643c688348a9313ac28544db858a05f21f5c71b04f107f61f583670056006c0fe84a3094a0d1c013801b024201d403784db193e0e0c6b044db86f20dac64e41fd86ce01c403781fd02b23eb20fec3eb06ce07f406a80c31fb211120fec1fd0952138441943eb83fa15243d687bf095201bc1b884db07d620da3dfc07500de12a466e84cf09b620da3d6c3790426388238ac6231e2209d22a4cf8903fa12a47e643eb89a232d20fec1fd06f2)) (q (ReplayFast.packedGroup 6 0x30ec0ef47b584d23bb415c87a704460b342b3859d0ce21f0c3c4858109d22a62313c1e9210a05dc53981610c0e189c49587410ed62a6c53287b5129515262a4833908b51ed62288e9b1489189e0f48937140a164c0bb8a8312aa29cc30385870e821dac35087570e721e5484d8161012e16743da8451169e0eb431384510c321fbc865850b064a117c085862f05422182313c4a70b2615342b686270b8610a41f983f9064a064c7a2845f02be042c43747b582ee252a0f4c7b503d226864c88f91134907a616289ab02ee42a477e89ab03d21ed48098ea1095224bc23189a09d970b148408ecb019213224d0cf55131e26844c94efd932a1ed64d5817720e2181c4d582c502ee1ed485481e9216e26ac75084a920561ce43e18a0d1412167433882cd1df940ae31a863715a1408e20f83c69e1b3bb415c825920451ed64d58177058a42a44d581e91d4212a48158efd059a118c49787b512793bf6162817721020aec04c8f0d1df940ae502892b02ee128416286350f6a0b3415c82651da204140cf4ea182ee1284850849895770aec1118580935726ac4ce89ab151b26542318986947b12a483b49a18b3a1ec47478fce930b0584750898492ff268c4bf898913421d043d8876b1d1e1dc485a49ab83d226ac5498abb216e181c16287410ed629b42288aaf147a42a40b090c4947b29b455784510c0e28f455d90b70e821dac52683b320562aca51eca51158a427c75249ab93562a342318a62935707a44d58a3c8d2b1a5439583309357118c4d54ab583da143a53dc4eb0a1d29e61628ab494e312a434049ab84d218e4303892b0e821dac54d8451058a29141d98e9b02c23bb41118b7b0b9a176c16286070d421e943118ed10a9a04144d587a6947b28ec51e89290c720b14854902102c2088c86b8a6a947b28ec51e892914d60ecc5378607058a161251ec9290c72181c1628a3d0e821ec43b58e8f0ee229e453d90a9204205841118a7094f329e416290b4a1b712a424149299252162c49c4ab5a15205c40b98ab4a0673a8461049ab8cb6067a4c4c8f311fd26164428b4f130a0ecc4d5497b92f626244c783b3206543662288e9aa047408c11c90d3804200dc1a34ab59766113430e909294e718e431b8ab494e329cc51e8a7114f2434c86bc3b31fd91e9e33987a70a192f3e30584eb179d2af631b8abc910b1144442492b92aa162c49550d3947a162c53c50d18bae09ca865c4ef09da432a0efc2c50ce6164c285850d0676077c8655035a176262c81a897696a72d4c31150bb8b0e24e2539c6390c6e29ca7a1c50b0a2613bc0fa4a83894e164c01180b106864172401c59d20a919e65418a888ce717ec277909c84df0b1415c82bb004a09bc4014235823e43420f4d09b094e164c162823502ee314c0f4867905720aec2fe85fb04e2026424d867301620d0c7a181a283d30b1411a817718a6420425385930992033c06a83c10846109c7fd8b4906760cf41a185ef0bf217f422c80391dda11340f4854b0ae1420606590ae9ff710641e083f298a7164c8408cba9877025404d80c1019e314a11ac235067a11b2012c097004a433a236cc3b1ff611b45364cbfa0f6432c013845b197d41ee019845b21753e5686482b6997f182c85d8cbf1dae01cc03a80d30b6a152a61dca6520f62a72401d0d3219519d604b802f213908d62c990d710063e5484d84a70b260b1482e8c3b012a02c42f88675046a0ada61dc4a70b26417461d8095016242ec86550d78b26200c84d8693094e164c82e809501622ecc11ad02301a608d48654c3b858a17e42fe845b0a2205cc3d34803806e008c2768c3a9003200c40090caa03f185416e90c11e02109c26180cb203d268631c86371341435620f84c8a1a7034c11c50d1858a067a867c2b90576026486450cd812e026415d50cb858a432401c81732139432613782710071431e27781ea9da3181c76850c59d36293255dc6390c6e2aea82ed05d07f5407e0e090ae987b096c33f467382ee0b1484d83c30ce619e461e901f1df9430e0888f330399430634582dd0d0142fe3d887671d3542f618983c6a177182c320826f09de17fa767c3b31d9d42e62c38966978716747e745a589d216945e18c2a92cb161c4b250b792ca162c498492f8b0e24ba849c2d704d2424a85ac59d0766160c856857f04460b342ec82bb02c23a6a83fc50b20fe144a807c105201d42ce747908ca163151c2a184251dc142be06b81c71df940fe2c9903ea137182c2c98ea68ff70b347c445858c6e1ec43b387250efe12ac5b287fb02c217642e785850cde088c84d4f898c3209a41628f88a15b16742bf85cd0cd92af631a8639157942ae0bb90a984d20bb415c502184d20bb415b4fcd8c2e129c0bb8fcd07860f0424b844d202e17e4810491992aa24e42318919210a2592850c4a11f9a3ed42c990809f130ae415b817102e611348504a8394e63e245414cbf8c8200e41378cbe9f7f0c4c1e5492f8b1e24ba7c4c4ab1f491a0e16086830d163e224adc58d12b53a7674e87a30bb63efa853c5d11f61429602c80b6a1471dac2c88740951f12ac54750a185363c441508136a13f12ac54e509d9dda0ae412c8238952b183c54a509b859a0aea1c3c38707020ddc72e4a5b8c1e184452d509984d20ba415b50978b4a41cc7958c2aa12b182432082690c32) (ReplayFast.packedGroup 6 0x25fc49381df12b21624273860f047525fe48c88fa92f7156c80c8bc292e3118c499496b82e2424a4b3c2d712c70a740b3495b93ce10ca4a6cffd0ce525060ec87d6924f29e44f689199266118c0efc1df128d23ce235888c8eb71d6c22f48e9890a1c42442d0090ec612ba0efd08503be27b23fdc09b11d11fbe2ce87ee8c5715ac66f41dfa10a077a313ce9f18f515263398f2b0ce108d6150862a83bf077c4a0854903be08d43138aa703be2a3c3138abd1546265c2ce86070ff515262a481610c4e08d455e888511e51fee35387fa910b180c4f587b10ece22144f148f38c4e25223fdc7fb0ce11e9e7b78fa31865152611a82c50c1209a430c85488ce7139c2c043c18b3a160211ac627046a12840bb82c5129a17f484e8eed0042256c84084c9019202ec0d04235878212840bb862703be0b1449385fd08ae42740108349046a1e9c84084c90ce63fea3d3c2c502ee189c49385fd09420ae41668eed04460f040ef8499075a3f3448c858711e61e9c2308a1e91e712840bb8499075a40123d3ca81212e29f211ac2c502ee189c49385fd213a008422c84a104690f0631383c1094205dc0ef82c5129a17bc2fe8457213a3bb44798021089a067c1a5895b21021e9c26482a108460a5c0a783a292b712840bb8fb5093125362508177058a2dcc24d908121a923ce250817711e525062c3895a87830f0449ac1df128119ce2f7864f0cdf0a8431643c183be0f042c4895a87830b140bb8627124e17f415c8eed0ce617bc2508ef9059a427401488f7126a301c15083c10c5e18b465d854d0ad6193c2548ffb064a181c49e896712be184c337493d8c6e3b4a49ac177058a189c49385fd1dda088c33a88f70c0e12848578499075a3f2c48c46738ce6249e0bb82c516922dcc1e090810991248e31c86371299245e7d88d1091ff18e431b8ab691f31c942738c6091eb042c43648f3858a29cc84e4861883e130a400c4211ea63d0221ac43520a51ed679b857e87b30ecc1ec4793a0da41ba2a4c641213a3bb401985488cd70c741544549806e116c0f3426f8c0641820f4c19f15f206820efc66b100205dc13781e90ffa263c4378ea10a92264c25481df0b3a15342b3856d206a2634859879288df11bc50947a7971e0682335c80102ee09bc162866b03d2268c2c387a71d4215244d384a90b261ed23d3c861200519e633c8a1c8cd720040bb826f03d219ac69981df0ada1e9a335c80110de1526335854890df0b148554801900209bc16281e910de407c4b8486fa03e21bc47a487789d63d5a437c46112d621862b68cde9003200413788fe9003200413788f890032184137886f10ee2a0c4d58593067a15b428584ef09da200243bc86f04de0b144c589a70c0a25fa437c86110de0cf4541859313560b142b6907f0a16025c43b486f935609bc4bd860511e62af44c2886e91e3107c7cf486190c226aa45cc4151f3d21d6798873690c34214137897111ea1e9e23088f0890b1d9c242467988d22232237c46f10f909be0f4908504dd19ce0bb84a1058a22e2137c1e90c4e09ba2c2c05d034509be339826f0a9305dc16281e91d4234cc0ef82691d961e9a137c6730a9219e4137860703d221d42c248039d86142a2c2cabd125e1d043b587390f860b144308161122e200c2c284ab110a0ecc8468a3e90eb2a0c2c986790ce609bc0f4858710ea0cf47a1487590ea24f430c846108ca18bc150887890eb0b142c982690f4e058433a8a83157a181c491893510ee181c35087570c861c6c30c850d0a1607b419290690216118443a82a10c5d248e16282690cea12ac3a08d330ed6432c242844f2129200e52790d914dd19e6339826f03d219e42a4c1e90c2e13ac162860b0c8209a484a880310c205cc49185490c9e18ac7c4845b04fa0c742a3492389d6425430b8b770c9e18a2489c27d056d200e16282690cea13ac2c98a830a160cec65f4679957a181c1628803125e218439c874102c219e2401c2c504d219d42c98a8310060cf428588779a66432a401c2c504d2164c3d381610c32200c85d846108ca18bc150887690072af439c87410cf31f0c3b5867913f622144b3467383d219cc49789ff0c6e159c2b6854d04de181c39c879513b618dc303892f0e721e542ce85c3085e10c44eb467393fe07a4137867318a6161c16281770952159c2b6826905720b34401907d14dd200e30389330cde11843098a208ce707a44ff85670ada09bc16289a50b0e18dc30389130e721d043ca876b1006249c339896290072214401892293b7276c50386738b364152335c2c502ee19cc25081e904d2425455d909d08b20a843354abb858a05dc0f4856d04d21864786864f0c5929ce0108033046927fe0f4826f127215b480e49a582c219cc1628269213a42544a5c033006e116a137c1e90c4e09ba49bc3410a1d22e62fe8459213a19ae01082348c4f0bb47c4426f83d24214502826f1256189c30381e9058a18d44aa87390f621f0c3b8886f1d4212a42ce866b0ce217341668aba90df0b14430c2690c32427401b907a84df09bc50247ef8b362b02137c1e90c4e255416285930b0e09bc62984a90f6909be16285930c4e09bc13487a684df2a0c0f486270c0e255431b82c50b26161c39c87c30ce6159c45c859d0a220cec13782cd185627fa0efc4a70b260b1483f833d0686))) (q (q (ReplayFast.packedGroup 6 0x226e231846b113543e646a810b116143de30586090ac6157c5524ff988d6223a11dc60908ba013418383331ff2044c53684e50b22184411d50f5809a3fe2879c995021a29925a9c61f053525662c583b312b1154e274859b0aa62d4a878c0f3184543be18f848d1e8143b653180388c5718ac43f489d8bfe0a142a5462b8cf223cc315889ca1d708cc15e50e983de249a780c6390d4138262ca850c87ef1a1c1fb8f00999716647104cc19c12332c6604e09842608647044dbb836206d46dd50e789a6073a872c067201100be01b802f005200841628f94a1c7076c59e50c381ce06ac86150e1893a12940be4f0d80a23c3286fc05b171d373e65e831300f1370621390149a1f373c6e08d0ea15b164c2894dcf831a343a540c5ef15011f1e048808f1b9d1a9e0d686c68cdb16bc2d984270d01171e12d823e8b8b18dc2c385c50efe15fc85685c70d4d17163e387250b8a19b286ed0dd1c16083470d50dd8436085470250d98d160b943404d4b91da350601180849a2f35040c48d4a9a1f345c0c38d0e9b83062c6e04ac78ac6157c2ab8ac6a1af010403d50d5807a0282865c0eb02d508de16481a083cf079c11b50c5883e12447ad50bf883e3d6a85dc14310a542de25780e5216b11ec0be4d7f835a35fa859cff1090142be1c6835ca1570c2c2048352a14f00f403d50a1818a0364223509d882a42f284bc28b0502059a7fac1ab1fea3f1284acadd09c51aee39986baa11b01540fd81f5210b16542854e9f81f23a7a840c053023d41fe20e8319055141f61ca808495730dc455c507b8626408a74ec49d0972125a493ce9d0b9a249a74ece9d0c4541de10381f4a0df193c28643218bf2125c24d8321204541b620f83c490bb21744a35069895e05ac7b4876ea0c32e9c82ac2cd05f5414e17081668eeb1dd43e3500d8c02403281cd0390afd4106031898c973b0f945ce48f98c0623e281bc071219e03e401c50358462077a00cc73d0031407e2998ae49dfb00fc074818702d63bf403d501b84f60a0c3354cdf8372337a80cc40f1ee5404e2018f72a00f10241858350a00b0e344a7500381d206a40b5419d89a206bc0ce4ffd81f2308a365c03f0d953fee0dc812e9ff30c1c1b58fe988ba0cba59ac833166a049a538c2cd14e11df62c7877c8feb1fd44164fe580e201bc0ae47f58fea34cc80346838d061252157c267055d3f3e0e58fc900f521363c680d1004e3c5c33082c902f51fd669987f510993f3629f8aba9eff100c7bf4b8b83662e2a527c0b5149d19ce2c486729f971a447794ef58b2e406a755c5891de926e60e389b882eb12840ba4cbf8b2a3aaa4e9c63513a526a630389a898ef190465f466f8c321a343374a0b8c7e31dc7898ef100f1243e09f890e90ef06b4505461780d23fa21fbc61710ed0fd61fb865b07e93ed622e83329f630dfc590c04300f51e7e0a08f7f06ea3b6c3cf8015000a2c827c8c08f1f813e2602a8f089e7f1a2424e8f3e9eaf186c2d6867e9eab043475a4f4380c20d1a374c2310575063e0c786e91d690b9617382e501b93cfe25c84de94bb161c2c78a5c9e7302a412a4f3780ae1e62795c09501360fea17bc131052d009616280970132032c06682f700493c3606f80ba9e0b17ec2f682949dfb3da43554ef98a7a17fa769c2c916553b2e228845e9d5713bc0f8850c834703dc0d14cb3834a068407988d2994f00e40b990ce9937278c23389d8827b04f46598ca71935274e31d863713a537be04b80991dd9263604d8dee82eb05d44c64ea18cc23c140d04e9f837a04da485c0491215381e0df8f149bdf0c4c01c4d11879613b4189851099bf039c7e2425984b208fa114c57b045132fe01b80330c7e3c5479c80d9197b3d8403c4cbb863e0f12630d09f1525275e2fe85fb13ad2b367528acc98a7181c8094c3d84ba082a4bfc2ad12fd30ee250845902ea30ec811849a9877128451f8497078e05d476b4b9b826607225b9c61f157a17fa5a7c03f00f52ade55b8cb9042638125a4c0fd0bfd2af61358abc914b01744524b3f838a057257cc13102b12af613680389577097c1054ab7843208346614933926627d2556ccd10426386a547c0b51d552a062fe829288df3fe42374a7d80da381a53cc061023d29ce252905094c703d407b85fe949f129c5884a3f894212524edcdef1e5d26ae06e80a91e7d263622c849692f718445564945842a087c66142dba0323f3a16cc2d905b524ce4f1846b10d9222e531846b111519d622b83c68c5b251433a81df0c5a27fc21d84e1095225ec4a4462d928e077c252868d0c3218b41508933131a276a449ca6b08d6224a234ca6d112a11a451243bf877e3b2233ac2c504d219d40ef868920420bb47ac82f104b626aa1dfcb3f077e3b32503c46708e621f242ec93308d621724ffc93308ce24824fdd04114d50f8e1f1866093b721742348920935726ac34484a5086e138a4ebc32321911fee21087fa935700a411c49a783be1a4416289a585ae0bfa4d1c6350c6e2a2249ac32d1269264e3bd9036890b12143d8498f9f461d3a4c6c68d1d61262e3468b9a85e30b141788171057124d61958a10887f114453642ef85de30f415b4437887e10dc06e41df83be24d24c2cf371d3525fe0748fe492b315fc79b848692ab18dc85f4927a14e13ea48cc4f11979077e48c89551232) (ReplayFast.packedGroup 6 0x100c0658cf100d6069c87986dd1f0a1cf41a880111f41452639d8edb21e7050c8795127a24e340c0659147842a33c28a1c1390111449e0658cf1223e3244361820d19dd448e0a98088a23f032c8935115a0fe33f2654c533041532960a18cec960b4434682435f8e3e3db2065d11506be32448a580ca8a631b7439e835686bf0d7c67685310a5a14cc6828cfb0286451c6764531840e340c10d8cef00aa07ec275908d15ba44221afc0c501ae30d41058cef004200dc7b6808502720d7c10d8d0286bf33b4582835f073e33e467d8cff21e63b7480940cb81ae32440658135986a4502065d1431a06324428a852d0a6614c46828cfb082232946748b2919f203440658b251646081c8918289026a2f846774ca5a29233b2108cced028633a467a911f22963244676814319d206f46758139018a3db402a8cef194a08446814ca5829a324409c8ca519f202241cb8ca919f5452e0a68ceca293450c68180d9164a2c8c67a91491a0a451c67d85332035452606c80d70a5a16ca8a3c1a70822451630b8bc501220d660088cf306b214546215143843e32428a0c21919dd44fe0db912a97db076c5f6513d851217fc18b80fd08b544ee18483baa2730c2c1a94f358b7a3412007c1b700d2003c7d08f871fa2004c101400f801a003c79a5137a26e33a25a4c0fb169144de1458cf6a26b16ec681513384fe33d2898c73b1db604b21afc3970a662f241af512f854e06140bd512d835a1cfa895c0911f4144a638f8c9102be0a04893c21319e1085e10b8d02a24b0c6436f5123841e448667a911f850233c25f0c31717c1445688a8cf4a23b1704681511b95ea30ca88cc5bf1a09445e2df8cfea22b0a046745113850233d2877c41f21dd444613e8cf4a21f0e4469f510d8b7a340a885c215041a084c6818cef192216fc3618cfea13b0f7c84e51098b8233fa655c2c519551c7e0a98cf48a3f147c183841106b10abe38f82ae8a4714a42915107871e22a24e4c637139129d6235847114e934c60a2814b029a34c2882c9e9118a04344ba49c98c7218ec4e45103a20635b41ea8cfea2070f5c1e88cfca20300645a850fd960e3aa458750f78c160ed2879c1ab025943a60488bf4a19f3234638851f18353e56031834a9f1b01640904ea980ba182c7544f738e9e3e8c1dd4f3b80c20482754c31321f908b6305802104592d8600c8b609d1b10941544dbf9b7e146428d8c749b7f307c28b8c0c9a932fd430b8cd1802a0d4265cccb91c16386c1078cd09973352410b821119713526702821d19852ab64a28aac998303fc0bd4b939982352410f8b929a93086c66042358c3208d269fc057010925562c58954907720c4231883a9027158c4094d15821a3b4265bc4a506c91ed61d9858b0f6a120a409c8470a9a3aec4094c958c063cea5ecc5971d512f467468d3e979734546df818b1a912f1e1348dee977b325464b4bb799de13dc67c4b97893a126a5c9c215196d1ede0c481cc8577026404b82c30575029e3db80a71d8d2dc62c98b7096eb164c28545618ac243a25a0c2cb05fd0d9631e8364965b0ff41fc8325075a2e4a4cac2c3132a08cc7ca4995807205e4867495385863e34128488f9636223c64147658eca2642447c37518e11d9619689828097039c0954019911e041400c815f00960a744b744ff83de254a025c105111e00640af829d0096117487b860b09fe07bc4f744ff8c1613fc4f7423b8bb609ca025d0f70096261c3058a670c12249c5364019911e04e487b86570c9a006422e823b0eca3114631815315ba2e5c2718c83024e06ac26a8f850de643cc4734765a1ee223c00c845d047604e432b864d0d3e0e741cf8c3718be138c0a984d51712049c0d589951f0a043437988e68d3f182c30485728477195c326860917b22f1c1ce8add09c611b200cc0190097182c53381ef130d0066025888f027243dc00c823b17ee2f8c0a98b7901ce049c36a86dd1e621d9434f8f45165a01140c681108d3f0d9c1cf847509aa2fba11dc88f027243dc41783670d3e31140a98b9701ce049c36a86dd0e5a3cc439e876508ea13546418add072a318c638830704760d5234fc82f0c1601540fd81dd03aa07dc36191010d3d20be305805503f607740fb86590caa2d0234fc88f02720d9c1ce869f02a630dc61f8c3909aa100c23a8f7310571cd43ae469f905620bc53284d518be31ac5c8804d060e039c34f81268033182c3048bc117b22edc0a981f70d8601545ba8bd103f601a407381d503ba2ef40489101179611b41ce8bc7009a404c1838018a203196432a839716833d14128404ba1ee195c32684cd09c6012c5a08bd90d862eda5a0c0e3111e04e488186971e8a02145f18b2d0076054c0c690c316f1012e32b864d09c6133444790f70c161824025910122063d142b98139188a2d040a9818d21862e5a881c88f027243dc1b3839f08ea31143ae81531eee049c5cb51018c1618245ec839f0ae5223e32c864d0c12223c09f814917822dd41528ed584fe0bfa447c609111e225227fc58d09fe1e0c38d90d11da9223e431888f03de43dc493c58d124d223e305888e898b13148034c7f8d6a20ca5eacbd518fe2f4287fc7350e5531fe26884d518fd43f61f3834aa1f70fb45a24fbd871a0e4c6314a77a00e0f4c7de493d8b1224f2432c05710c9220e53b84711105)) (q (ReplayFast.packedGroup 6 0xd8c0088d488a3f032c88b436382860dc43864361872e14cc5e483628197032c1cf80e31a95032e2a683611a0a0e7c38f8ce919da038c8a180cb1a02104c0d58cfb120a015c30b8cf90a3e4514678471f82f2003c38f81368e1b06ac10b424f88060da412746e79a0a108467e84271a020dc4185809300da0ffc55f8f5e8d8f3e6c1a841e383c632a229ac2a71ef9143e208850f19e60244582837904fa33dc1408ce9183206dc6a4450f98862c121b0c36101c604d21b0c3611a0512ce0d681d086c3106c007836119e2084c5fe8c9086c3097c2968f1c86bf0c448834359888e128c2254263835e30ba09acc91042604d46784179806a143c67d836119d605e41ff840f0812340467e84911e8105e6676835904c634140bc835f19d203940d584b284c7098c582435984c633c41ac910b1a090d661af8ce901ca098412d8cf719e606dc4e5426384c60d7c674825d19ee06dc12b8cf3012214d2131c35f19d203941318d0502f23e1c0d58cec84c716fc1318d0106be33a4013802d001e33fc20c8ced01ba06ac0718c910282098c680836119d6143c67d835f19d203945fa8a7d01260dbc67e8cf909223aba131c50f19f603941af8ce91ff61b7439e8f8504c633c40dc80691f0e44ac1ac417986c233ac01a80330122024c679817919f9098e1af8ce903720394676910b1a0a12cc019809119e6171c1b08ceb06be33a407282a7056633dc7fd82631ef905e6210823f02f23d021b0c3610e1a33c4363850f19f6009c016800f07fe100c5db43618dce34143868cf106be33a40d8850f19f6039401a80db04c2096c67b8cf3055a0d8470386c68dcf143c3738cfa8e1b1b1c2878cfb004e00b400783ff0822100c6828cff04be0374071813519211b9e20886c786be33a404781b10a6b03947c345238a7e3cd2287c35f19d2039428783ff084610746808cfd0372024c7c3450f806a3b841af850f1db61abc2918c910a6a33c43638cff18323ec410f8cf9203e340a363c393071a3064681900119f114d638585238a1e1b743aa8367072a0e446768cff19f213546a086c68a1f0d7c6748035164a2c8c28781b119d603fc08082a90a4614d467f8d0507264432291c035164a2c8c15485352231143e1af8ce901ca32947e243618dce1c340ec87b886bf0d842878d0504be33c400f80c704260d7c648450fa21644821b0c361226633da1b0c0f919d603ec0728033059a0d8460e86e50a46109c210850f1a01148e1b0911319e203f407d8b2516462e2c29182151a05381e0b7840908f63d0467e4b8b86c203e467580fb183a3fcc1668033047216e467986631715143e67e8ec7055a143a60ec36101f233ac0d9911319e201ac04780fd01f62c945919009183a100c2008cfb19fa14d483f4c1d81f233ac0d9808f222633c40359009005a009c00783ff176f037467f80e30e17084c648450f847233ca1b0cd0501f233ac0d982cd222633c403580fb006608e467981d9055a1ee404780e50e163edc3728f6f02de1044206847b19f63bc467e4239847e3dd411c412f825e3b74803421d8a6e3be20f2cf75089a0afa0f1c037055241fc746836107fe108c67e8d051a02381c67881e319e615ec0f28397071e324467c8c1d099e0c247b98c4883cb076c67781e51a06143c10e8c90957f06e40dd91368a1f340c6808429072233b4270850f176e2afa703c4231a020ffc89a8397071e324467c8c1d099e0c24624874f041e3e8c67783bb03ba15ec67948ed872623b209ac25f043e340c29681349a831cf467c8d41202633ea6a0c5c10b7e340c6828c318a5641fa363c42919fa440c2008432879b33b40a1806b012606bc20284d5001e0f343638fc117ea061439390b719d52ff6106821519de1b0c681481990322c168858cf09033010c183841106d614541a9873d0d6201ec1408c188637053403d421199922272065c0e3083201bc00780cb1a06204c06e8b0504be451a065cadd0d86038c20c80cb19f601bc0078cf9060e0dac1088cfd0136037467a8ced19de448c67481ab042e1044682825f041a33c210bc61706a108460658cfb19f20dac67680e30126102467a912319d206ac6a440cb9286008c0658d03120a080e676831919fa024c1888cf9063600d45918cff07ea440c20084d506fa10cc40c874f0e9a3e8c39f912d186606a467b847b19d626d48328e06819744244a180e31a81003e88f8c91001e0d9c8938cff018a34fc1be8cf8801f449c67f800f080a34040e28ce919da07045fe84d502863fd2007d12719fe085c0078ced019633c403581a720121bd41018ce9038a340426981d1038a08446804203819633c4035800f034e3e847e88203002612ce0a18bf4801f032c678808f19d606f40df8ce9001e33da10bc515096633ec8938cff042e32446769115072233e426a8c31096633ec83f912719fe032c678806b034e440c219873f0e9944562598cfb01b20d8a10bc515096633ec0658cf101b2445467c8ae5042d44568a5912719fe032c678806b034e3ec43548f770e7e023c0068ceb1f8a06f46744c3181264452259c4b3224e33fc8a68ce919da071468084d309c20dc450e44b3a24e33fc201914d19d206f4675808f034e032c678806b20121d8c7d08f9b038a340406c80d706ce12cc1ab8c310cc614542db8d04a29b33b48938cff06e2) (q (ReplayFast.packedGroup 6 0x7ea79dcf3b07693ea66b983631ad10ed602a83b49e7733841c88eb28e1b1c3403c4dc389d2166c3da4d878d1213726bfca391e7614422a9c6110aa535f602d81fa93ab18d431d89d489b7136c0d881ab036e370a26dc4db035206cc6c344db9afe35f21f5c607021a0faa15fc4db057d3e260398039041611645e74f8788422aec7ad845904393dd62b48ce09ee710841e34b3b96762c023f6c09504961fb27b8c0991f59216e047885a9ecb12ac5134f6385360a747f54f5f89aa36da567c06f00a643b2565cacb159d3cd67638fa9200d3cce05a859720b93c962108f5a9e3b163c3d84a538c3a12e4529493d8c0624f2784c6011f653c1e2b48fda99af13ac3734c938286324a289c5130a1526462ce858718d123a62c686ba8a272d8c0f98512915f058c4748eb49033231c379425d9032097466b486780c622ba084c86721f20424083899090cf221c42c810d10cd3bf62e085bd1c01245e13381ef122d29062c38a40900717ec13688029df3197c32e83210a2132c611f824a8f6f06a43db4b0584da2c1243bc1a9196111c623888769827010c6094edd881e0d5a1e0c587078100ce04890e4803f00cc00f4ecd85923ce2763c4091f8d33e63488cf88c330a8430c470d8c7a1c3275dc2411e0d05fe7b2817e973b10545ce4eb18842405a66fc13f19bd3aae0c3900280630a74829402580620092657c689195d3a9e0de8f249cbb038487d4ca780de3e2261dc6391fd9243e073890e934b0b1465349178b12245a2a4c5890a91175630285d4803f007c61d497b858e2692012c01d004921ce307897a88d321cc2344e0789463ac24a6c5891299379e249905e86bb1b3c1ae83f890c312444304de380be3c226e0c40b07a2134c619898f1891352e25184e30c9e0fca102c1bf180d065e0e080f3032e08126a0c4911d9921ae0a1886a99af17bc6f34cd599aa0de41b8836b19ad335666a838306fa337266ace5d07123352682c1df1a07165c7534d018de63e140934cff89ea15ba617c2c9185d2c962c78b24984f13ac7c78c270a8133f610381ea99f70b24181436589460d92242c163090933e625284dc99ef182c7dc456b8ad61bea568c5671d752b2e2ce85a115952b3e567859b15a10f0e24f859307860cec1fd4a078836112a44bca6f08d6225a4c9c58d0b3a264c7554873940e19e6439846b142511be237867914c91dd60488f708a43168480887750a412ea68418ba899eb12942714baba1062eaa679c1ef210631ea678cde51b1e05046614985876626142bf47738c023f5a35dc1ef047513ee024832f0d76028a11dc6070e4a190c3b9871b047613ea677c67b1b811e7e201879e99db06ac0e64ceb8292239a674c149117932c60a38efc995f186c25e85ab0cf9032e20680ca994b0c747704c9d8d223c5a648c59d0ce530be14e82fc983b11d43ae87610e6a1bcc1a880bd039920ae20784d106a220ac23a4c19881613442574c138706303e0ce8fc906352ff60a488e71e6622f25f8c0e90d952f262058c129777068402c819e976f1a842e984f8972b03cc0be4b8b80b202e25c3cb87043208346584b87995e084c6f1479980aa1e62592c42f0b852c8e2c7900c91f3162447c4b05a0e22ecc16b80f918860a6a30cc6190c5d2ba60998269205d1c0e2b18c810e06088241bc32d106d24de2758569126d2a56165819e951f2a3c54a4abf8b1a1582547c9eb05c6059c14e888a94fb10a427049cb8b1e31a2226c44d16a5136e26d82b6920b00d4011811888cb1194235847114c9226e20a83e51f3d220e44d888291e7193c32e82fa88cb2a742328a6c916b0b0417e487d90fa2252430c1c110c121fe1348bfa90fb21dc479887e90ef118c43e48198bde17f414a47b98b2e111a38fc3b31776121a386cdc11e251c2e039869c8dcf1654288452381d622d228fc325075a293a287c1c70991122e31c860520650a662cb8a8e840717ec2f6829283c710140dd873e82f30f9c7df413585920bfa065c309181d003e007850f019632448a081e3018e04d467d8f631a06076c291820a826b032c20881351a09003e2458cf1222233dc14c808f19d6003428f8ce9036e032c6488179001e33b40a08fc5170e1b6c0c2818304050a6628f8ce9036e032c64880670e7e3e843778f850a3e33a40db80cb1922019c0bc800f19da0a6443b8ceb225e3f0a34ec1db17c1147e0bc800f0a3d185e23189e28a6b0d9c367451fa25204da1e6c4150799078e0f1850f99e2122e065870a840b122c0be41e383c6097c682911703c6097c682910d040a1a7467d42058196324410281e304be34142878cf4840b078c12f8d05040a032c648821919de33d45f8881919f1078e03980cb1922019c00781e319fe310467e80930a3e33ec204830b043233bc67a8c3504fa0a0428a8cf719d206dc7d08f9b06f20d4a28fc1e319fe01cc007841701ba00c44098d030a660e4c57441e3a23a078c296911883c7078c67d800f0b7e1b9c78e41e38a66078a1acc44706b2112c2cb8ee4879b0e6464e40cb8196340c8a383cd1a0a032c681881300de003c12f851f01ba106c884451f8196340c0719108879b032c88642038a6a05ea065c0cb19fe1c7c674851f1a0a185c67d83970a5622a45ca8037040633f47e68d01079a33c230bc0cb19fe33b438f8ce906c7100c0d5814306e2) (ReplayFast.packedGroup 6 0x3941048509067a1f1c1b3808b04ae359c0978d6c81170a0c56e808b1a7114c60ed8ce103f512d62018407080239c2141c39d005a204c0ed805500de0a0a238c4e1172e132a141c1fb02623b0a045c1db073a04140d9828302722b7402a8d1d1b02368426d8d89011603a40c38f0d0482072c6c886f11ed205a2141cadd05160a0a12bc18b01fa06cc1c88add00aa01bc09c8dc517a637d47c88409096a37ea0c5c1b301fa04e456e84db04ae312c0c58add0366022a12bc05515ba06cc0ed8d1d1e1a2c64120818504ae36046d0897f1b21095e0d980fd0272136c0c5cd01039503f60d9802d10262b74390819b04ae03f4045847109b6062c093813b18963e1437981ca8317371468c818b027e214a238c367072200b40d9825700aa2b74390881301fa022c073819b1eda187c87b806f04fa0a1449286fb0d3a040c2fc8541166e11c46e28df51bf606c409744718356049c09d8f850de6312c42c84710399022e6c08d071b1206a40a4808a850709f46cc40fd80aa3db4064861f21ee076c037828b0512373c34e80fd18ad095e390819b15ba350c6a7800f031242ec69c82811aad06ce1b38add005a095c0d98d390722359c1418b6700aa43dc0ed806f03f6140c3ce428383b601541058c3d1576031c6ae8d751eda06dc28b8411027214c40964257805a204c56e805521ee076c037825703f6140c19c8ec302020a0c7b68bd3018e2dcc61a428383b601bc016881300aa07ec76180ff0202140c12b81b315ba43dc5e9815b050617fa12bc1b3005a204c1c8805521ee076c0378257059a13c47b680c7019230d46e7853d0a6e1e740fd453d99c20ed2278d0f703b607ec0ad85030a120cf44018ec3050604042ff863f1f7e01e212bc1b3005a204c1c88add06ce095c59b84f11b42394472b80e7035604ba278c1db157614dc29e825f00aa43dc037827d050a056c42f85ff02021a7212bcadd005a204c1c881db00de0ed46708ec3188630f40728da1028636847288e5b1c4e06ac20890e883f336b46c88da11b7201b45e68091035a104435141b3805a204c0ed805500de07e2016cadd09e200b40d98db683f303e47d641b395ba0a04723408b830e01144ef402d80aa076c0fd833903b607e455d85151a520d9c1c8825709e218a42018b99012e025406789d1005a34ec6d98d831a1244e4022818b13621cda016c055005a076c55d851521ee0a2c1408289043a116c23d8e43012a022c04b840300da44e439b8f9b1f463e8476383d31a4a06cc6894b998a120ce40fc81db157614dc694839109e218a402a90f700de200c7618b99051603f403c8b7297330ce455d85370a2a097c201806d06ce2e646d98f890f3a024c89c8d831f363e840d38dbb0366109c265867b1b4507e6278805503b601bc0fc820b019a031c7b681fb1d8604c42df8dbc9a532cdc6944c8586263212694c31303b601540fc820b01b607ec642c33d078d2cde189805500de076c4c6809b21ee10844e88abd1f0e0cf41da47c78f8e10847b046299b5e0a0471e44f184ae0e4456e836700aa43dc0ed806f09e235cc73a8c85027e012c0fd86dd0672142419e873d200e39fc04d898d10063e1c6708fef041513c61c8836703b6015403784f11886082c61e8abb019a031c06d8f6d027207ec19c833d1d860f1c07286291cf638bc7298407116f06dc87446298256100c03486dd1f0a1cf48038e35227e3962278c3670a2a22dc27886dd0e7a18a2278c4f104ae3544073813f025522de27883911bed1f1e04d8421078a200c7c4479d8672025c761810116e513c612b839106ce06ac3e384f1188614543ce81270dba3e1439e86f3116e33ac0c2818d1a52090448148b78a2a18a23cecd690806362a278c79d06ce2b741c887c7116e30d40fc861f0a2a06ac092825700aa01bc1da83390a120cf42788f6d02723ea407381270dba1cf459b84b5084218fc1e24b378c5238bc737840121d118a6201835689e3037c03f82510ca60b1c31482a51a462cdc6ad41f98c3e0e4402a8ce11e7615040fc859709e20d2a45bc3910f8e097c0d5806909aa0d8c7178e7b0122101c3f5cf510fd51f1e56e8367072239d412b8d73024e1b7439e90071cfe3214092805500de12d43908b371a5d12d60ed898d04da43dc0fd815b0a060cf414185ff08b23efa12bcadd096a095c45b81430f8e364c0aa8e469b27321407b826d03b601547b680c718ae30d23e3c8b701e6039425a825703560e441b381db00aa3f147c286f30f8e376c26a88e70f6e061469480df1716347619e81fa8f8f03940d58fc50dba1cf407984030f8e14541ab47c798861f1c5fa48b780de076c8208257096a0e4456e836700aa34747d680cd186a145445b8e751cfe10246c548b7916e095c25a839106c638f26c5d14906ad347602a81db00de03047d64c57979e07ea12bc25718ae368c13e8d9a98af015487b806f051602fc0788289051e315c060869c84af015487b806f059a095c05f80f105120a3c06080c91b9e1a7212bc4b5035a0e4456e805521ee076c0378b991b6e36bc201806d1b36095c59e88b7186a0a0c13d84eb0182298c34e425780aa031c12b8f6d017e364c09c8f5f01223d3a25ac4b502aa37a225ac3911bee2b746ff840300aa076c0378f6d0e42030468e808d1f5a039407880f31b1612d46e34fad9d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd840ed820b04ba036c06b80cd187a310c1cf8139005a0d9c02a812f05061384265847b0922136c2df816f1bb2375c2088307042d05be04780eb0e461b547c28f6902de0a3c71682ad1ca10a3e03484111f410a0e26485bf1c8904be0aa81251e0a0d9c03783230072039407984db08e213242df8e73025e39f207ec04b00fe05540d98125005a076c07e8c3d051d095e2ce85c4840310441ab412b9cee34dc734404b840218f419981b303b601540168257187a2aec10580cd018e14e41008f590d120a0c2808c430c9e3db40fa865304a2198c0fd84f502720d9c1698d651ad6012c2148b9d025610246b842d3836e039c7e286db03060b4a280cd5f1c9e11744f142838a260a0c016825703b630f40d981250a020a3c1cf83610d391406289828303b6095c61e8abb04020154105861d0d0a18f40fd80db01ae033487b806f04f605a4199818b0b7a140472945138506076c12b8c43187a2aec10080550416031c7b681b3024a1874342863d03f604e406d80d7019a43dc037862904f6144c1998169031616f42808b631c5e39bc072853c8c53076c12b80550416031c7b681b3024a056a289d0ef0bfe13b45b18d4102050cce12b805503b6082c06380db187a06cc092802d21ee202480d828e8507076c12b8c43187a2aec1008f590c9e015410581b30c3a07d43298251005a1a2434281fb01b6035c0b4847b082201540638f6d027203341b385bd0b7e04ac1418d631c521c04726428381b6031c3618449173a0f3c79a8e64825713d41b3806f060e27f439b873b0e5a3b6c141812b025a03940db8513073e3572100c25700aa076c0fd82010ada18a403b86f6840318a40ed825700aa082c0638f6d03da080403b83328e03039c45b46f7959621cc0f682010e051a8e16182b686671864199469d8b7e3942314c1db04ae2aec62180550416031c7b681fb09ea04e406d8c3d036600b41b38629073e0d840258e771ad639547188e6101ce117402681b7116e3f1425a86d50e5a0a0c19a8305079e0f1a025c04b0d3a393c7158e69036e02442018d488097012c09681b71abd1a7618386d50dba1cb439e8283202635d2314c53903b6095c55d80550416031c7b681fb09ea04e406d80cd187a06cc092802d06ce43dc0378619051e09ec84685f90be62d8c80d80e5020618a46b58e611bf2117434e89e88c5304ac36a86dd0e5a1cf480386291be627d434ec6171fe918a61839019050635c46bc8491209914f620688b68a73076c12b80550416031c7b68c3d12c513c620083d30866279c0524465860e08e222cc46510f90ed65ed8a0b06c6322212bc1db00aa3c8c07e41b3805a076c03f81b304ae029c0ed805500de082c09881fb019a2d8c8464257836601fc01681db04ae30f41da8155051d0ed60d9807f04ae18640ed8abb187a00b40f6820100ee0a3c14e83b50b7a36a469d845908ba279222cc4590b36282222cc6110e050ed66d58dbd1a7a11744f2855913d10cce56588730e050a3e782908c84af06cc07e423980da10447ce41b383b6015403f82391a9a06cc0ed8c3d12c6185c4fa41b383b608e410580db01ae033455d8c3d073e153402a90f700de07ec2b6850103660a3c1449097031605a427086851406280450282218b0e40320b4c169098506ce03f823900aa076c0d981fb0ada13d455d8c3d06c20e7c2a68139005a0d9c0f6820100ee0ccc0ad829d044236841da8256844306b40e882210dee1c0438281831e1e1eac7be82d30e123cbc4ba43b58e621bd40e885bf035a3692199c23903b62aec1cf8d890b7e3632141c45d009a0cca12bcd351b3e367402683071f6906ce0ed8239157630f4621807f06c20e7c09c814f02aa365c6c2806d036636e46c88da1082202440d68f4e8367100c03681b3035a074437b86ef03061cfc1698091107e16846ca423980aa022a0c5c63f031507e63448f56831717fc22c818a836716fc6d2418b88ae00e207ec02d03b6029e02a81fb09d64232045c1db1e4501fe02a8f6d018e30d401681db00fe14b429b908c80ff022c1b0807e811701547b680c7186a076c7ba81fa80ff01547b680c7186a00b40ed8539211900b61ce802d00fe01547b680c700de076c409808b186a187c1c8818b014e170407e418b9eda031c2f9885f0a81029e02a8f6d018e30d430f881321ee076c037869d14c613ac0fd408b84da3eb203fc1db00de0e74016881300fe186456e8abb158e3b0c0728055187a082c06d8c43190a0a0c1c883670116136c2e080a682d3132c344867e814f3bf40538169061604bc0fc41698b7a3a02053c5bd1ced022e07984f080ff0e7401685c103b601bc1ce802d10260ed4761833d00fe2c6408a8283011609f40ad408b83b601bc1ce802d10260ed4761805506720cf403f8b19022a0a0c0d9808b030a2b741c8853103ea090407282090a121f1c28a813906ce136c7e286d50dba3da439e80a7215637d40c58d66814f377c72b81691c6501fe29e825700aa076c0378add073a00b4409807f072214c41da83391d862af40fa82090a120cf43e3853721ee09447d5879d01ca082428a881303b608e42e3827d15a60a9c71d8e411c8a029c6e9453d873a17040164257873a00b42e0806f00aa076c87b83b5073a0e4401688130a6214dc325879d05062b7430f83391d862b3c0ad827d09b6) (ReplayFast.packedGroup 6 0x1bc5c9856f0c3e165c40780d10186009c00d80b90496424c813413d901e0b1c3c6801b00522cbc7dd4107901e1a443c6807300de006c014813d041e0b1c08386610b2a09d2083cfe5001e129408387ca841f01cc037801b005207d455b413d80e601c42f485e1052d003e09e800f101e0a7412e8471041e1f643ed8abf0f9d083e007813d101e0a7412e84710036009c0c281191e3e03f400d880f053a009c0c281190f1a030c039806f077e0a8405c85971dca2b8c1078b548543203c013818501a201cc038806f096a05ec13482d716a60a8225ac80f01a600a48388cb0877f203c16381850186006c32d83be88e3006c0c2880f058e1e34061860b0b2a3b941dfc4a30172095212ec01b027a203c14e8027001e1e34068802903da2cbc0fd85951dca4384251907104ba0efc405846b100d0efe1df880508d61ff21dfc63b1d16163c414846b104d09763e887cf0faa1f4c31d858f07d504f6407807300e23f9412e81ed1f020a4416b813d0fb61f443ee856313b61f3a09ecfe5030a041e00d807100de009c08c813c801f01cc03788b3156e003c3fc87e7157e1fc2007c07300de22cc5c9854d001e061440786910c163c1c1df8f170ff2203c3f387f30fd20a7430882670f9a041c38a43bf80e601bc5c9854d004e006c24e84a302423c9c3f087e70ff224bc4918f0881fb01cc0378d5304263262007c0c30052006c0fa8185077e197405b880f0d220bfc238829d030a203c068807300de009c00d811905ae003c0bd8bbd1a2e083c07e4471830a041479387e0877f01cc037801b00522adc2828aac876b100c1a8436188f60f121a3c47b02d50cce0cf8ba303350a862b78b92851f0b2c05a828b8b2e0952144c2cb0b2a29ca142c1af039909ee40f8467105909d60fd8ab684bb01cc0378ab6847313942a784f8842301842c241e78bfe0ad40f341b398863c420b7c5d504ea175c2ee8b7e82d325c449f412f80a60212095c4ff11f503f65e88bcb031a061c68640a780fe3112045cd23031a37a203fc55f19b1012e1a483470b263f6a008c05503b6004404280c7019230d402583610e0e029a025c01100aa0214071804b018e30d429b852d03b6030487b806f03f6022c037805503b643dc008808501821e640638c350c3e012c29b80e30192274429680a700fe07ec28481f5018a3d1407e83170bfe2b3c5bb815b054211b41df84e081fb09ec134826d0df6056c51c89ab08d9022e30f818b04f61bec23684e11e7e309a03fc289031644f2025c1db00aa004404280c7186a187c28a87990272038c06480c501823d1487b806f0a62149c5f6804b01fa01fc04585bf1a1605bc6d5408b88060dc41b1802d06ae3e6c3a8812b086616fc045412ba1ee076c26681691a3605bc616407f8182187c28a8139019203140958d891bda34647008bd3060e0dac0468411005a08e47c88dfd066637140b4889d0cde01fc664412b8182187c28a8139019203140d9812f02d219bc75b807f042243cc36e873d025610447e98bc4825739a41b5812a842314546dc8d071b4e02341b58465035a06a46d082111b0104be270812f081e287441c836b178a369a0d9c4cd09a205a4097cdb51d0e34b4208808d178903f6037805503b643dc00880850182031c61a85310c3e149c07180c9018a04bc6fa80fd099a13447398169898613240c5846d04f6215a07ec05500220214071812f1cee37d463680c7186a1e64298804b1b5a149c30f8139019203140d98413081a39cc73680fd02d212447fa80eb1bb106ce02a8011010a031c61a85310096038c0978dad1bea06ac7a28d27011a01a43f5412f80223d1409785bf1a5504be02a8011010a031c61a8531009604bc2df8db0825f04bc2df8df8825f01540088f450f3202140638c350a622fb409c812f0b7e35ac0aa8e3e825f06ac04680e7166a2fd4203812e82df2cec12740fd83b601540088085018e30d430f879921ee0a2c13e828502de056a03fc0c9018a0304134818b08da13842ba82ed02d1012e02a8011010a031c61a852703b6187c07180c9018a030487b806f05160a240fd818b0ace05a4270846c805b06e48988edc802303f40ed805500223c8c621401181fa01540ed8f2300fe03f41b081b3005a06e41cf804b02aa04e41b381db00aa01bc1058abb019a0a3c1da8405002210140dc825d0b7e37721dac1391c9238ec20981b900210a3e1478195032607d40fd82178b2a0942008cd490022085a199c1ab036e37aa147c0f30f7a00e212ec08f1e8d05be04d85ff063e2b3a097ce6107ae34aa045cdf307ae347a016c0fd073e012c03f815503b60154097802d01162aec724402d825e03f41b0839f009601fc0aa81b3024a00b402a90f703b6022c621820b187a2aec06680d701b609740aa8139076a05bc14780f30666124470183631cf10cce43f82d3857e3c52147c12509b60a0c14784031c7d0a3e0348bf51f4203ac7c290f31b910a0e048808f1ba105be0aa81251e0a04e40378323096a2b3c01c861d01ca03cc26d847117ea13240b7412f81fa01540ed8f23025d05be048808f1b9904be02a81db0366049403f80fd187a012c0aa8f0506c2082c12e80db01ae03346218599073e04e401690f7025e18f430e8685159e05a4191847b092216fc09284db02de374a097c04b00fe05540d9812501fa)) (q (ReplayFast.packedGroup 6 0x2e142be4a0980fe0eda4fdc40f080a33720a0cdf119b605046d4451b942210bc516437586ea330a28cc1451b1d145e28b85190a3638fa28bce130a2e38721bace1306ea385a4ebc21314111c164fd8aae89730c7476b8ca485f71c1450d8f65145d05fe0bf82fa84eb106426e424b8c7e128467b410785ea187424e89d70972041c1258421078e09d401a817a93af0bb4529493997ae14f629e8512916b184430788b480fb167403e8bc2915722ac08689388ef7188c3d187a50ef6275a514c099012a094250ec5d908bd094e04c809504a528567a28cc280fb22742e1406580fa01924c3c97908ce261a504cccf19a615ec6664a059e8a095244cc899143d0f761d983dc940741fc1d14a018b0e1ce24f4c5870ee5279e2c98fd5215927967b58f03034913fe5da84ff0531079617581e48d3b1a2434e47ed81321fb22a9c5870aa515662c3855889b713b426d485f8d2233d211cc58d0471007e01a801e85eb1a2417a44ed89da217a242c63b0909277e31b8c5893af180c5db49d18b0e40e24e6c1b520d126162c5898491f318dc47c49c1835e30624d8c14b17e126ae0d78ae08fe31fc455549a588062ae24d1c1af21cd1b2e0a586ca932b433481b45598ab24032293c63b1d150aee15d852691b338e471e83691c8d222646c846311a121a64e0846b10d102ce01180b300c24172239c46708e622224c6ca2708ce29ba4bfc4e308b125c631b8ab092bf1f0c830493f894a3b4c079823688b7196c32385ff14c63a5a0fcc1f91d323cfc22d44bf846607aa172c69109c507f63488e0683f310e422082e503fa12fc0fc8314926b057c078815c9257118c535492594de118c54f492383b215ec3ba4919952e299a47dc45118f123a6831909d074d227e542846b113d22de31b89a308c62b0a45aca8508c62b023f4ca750fd118a6228862891670384835489d895229f244cc46714cd22461658cf690ff18444cc487d9d1a273c33e485f86762dd242ccc430499214e30e82931ec631ba426c2c705fd21262c78a409087016c02f81a4907f13ac7c78311216120e630e86750cfe097c14d482d894a1a4477b48298b2a3b92413c58712bd20962c3858f14ad207e07b8a78901f3f6c32d864f14f6138c26e838d184d036e06380db0891202e3108458900f3e0c181480582fe01e2401c46314891ff6409854d096a1424285413382660bac14847f9822a2be230bc61713d91fd6495846312510bd630e82f5097e1a023f9cff914cd1fc6534846b11211fae2c583b320e91fa644c846311011f9e24e86608f9718ec3e547e582b6057402990568fc7056c0ae8117010911368388bb3207a11323f0c4950cae17fa0a9c29302a60a6a3efc2e905d6037214bc293052e0ba40e147dd849a35f412847db930e11ac43147d98b8a1f62069c29d01a51f66344869d0fab0c5427147d385ae22d217bc49d09c6137425d831484db09b417b47d1853a00a22c2c689094a161434e83148f9f09a416290a905da16b674f829a8b5716b42d580dc8d070b8c34147cd8c6a3c6a3e5c63713991f1e07882968f3b0b8406e479981e6046a3c6c13b21851d6e228875b1d691de625184e28e0b286c2558a1c8e070b2c380c0b5094e068237bc69102691b6e34883028dab163480641e584d207140e081e505351a7625f84dc8d0b0b8c4b14683853a32b233ac66d0cfd19be3bc87710ce518a60b18e9a8c37186c29e85fe8bab3c5411b45c585e607e22dac1bf033d035606a861d20e231bc58284bf02f9035625c80d48b0b129413d400f801e3dc20c5c00f031515d60078de2840b003c102453d801e246229cc00f188114de0078be08a63003c8204527801e2652289c00f16e514260078b6285cb003c1724505801e2692280c00f13ad13fe007898c85b3003c16c4437801e10da27cc00f157910d6007843489cb003c86444db801e2dc225ac00f1d8511c60078c06877f003c56940dd801e037218ac00f1d2900e6007803885530b0c85442a18766325213dc68909c509d625c8e9d0cea126212ec55f11d1092e57e8498841f428477940c3893a030a0fec00f0c3632bc86c41f5858e0c0a0d1c6110ee503f623f8a1a81a318d45138637142a068c07e80d1104a12e480e8a2a834718dc4fd8a36827b285c49a8a30820f12e45ef40fd8c7218dc51440d185da034206ad0c10bde127434140d385c632d2068c63b1375030e25c8d8680eb08cc25380b500ea0c5418f8b1080eb003c16289a500720acc0d140738c723a8a038c61f055101be5a48136801f34cc007402b8bd20a6a014c69119f5003e00781fd001e09ea013c58b18f9006e1068af6801f1fd4407800f020e0a74038802b0f9a203c083800f053a01c4015802700e601bc014801b03ea05245c340278052006c0fa80270fbe047c3f3807300de203c5c382c90d22030c00d8ed301fa067c06880bb1f2e164c4264071894a1f2c3f2846b0fc500ae4078107053a1a443c6807500e601c4037813d00563b942f485e10bca182c7d3829b059a0b8c5c38b930ade03443ed8e930fb90346039807100de03445be821315cd03460a0813b15c500ae015859701aa0f1c2ca880f0d22041c09e82c7053a034c068807500e601bc0138b930a9a15bc30f820f026a0b3417182d70b6a152c2fc81e91e2a28fc254884307d22122107c59500e6) (ReplayFast.packedGroup 6 0x16442b042bf8c021dec2e685cb18cd0a4e31a86a084db3c242e585d70e29096e279892882533fc4094424b8c6e1faa0f3cbb903cd08be1718852826b18743e741038c7e1f8203ac09900e90356081868b05c6158c09a80d4843b0b1c5394207843a019206ac10301aa07ae171868b1099035606a88f7003e1e4c2b0412b89ce1ed206ac103003e035471081eb003e1e4c2cc860111fa081c2e589090e4a149c352812b164a24b2103c01f0f261f2c3b941eb85821a0c3f440d5803e040c47e8c6f020e12a406a88ff0f26180448481eb191503561718269089a03520f5c5270b9e2a3c24285b08207158c0818abf03d6007c55341eb803e183c31a8a350ee5040e081899e83470a743e94103803e18845d786d50ac6007c59189808177098417f401f803e02ec2ca8f0702050456165824a81a70b1481040bb8176040c0698617003e3c1c32d87ed0fb1034e4978563201a252200fc0bb0c2e034c2528103003e18f434488910ac6188442e80c3125e129417a86890406138c4e48429022a16647ac82f304b6161208ac60118d1040e05d8c9a80cb09a42d682b8803f02ec310893301a6068c1658595057e3134081806501a60afc0d183210596313408189d30ac60d0408a8509003e1fe41cd84e10952081a08ac0d303460b2c62682bf06720d0427c83210ac6040c4e98595022a09b425487f910b212d40f5822f040e12dc25d8f3901b9019642c8064822b129408a42078c0240343b985cf0c22296c5668a8e822b138426e839920dd019637384ef0bda17ec165859500ca1424098820680cb02bc08b806482070b142528103022a1b9c2848117052504562ca8269068212d42848859097d040e162826902e604540988e9902050afe2b1832114f90a4e1628a95034a05cc057850884eb09d4271425b8ee6184442042038c3a09a41768f59107219d4098825b057d06ce30e82c305da06cc81041f98c6a25c2069c56301a621240fc863714d5034e06982030ac60a4c30e82c305da408411182310cea1a242318a9b0aa62a62149c29303f218ec31b89c4852711cc149810707d21c4438d87670f56188c3088a8f1552236c3148a4887d30fa42c5897d1eaa233a1f4c99b1eaa2372069c8730ac6188c3d180d30643161c2c78a4a852726f42c589c4840f0a6c12c824c8407158c49781f90b96175c31b899b11561c520fcc7730c22266446d8a7b14d1068e2b1892f10e6188c3d180d38c021ce4806897081770c840d182c901a613ac53c8569126e3c1c30f8e090cb607e40ef80bb1e5224a41018097012a08da101c3390c1613e422d84b48177196c32786470672187c27582c90c1630bc756851309f2207c22d819f017612d452b8207053507e6783865b0c8e29e419c861f126e15a427582c90c163a4440781f90a25034e0d1820305260b8c16b82cd0b2a3b3406982c90ac6182c12683e9044629fc441866d0f5e2282101c29305c60b5c43982028527034c0d186f71015034e0d180d30fa2258c16b89d310e61432101c9d3125e322a0d1c1a3064211ac10182e309d615a47048563052511ae235820287d3165416383e90499080e0d183210c42080c22c8f07053a23ca101c1a30642188432e820308b119b61c385a10b36244a32ec1a3116a211c286c5630ee62124239c58f10050a4e49287f5201909b6288839d0a19080e710861d0d160a7433680cd04be23cc101829304da144413584b483470c840d182e308e6187c5444473834611ae16b82e3059a158c43989d30c461e847478773104a161c2c7901114bd068e0d183211e0e197434882fe834718844b181a31c4231bc08380d50b3212a4449888b0fe2213c43484e90f6a25640b188d083471a444268963125e158c23989d3125e158c23581a3113d11ce5d98223201a22821f4c6e709de0962190c32105c618844b184688643158c310832108da0b2437b8cf910f60b3425483e908e50c86310846d0c4228bc2348691053a21ec32e865f09c613743f28419162a04c453a83211afe3be456e815e945f0b04236887b08d126265318d7e925309ac67e49079a2201e22eac4a5127e175243dc29d0db5213e517887a88d73cbc80687a3125226244838f0f08d63d544274a9785c632b2544c569101d2a161a083390a0929fe2528691105a33e442f90950832111c1cc83b694fb40344c64a7b821a3c2253cc56914f529d634884dd1fba059a539c68b1ecd299e32f8254943309345c580c7047d2286450846b1431228644f85531141286644f85531511244e23588a090f3310c489447388e6286423588788fcf1a443f349078b1e241a52bc06f1d3e3fac06c83c70931295621b877891471c84128478791461e1a30dc63d0c3519be3378fe291af157c53f48d191ae2342529c4e902c6261246bc45111ad29162538f32948310dc76443fb8b0e2b22193cf5307f504f6193813c947f0ecc61d4a378c222a82501ca0307e502ee0d280bb018a3c521c3c3870b3a40b22dbc0c7019216da518c023006e026c0c58f9e870f4094544432b870e0cac73383711cbd0cae1be836b1ce90ca62ce8a8a864f0ca453f832706562952194c3290656290a28dce890a3522de2c7858d14a91f9e31f87e6908f18d445b483b9076211a517c46b147528b65658ee2945731845594a098ae628224ebc9d71d7d28460d481ab0902))) (q (q (ReplayFast.packedGroup 6 0x18fc324850707e63bc42f985eb0c7a16642a5812901de3d142b68e07070e2b2c23187ee81a33cb43618079216616a42cf8667164e06a436089110af610340ec85a6802f165432485071e5602ac7f88ba10c7e0f3c06b80c501b2069c00b8035197a3d040e381c307e61b0c59385e30b5215f435f86670d82032c0348ff70af1005e2ca86490a0e3cac0f885f31dea02ac325877501a205fc00b82e105fd05fe0d380d9018a035c2f985f51e5a1b0c19180790cce16a41a78ca9038e070c59385a31416089c49185a6802f141c18280d9018a035c3248f2b1fe219041f983190ef205fc00b81c3039242cc2d4847d0d7e1af44d9859e839303145cd8f6c802f3fc4283817f034e03142a6863f0c6618f41e784f50392005c7a28f6d00220d9c2b0903f1f1a0a0c771887313d204a200bcff11742005c85986bf0afa27ec59c417f8c7e18f426040d18c96085a055c60b059602d438080ab1a062f642a98c7701ae08fc76240ab9d8a02ac3228bb105961c040798097016a182c147877506760f0c5278f53056a41645fd40ab8c8a2ec4165870101e6025c30585ef0bda3bd405584db0dce189419e833b0a2615c2055cec517620b2c38080f3012e02d43ba833b0786293c05590591e2902ae5d882cb0e0203cc04b877509da189405a83c303e23b142f68ef50be217bc055860b046205c406880b10d26186c2b841238c3a17fa055c28f05962ec438080f311a60b2c05a84a70b2a02ac15181230d1e05fa055c0b5051e112c5d882cb0e0203cc3ba83c303e607c42d88507149e2ed420a860b0b2a0d6405582cb0e023b14102896286b3293c16587011bce2ec40798bb5082a15c476285cd06b211cc82245cd8c82416478c45b18b62112e04d80c1019e3a4422545b189da0b2c2d88bb101e61c02225c299149e0cf422542578766095a2e1c6070c861c6c5d8900f051d13fe32782cb1e7110d60f6824c82df18140b740b18b2e10d405884fe84ef09dc3c0871909fa1d6450e406585ae019222dc60b0a22191c2ff41e99c3e210c22d81e903f5116e22d81f684bf14b412f8c348ab3391c6128e4309e2348a053c573014d147e1b590190e761d1423b44bf892241b21a1c6f11ed203ac0b5830188f6130216dc1891a450b3e52c8fa514c108262868900831725740f7890083071a4422c41018592182c31e868b060103461188233150610dc27f40758c86422c3b9404b93b2012c14f829d0cf22892025c9d9009612fc4904065853a0b04032404b944e012c5128f0b13b1012e0258a210ab2288a032c26910f20192025c0d10096287c12e89788097012c2c38a2280971dec2cc804b0a9a159c512892100ea1e543cb87890f4a320479785cd144e288c2c08223020226ec1619020820301d43ca89790c0e315203ac77b0b32012c2a68567144a25e4490859502021974296861f09d61454410881d0b8627641638075144e3a4c16d81bb080a1b147d081831f360b3c1ab870903da28143c3407580ea2482080c71b0f563cbc513807583d62762025c97900962484511858709d61654704850b03da07cc3e38782809701d451185870c7a25e430f84eb0c16208c2768b750a3e0d0c858851300961c2c3d7810103da0aa43c1407592f2187c275860b0ef6208c51389210b2a382465f850b03da07cc192883f041200443e58a0f09da147c2d88a130316286c3ad89bb0c82144c53181011ef20af413e82eb1002090403a8a4111960bec2608d588eb71d6c082810d1762232a3e5c3cf0f96289456889d88f8f187c30586410f8d1f2e30f860b0ac6276c1db89bb0f8f09a457647af8c3e13ac2768b75068642c483b804a8f27158c80647838a4e26ea3bdca230ef627642c389790c0e208440e8e21144e16743c18a1f15a2289479787af05b61e8c3d481bb0d4a170c20286c503063154167478383de40c4337878304461c6c5d9870913751dee4ec854d0ac6289414f8ebc8eeb07cc0f880388e2b222446f46d586d21adc3978f9b060e093c198851519fd1a560d281a101e64202239c641178e11ca33ac1ed0a4d19b6314898f1865092602d8ba321be092426c465d8a5630a2314c40107a23122048c0910e7d103e7bb8735081e334462d43e3929607821f0c3e107c504fe6988629027e052465046299a62324c64b4119920a046427c87c68c2f384c2078e188b9f158c3d741d980d6076212dc23304b507660ec87748b97434c2774283898216bc5658a2b050639ac6bc8de11c6e389402680e900d6076434a45b1997e00e40f984da89df165427781f10a21148630985208b5b13a44ef45618ada18620f4cc7703d1154e25385931d410c0625383008a3f0cec1a184f88a1b24ec08688ac8a13264c28f89d089e707bc13744bf858e2a5a177c26905860bbc1768674896b29841968a8a890b200c51d447384d224e2017c233005d0cfe137899a8163129c058833e88d705cc776443d92562a6a055c43d01550b7634582dd1681117e2b08a8c806f00dc814445b848e32ca107c1c1041d0bd639488a6820f041c00f82f5148d041e00f82f51232158c2c7900d05ea007c3008aa7154618dc3d887730ee21734083444d943209521f4c32d08bd0bd617a897d0ac21624525434188ba09b217ac2f50b22158c06a82bf065a25b2083c5cf0c3a18043448107151e0ecc51e8ea485eb) (ReplayFast.packedGroup 6 0x330c06c80431f9d001e0008e110006379413585fb0be2028470b80c51802301406f8d2100920f5c48586b90dea073c0e58139085601bc0d387ba800303ec66180df1a42000c6f2826b0386028470b80c509aa048c0c2818901de372c70a8cc1080213c415382b50002001c3eb8e0c8247048c07d8cc301be34840018de504d6028470b88e70df21d5417c817906220c4c7098e1507a6269217cc0a11c2e048c6f2800304d6135407d8cc301be2c24690426b835a06ac70782871b1d05e606f8d21000617c42fe80c11802301402380451c0a355407a8ca68247379400185fb0be203146008c050272050c0378d8e81f737940508e17019201dc07d8d8f0f3e384c1888ee1071e2ab2077c18d01dd03ee03b800301f63fac0af800301f609ac1438e0f1bca028470b8f4d1c2a024c20080a101a2385a06bc47b18663852046c4d5029a21c418d40038142385c11380a11c2e035c7098403011a330c6f2812303860be418d800302f203460a68067035a44b406842f98142385c0468cc31bca053426a81230d5e1bd467784b31c1d035e06b8e110142385c064831105073b8410bc38f0391035e0468cc301ae34846f2814d0142385c26a812303860c9410b8b210d621d542df86291c3a385418c86cf139e14ac1d540d7811a330c06280d70506023466181c30f210bd62008e1481af04e428c814b01ad0a0e1e781230142385c1e98e1507ae41ec70840ef82a63552072ce1508f6100417a8c32811b028470b808d1c2616fc2e08e1d1c360e5c32e408d81be34840468de50246028470b82831c2203bc1e783d31c2a0c4c85f84bf08f6372c0c481a905f23aac0b58d5501ca03ac6c7814f1fd50be6201806d0dca4022077c0a11c2e100c6f28123038626943a8874f1f363e8c35a80ef00120d42077c0df1a4237944198d55018a028c0778185031211ec151cb951b950a0e6f280df1a42028470b83d7134a09663a88f9b202508fe6e590c51c2903be062883301463b1c077421781be330c0508e171c26100c06480c7165214542df85b31c39048e0508e171c32133c09141c98b82386a091ce190392384c0918d211bca023403680a11c2e10140e180c913561d3421983cf07a60f5c70a90bd1c21048e0e48e131c32048c10b42278b7e387210bce191c2a0c2c6f281af00da028470b84050386085c70686c72255085e06f80c7156e09045ab41238142385c20281c3042e1aa435887350eaa048c21985bf060a0f3c7b98e1c842f37940d7806d0142385c20281c30192300410b84330b8216fc1e78e1b1c3a08fc706912b044e3e6c091423f9e7a3dcc67385291461089e6f280df1986070c004831a8247070c0508e170b7e38742028433079e3cf46f281af01be330c0648c01180a1e6c28a8ce70b6e383433180330ec612c423d8cbb0245085e6f280df198601b410b41d98312372a0e4c0a11c2e38640e48d2101be330c11385bf0b82076470e8e1b1c2a0d7c3148e10844f330c0338de5042f028470b840503861d340f0885b027233c474f8dca83c3019c3a8874d0d5a26ac001807a83b3028470b85bf0b8238746188e1a8393379404680a11c2e386420281c3039226ac00081d909e238520ecc06719860284367907f072e138470d86fb0ac6212a0e4c1c30142385c354874d08660f5c1e98e111c2a1b3c1c88cc3007a0c6a0e1c0a11c2e03241b3837d06e238443838e12834f01a46c740ef9aaa054c70a40a1814238740718cc301de05fe1c1838b06f2384470d835f1c2505e66778e0e82a706140c48dcb01e6327a077c0e11a42038c66180a101de1e445ff8c03155a10a42a689ca81df038c06cccc31bca031409c8cf1028e035a050c0d91c22038c661806701c2348401e808d1bca0e0c18d86a90142386420981af0e7d028607180e11a42379406c8e11198600f41c1831b0d561ad40778dcb03120282077c6ab0d6a1aa406c8e1101c6330c03380e11a4200f40468de501de1cfc0d58d8f014a0f5470a8ffd030a4352077c0c5018e0304208840d1c2638547a48491086e3baa06cc0e31986019c0708d21007a02346f28c01180a42bc709841106f20c6c354912d0e7e383c0d781a9035638646e58d8f156e03e40608287051a14dc0f0848f1295035e3e08d5481a31bbc26a81d0815b2db45b586608133139c05a8b2d0852142203cc62704e5005e2f98ef50b2a005c276850b067a01e41f68f450d7a17041db40798c9601e404280c70bbe094203cc63f0be617ac31e83b7100a0eb477883df1e821b4c35e842106e6150451986c0802f192431f864101560f3c2ca80171ffe01e40f88507048209642e38b1107fa0eb477886c30da63e642f190b30aee1b042088049174a1eea03cc01701563fc45d0864b0bee17cc2f585f50b2a116c19e833b140a42cc12a86411ffe169c03580990c7e0f3c0bc80ad07da01e433386bd080216fc36088a9077e199435f830b179206d42bc40178c960be4325859504a202b405580170be63bd42fb85eb0b2a034406c80d702523db4008815281af02ac2ca85f31dea005c05680d101b218fc324850707e63bc41d680d701de3e640bf85f70bd6054c7b6417fa16616a423e86bd0da6169c1568403128103be1e480110d81035e06b801101dd0366324850707e6036448880d71e2504a6508859e81b318fc13087fa81af)) (q (ReplayFast.packedGroup 6 0x3482072c12300060e646f280f100c2372c0728e5d023634840c486190e290396000812300060e6470d88131bca0e347098e150736330c1b3818501b2386420c81c501ba130c26482f309422a0424d40d9834e0672001ce1702ce000a068c3d31a41000e06c8e111c2e048c001808d873a0722002c7351eee0d4400a8fc48007385c6f2808d1c320364708806102460d9c0038cc3000a034469080e5214e00f40ae86b1038a1d540a98e150802000a068c007000202548528b8b079e0f9c70a8093080210cc3a8874f0d5a3e8c18d90d7001238141dd82411d7e0efc0688e0e800b330c70b8de5011a386406c8e1102460d9c0038185007a34840c98dcb0352239c37a86af21ae38140028d8f02ba1e7c1a18e130c560c444e7403d800e00f485386ab0d5e1ad437a80a3182e1edc1e7823e800b0614661808d1c3203647088e1702460d9c0038001180230140c9819907e2372c0d488e70de61bc43568f69063600140b5847b1db23ba41d485071d7607dc1f187dc811b03647088e17024600040468185025a363c05f8cc31bca133c1b38007033a1bcc37a87611efe11dc709856303b104b604681851c2e0364708812306ce001c0dc817b198604b47bb8fc51bca0014607417b811a061470b80d91c22048c1b380070722384c0bd8de4811b02346f2412d86ce001c0be812d1c2607661c78e1a825b133c096417d83723b7c2078d60811b385c26780d91c22048c003808d111a363c2678367000e05741c8839d1c26386c207812d8eba158c23b40e5800e1e640ec8854811b06bc70b8405099e0364708812306ce000405f8cc301ca10cc1e78b451a4200f404640e5800e078206cce1702460d9c003800101ca386426784051bca03646c780bf19863ec460986b1030a1d540978c4881b306bc20284cf000e03646e580eb0e4621ac36e81850eaa04bc21940d9800e036409784330ea23e1409640d9830a064c06c8d2081cb37941928e170246001c0008c01180a13540728d8f038a02fc66183a307563ec477484230d521abc23d84c90e521bd4336885703c6385441d8dcb063241fc24687b70a4a348402c84f881cb385c26a812306ce0ad4097826b1b9603cc0e08c2301ca05f2135c00705a2385c26a87b71a420ad4097812304d6330c092836705f21d4421984071c3a26e414842f9800e231a168ce17024609ac66186f31f36404c709839703910ad60d58e17000e061447386f30de23e1435a890b1a420a8e0c980ee84d706ac70b812306ce010c04641e3884621840e0911b1c2905ee269840f0dde33b2097c001079e0f5c5c58d20824711b40918e110002215c0bd846f03c6385c09784c108f6001c6618fb10d521ca46198e15083e2cfc264417b82f638620f3c12f198505ee42b86211bca048c70880070002134428f8e130d9e3854184840b02f6330c021838300f60bec354847b0e5237041dc8e17079e23820bdc1231c221b6470b837d0095048e000806102f6048c70941e390ae2bc40e287e48387001c1f683df1a4203fc70a41a792c2401a091c04b06f2048a0bdc0610002021455b800110ce34fc556411f80c203cc0bd87e3023d05ee030811b1a7e05720bcc3f505a2240a0b3c4d51bc9051e1ca8cc28287000409dc4150891048e0428cc28233053c11e40ff86f2035a077c7231b95035e26290a6800f001c6f240c7a15e384a060c5bb1c39001e09c8001029a330c0038d8f0276205c6aa40a187ae13ea003c00702923552003c14d1986000405f400387a610ca000c0c1000617c46f280d71a42037c6618007030a000409c81471aaa016408c400181ae348406f8cc3000238646f280a11c2e03bc70680c704822ada077c1af09a6101401986f503a1031e06b8d2101be330c03380011c3237940d780a11c2e134c20280030bf617c42fe80c71802079c6e5808f1e9d001e06b80071a41035e0008e191bca028470b84d3080a070c07784330ea61bd44d180ff1aaa379406b80c5030a062415140ef8142385c1eb80ef1c2103fe0508e17000238646f284d3080a070c022818d01b23844077895b014503be06b80a11c2e03241e783d31eb6385206bc47b01ae03bc6e580ff1a4206246f240ff800611ec0778dcb01ae06146f281871aaa03d47c640ef81ae061400180c501fe09a40bd40d79bca028470b80011c32101400184d3035e035c70782871b1e12bc39386f90286073206cc3d712b6242a06bc0011c32028470b89a3000238640d780a11c2e134c20286ef0eda12c43318669161a3872037c06d1c25001e0508e170002386400180df1986379403384d3000e0a1c707816713461bbc0f184e11029001e0508e17000238646f284d301be330c0e180c91b1e33c467686f30dde1ab42078b21155a384c2df8e1115ca14ac70e40018006070c6f2826b000238440038cc301b2010c7e780ef1a42379406b8dcb030e355400180f500de3e3206bc0011c22070c050800701b2330c59086a90e5201bc0018e17018a03fc0be8c2301ad03be0008e110386028400380d919862c84354872900de37940018e17018a06240778dcb1c2a03fc0be847b1865001e0378de50006037c6908007031206346e58d5501fe03ee029812080df000470880031bca09ac0508e17030a01bc06f8d2112161ae437a84d5039d01be0c280011c22000c6f2826b0386) (ReplayFast.packedGroup 6 0x372a05fc8190f6d023e0028e1106d600cc0038cc51986429c3548735203238647fe8116810700cc0028e1106d6000c266800713fa1cec76d87450e4611dc6e5810701e628e2030c0051c220dac0198003099a100c0978259086500160028e17011e384c56e8cc306f2001470b8add198600cc72e8d2100c2001c85386a91eee048407880f301de363a002c08f1c2600cc003800108060dc404187510e9a1ab40758e1501a234848538cc3017e363c6f281ab000903461f38b8a8107023c70980d106e2100c21480610066000c26680070232330c04184331a420f3c8538f4306961abc1d487450a0e041c23b4119811e384c00080bf1b1e0d8c6f240d186e2100c01980010626385407587510232330c69f83371bca2d1406889a48233000c266808301a210ca075c3711f36401a047c0eb011e330a075c0eb215e385a075c0eb1a420c4407e83d31c2a107414140fd800e0e243c840eb8066001c00090a5171639741f383cf1c2e3854200808f19860e2404187510e9e1ab47d190d700f63814004824107762ab41af89d6811f018400083910109020e0198e5d1c2e00045c58003099a0e2406c405987220e3c4a28e1a807b00cc00184cd000e04bc7d88951189100ce001803d1a42020c00380331c22016470b8de50326372c0d484cd030a073437986f90eaa3e6c1be80eb011e404c709408f811e3ae421983d11c2903ae00380331c22016470b803d1a4237940c98dcb0352000c2668185039a1bcc3568fb119861bc47b4800108f6432c08d408f8802418c70a4083800e00cc70880591c2e00f46908de50326372c0d48003099a06140e686f30d5a3ec466186f90eaa1bc47b484a5079e138c2708d4b06fa269434484331c26101c70e89b91d62383c70682ad02da11ec77840598066384401e8d211bca064c6e581a900060614266800700b2330c02181cd0de61ab41c1807a80b300f469081931b96066402c8185000600040478417072a020c0a78d8f088e03ac2668c01180a0f941f78e1509b2386423f840b1399023e0198e11007a34840c98dcb0332000c2528c01180a384c1b5808f07ca10ec1f78e1509b2386424c80fc811f00cc708803d1a4237940c98dcb0352061400184cd000e00046008c05039a1bcc7cd90191c32092420c8447073e4372019c03d1a4237940c98dcb03520614001808f215e00cc051cadd198500ce70984cd000e073437986f50d5a00cc702837921ad00ce45283ed1802301412082491c1a185c019408f807a34846f281931b9606a40478185000613340038e170146384c03684031185028e00080a3221e330a051c03d1a4237940c98dcb0352000c2668007030a073437986ad033212940008c0500ee028c86b8e0507e24144556838f15b503661e783e705ea10ca051c3891c2d00f600184a5030a133404e80a31c2203646618de50232385c01e836719ea0dd4327831106ba3d0a01ec007214e00f43578e190dea0a1208cc0d91986028c7088185000e42bc70983790f6503666f280d91c2e000c0518e1100020614266800709c2039470983710806046408dc0bf1b1d04660d58ced000a1bba072c391129d036600180a31c2200040c284cd000e0e6c08c8d8f1bca33b43798f85023e03ba051c00101b2363c05180e5022f372c00184cd000e0e0c85386af0dea1edc6f240a381b2363c0c280011bca028c709836b022e0f3c1eb83d51c2e385405f8cc31826386424888b8822f0124003800115b2039605f8cc28147379404b80d91b1e03c402481850006133400380011802301407283cf01461ae437a81cd035e06b470c8e0f084625cc143828d0fbe045c335831d199214f2072cde5012e01240c28003099a001c00080e501461acc35c87290dea073405e81af035a386470784231e9208141df8e151d7e44ea072c3d707aa385c08d8e1481b3000c0248185000e039439d86b901b2242c0518e131c2e0f3c1ea8e151d7211ec08d8dcb0362148a08dc417030a00047a48e191bca304c0a3844681cb061400184cd000e1bd46768de481b30c1c1b58049099a001c1a880bd16123792001c00700023004602812306ce000c06c8e1101ca046c0c2813b079e0f94690804915b2330c1cf8395017e386c7098d8f060e028c35b86b31f363e142078bcd0e46386470e8dcb032a131c33b83e08277000c0a180e4825b2a344d0411b81ca000c000811b07ca2e2a08dc11b198600040918003073e386c072841501b211242b1812d0abe155c552903f155504b62b586e10c5e17b45ba89f10aa227ba08dcd2102460d9c003800301ca10540008449079e1e42072c00101ca02fc556800101ca02fc6618e150006048c1b380070726384c08d8e150246000c1c98e1308120364708800101ca02fc661804300ce024c1b3812d032637946e5831b03523dea096c05917ce039670a80d91c22000c091836701ca0e4c1cf8e131986010c803873d0d620c6c6f240e59b1e3854556812306ce000c1ca8e13200e1cec76d90f31bc90366001812306ce001c1cd838d1986384c06c8d8f01ca385406b90071a421cec72e8edb054503966618e130386050a06cc003000203641ef813a81b3000409180031bca0e34709839b19860d9c0038e1501ca06f40968185032603646908e19214e106435484c30e5211ec7f08ec6825b001c72e811b81ae)))) (q (q (q (ReplayFast.packedGroup 6 0x346e580e9079e0f9470b805b008a02da02dc0031aaa1174026837d000e014402d8cc31c0a3ec4355872d1e620cd40f7811280c30184011902280c341ec708803d1a42000405c8045830a37940018d55001a372c0748007117a1b340d48bfd1c2e02840e28060801b00f4690800d1c323794248841f1eba38440228e1700de0f3c6a0837d0006355422e804d060a0c641978e130e5e1d444d2406f801a386424888f0801b011470b803d1a420eb400384cf00e237940d78077039a1bcc3778761001a38441f380d7078e107403780ea801b133c00381af039a1bcc36686ef00063554674800b001a26aa038c03d1a420eb40228e17011a014426784050136000c6aa8001030a2c641e783e71c22013422e837d08661d447cd8f850e5e406466f832f1c26363c182841d162a01c427c8296808b00f46908001082a0f9402281850172008c1e34045807a34840228e1907ca10546f283c700ef13440018d55000e0c1418983191c22384c22e836b18390116248889a807b000c6aa8001013a01146f2818d007a005470c80771b9612440e08eaf0a72384422e80c11b1e1e342668860818312447fe80d11d4e0b1459580da80ef379401e8e19000635540c6801501d206a403081c501421b3467480771c221bc47578f69068d028637980c0807b0eb404680031aaa001c0d7818d09a200540e6808f0de638447cd90190079023670a80031aaa330c01f8067000e023470b8389099e101403d86a90d5e1ac439a87450eaa10cc1e780eb0142384480c90631c2503ae3b68735080a133c70a8007083a10847098e1d0b76080428e85a1076a11dc31184ad061a216c77f40a1811a385c2678cc30712101400380031aaa00fc03d86b10eaa10cc1e786a91eee337c6c786af0e8a019c7ad847b10b6372c07c80a1068a434c298801f08ed02866618e170712000c6aa8007007e01ec354876d0e6a133c20282171c260ea42a683b506ae12bc256830f03761482046ccc30002105404684490006355401f8007079e0f941ef8d211c220e0c56c818d1bc902366618001011a0f34556408d899a000c6aa803f000e38441c1845d00f61aa435787350e8a406423c8e13063223b42b18e1a802b385c00380a101ae00543d98cc2802b385c00a80a101ae023402540d786e214d470940a1802a385c0018d55008a001c0008e1507a6028466180d706ce34fa06bc015000e000c6aa80451c2e38541e980a11986000453b910f1c2502861c48ad8802b385c708837d1c2e384400380031aaa242c35b86cd08ba22f400a80a081a340f46558ea680ef000c6aa818701d2001c03b88bd1986023c70840c18006355407481a90dc605ac23d8007039a133420a84d10986386205fc0070395023e1898057073620d203bc0031aaa06a46758e17033a26c470c8e11200a3abc709847b06f221da030c1a9000635540748d8f00c2330c48789b10dc638440b5847b1d5d0186001815b1b1e35540748007047a384445e86c91eee049a01ed1251c2500d680c8875117900160028311006a3b8421184e0806b085c70b40339f622544314400580063554708804d1c2e000422e837d000a363c0738de509c206ac2118bfd031a061c6908dcb03822c742718689006500167088e1706fa000c6aa845d009a138421181c5000a129427186530d12067c019c4cb08f612443a18e14800b13846f28e111c2e0df40018d5508ba00140af803311920e5c70d86310ac62352019c1c500063554000818d030e34846e5805101722c747fe8178800b000c6aa80071d3e21440c38dca800700cc0028e11006a363c07880031c2e04bc6628cc301fa02fa001c003006a363c07880051c2200cc6628cc307060342001c0611c26105c0018ee100661ef2001c6ab0e5a018470980051c2200cc001800106ce0e5421d839319862e2c70d86310086348401e830506320d6c70a83d51dde0cc201ec0611c260e4c70d8813072a00d46c780f11802301401e85fd0be215d465c403d80c2384c1ca8cc3000200cc001843b171634841c98e1b1026019c35786f50d52105c01a8d8f099a001c6f287b71b9640f458a80771c3200f413184931c2901de4e7861f052d00f601a8d8f000603c40de90e1006640f40308e1307260e5421d88e9092900d60308e131802301403b803501ea03dc047803d1c2e2ab420b83930a5d00f60478cc300ee018470980051c223004602803d080e14ec70e408f80ee01847098c01180a023c70b80d7072e386c29d80c081af0184709800309c2108c4fc408f80ee00d403086df1c2501de0028e11000201dc1b3838303cd01de0928033011e372c03b80fb198501de6f280051c2200cc00184cd000e01dc041815d0d5e1bd43db82ab1a4103460198007214e02fe7c68d20811f023c09280611c2600cc001800109c202fc0ae811c817f014c83e408f824a01a40308e13000a384401980010382308c5ca8e1508f6024c08e8de502ba06ac0298085072a385c20087a68107010c18d406181060014708836b0006018470b843b0095020e019800700022e2c69080831c2a023c6c78cc501fe330a047c0831c2a10240008033171634840028e1107aa0dac00389fd01ae3cd439d8cc308f63b6c40b87231b9603cc5ca81330301020e0008033171634841a78003099a001c0478d8f0106185c6f280bf21e2) (ReplayFast.packedGroup 6 0x363a000c001001e003469080151c22017405b809501f240f458a803905760a9c15981d50e263832019c00f1c2e384c1b880051c2a0c2c7cd800f076a385a00ac013001e0034690800b1c2e134c0028e15000e00cc50a40138016003c70b84d3000a385420580031aaa0d9c0098e11009a0c241e884330ea21cbc7f4401380260164709401386ce003c0068d210016385c26981af000a385400380010616004c70883b50e763e6c37a8751008a239a009c0051c2a0c2c005800f1c2e134c20583d108661d447cd83b4801f001470a800f1c22002c20581af012600d4661803f00960dac70986d9001e38440028e150006355400580131b9600fc049840b035e00d46618015007a11ec81e8ea700960e0470d82c5198e2caa01fc0051c2a024c0078e110016102c0d780351986000c6aa845d0612001c1b383951056384a01ec00f1c22002c0018d5508ba1344003803d0eba00fc1b38474807f00f43ae80031aaa001470a800b001e3844205845d09a20c240038001138211d43b7836b1f46384c1dc8417119900f60028e1500161db44e0401381d2061c23f8ce90f7e3aaa007c00f15ba330c03380051c2a002c20581af0126001c26888c2801f000c6aa8185031a3974690400b800a385470c800b081210047098e17001e4014708400f9c32001470a800b0812384c2068e1d0026000c6aa803d198600fc18d86af0dea1aac39686a90d3602f4000845d06120cbc1e783d507620ebc69088771b9607040078e0d017e06140eb906b1c0900f670c80051c2a002c2048e130802385c2068e1d0026000c6aa8395129e384422e89b50cba1bec70d8563142d00560018d5508ba001470a80071b1e056c0738f6b00b63482009c367129e38441c0801280173864005803d002a385a01ec03d1c3a002c0bf8cc300a22b747084051807a3874005836706d60e0470980138cba386a005c0131c1e06b40028e150126000c6aa807700a238640028e1500063554034800b00da363c709806f1c2e0394708845d07a20182037c06d1c26000c6aa9005072a384422e881a80a3004c70781ad000a385404980031aaa001c0008fa10e7e1cbc377806f1a420144038818501720f3c0e884cd09aa021470b86d90736384c87a8e1080e306b40028e1501261cfc37780be80df06b40018d55000e06340e5403d80de348400680031aaa00f470880131c1e06b470c80051c2a024c8028e1300da3dbc35a8b3280df00f47088e1900023004602806f06ce005470b8419114a39741f6807080df004c70781ad000a385404980031aaa01bc03bccc300ce00fc7bd831a80df00f470880131c1e38640008c01180a0394709806d00de385c20c88a51cba0fb41cd807185961ee426c844480df06b40028e150126001c00084d50d4e230c3aa8045830a03645a2403d8026383c0d680051c2a024c0018d55000e117401a8cc3007a01a4005806d1b1e384c02d8d21008a01841e88e17072a206a030c0051c2a0c240018d55009a001c197872b0e621ca40ab83b9022211ec0c28187207a372a02dc3d50f5900f60028e150126004c70781ad006a330c0018d55007a011469083d518fe3dba022c3671e8900f60098e0f000a385404981ad006a330c18480031aaa117402680071f422d2c39786ef065e0f3c1ea8d21163206140e5403580ce0e0c7bd8082802738640028e150006355400081c7006a10642388e0d00263844026845d061200f466180670706020c35486ab0d5a1ca4396832f07aa348404a83bf1c3a44ac1de81a9035611ec6e58d8f0fbe3a9a01ec0031aaa004c708845d1c32001470a8007000200f470e89b9077e348404b83d50f5a03a46e5403d802638640e38001006a106423880051c2a38342bd8e11000200f41cf86c31c0a075c38780ed119a032a01ec5bd1c35004e01a80a3006a004c1bc80c68027000c6aa803f1c3200d418d86ab0d6a004c690818d21a9004e3558f310d521a6c35680031aaa00fc03381c7000210642388e0d059a001470a8007012a39741df81851c3a3afc114912b0456075c00981a9021d00d60068d211c2e38640008095077e089a00ac36706fa0dc4708894f1c2500360018d55031a0052002c03d1a42016c0288035000a38441f38391170100160028185006a0c6420e800d1b96011470c81b500063554074803d1a42001c45e86c9010205ac23d83c507ca385c5fe8de4800b00d401e8d2100b601440228e19001a372c0018d55000e000405c83e507ce385c708837d099e117403084790c420014037871480c3000c6aa80e9000e1d7c798806f117900d601e8d2100b601440018d550002384c01a80b9079e0f941f38e171c22404c87f90f4806b011470c8e130c2e016c0018d55001a372c074803d1a42001c0c280351c220f9c0478e1701ae133c02589cd073a11ec70d8f250a2e15142708a9880b7011470c83ad011901160018d55001a372c074803d1a4201841f38e11008a330c03786ca808b018401e8d2107ce38441f28e17079e000c6aa80451c2643d43978751134a3792022c061007a348402280b5000635541f38e1108ba01341f28e1706fa0f3c0068dcb01d2001c02d8e0500e222f446486d1072e1ccc70d84f7066901c60018d5500df061c6f2405b80c200f469083e51c2e000440481c8808b000c01e8d2100c20f9c70880011aaa)) (q (ReplayFast.packedGroup 6 0x2d8400c80cf005a2da2089c12502b2182c70f81f718ba195c2f285e10bd21964326865521c62cf451c854b016e0774762841b01c2112426e810f877e0a6a07fc60b0002043c87180ff04262df2087c001021e2d1c140811184262d52087c60900021964326810f054a3b543048b8908ba052c0058886821f00040ac81098502041c1098c08820f117408340fd809a0d9c000860b0c122c2c5838b1b060e15bc28a80fd15ce03fc00c8ae2820f0a744f140ff8c16054401f40fd8c16387c0fb86590caa00641aa8ae30e7600fc59e8a391db604e405b872303262baa026c04b0d3e01343058417006e3b82000c001186e010e031860b0cb219540fb8037165e0d2c1f680b68003182c3048aff043e31142b9856f0726145461c804304260002021c6570cb2193432a825f01fa311c050841102962ca2020c04300822f92026c04d01fe0e1458540ff86da0dec58340fd80be43da07dc60b0c1204b40f780f992322a9207bc00b021103d62b1889481e7151c56340078c16182400340f180162252077c18b16a103b606d8a4481d7157c48b40e98b3a1e2c3e290791921039e2428a4c81cb09a4103405da11e017206dc317064d03664f88f0b01af002c55540d189d22612062c1f104b502fe838869112a5005e251801700190296305898880b702fc02d408b817e1192044c0bf1109021605f8fa080f3109c33d850e80eb0cb40f7859100ea176c2ee84fd20920fa2034c25d03de4342029c595002e241a024c0e315ba111c34b89e6806b05440d240238ba6175c0f7807880133d1401180c50192038c7238053010a04e4044814f017e37a46cd81ab00d213546918049030a00d45ca86cf08f6390c20083d31ede3e8c35a83b900120292024c1ab161201243838e388113008c0298de901c63d146ad808b1a46356c59986b90dea391c26a8ceb035e392c4a786cf1c720df42ac40859946014e01180e31c7a014c79b88d90095014e01180e31c8e37a47a2813900a6053c1b18d9a80a737a426a8d231ab6022c59986b90dea074a011c0231c960214029803b01123d1409c8d5b1a4637a404581af09a22c22011c085004603444a18e3c81a31a5c69f808500a6356c71c8e0b08ba0dac4bb81ef123e3e4c50f40cf95c605145a340cd91d6167447740cb894a1a4411b820f0ba9031e05a8ed2817f002c05f8810818303741189098817f3c2c42240bd85be1e7205cc011000100762d0801c816f3f9c12a403980721394875402f805e077a051c3fb14ba02ac4b240a196b62d74330409f83b635f2049c2d90571024608e87210d2901761a2834900ba0a2a03ec1ef0aa22ea203ac1ef0b220cb413b403f9c3e234a00ed0550f99002e04f801d0122158c01f807d0b0e024c44c883d132e1dcc03a800b146d024e27987ff130e1dcc137887f001707b400587d880fb00742b18aa314d6266c2c68341057d00fe00e8563007e2a8c2c680b6807f08844cf8aa714de16241a0893c803b027c00e807d020e07b4190803f0ac6024c80680750d0a267a04fc0910c7218dc0fc80c31521024e08381ed00ea25ba03ec0910946158c300807d106229ac31b8587012629bc344869d0e721e8c311861114d2171452a409380fa024c535407d8122158c233804b03fa40fc050887303f227a44f9401d813e007404885630146266c03e899e813f027c00e8091064210ec055903f09c2209c25490432171028e04f801d0122158c05180b78ac6403455840a38c6e1dcc03a860d10e607b4544409f803a18840518704803b0244252863d0d1222444ff8091094a1a24271863d1122158c703892f016e025c00e87ff013e0cca05bc0910d1200fc703863d094a224449784e308521a7406185630c02161430e87d905e619fc1018599139231a2048c43d016e24642c38621025a18dc2368563012201d444481ed003e0a3c0b440918ac61dcc03a826d0c2207b4086809114d102de21e858908bd00fe01f85631116224c31c80b70fe6162435d87da816f224c3108587007e222c31c84690ac61f6c3b980750c2207b43f88091a07e007a01fc62108b2030c44b8893007e213c2c58792807f224c24f862108b211a4061843b112e02443f98593067a40fc01f40918c6e024203ecf2f0f521e843528e8f00f9028e4c6859d0c4211a42e782cd12c6326a050c4a3087609ea04fc10504d9024e0498601013318dc50040938c1e158c81d40918b12402a047c4a5112101ae0358090811b1a44426408381ea28e2019c611006502062c583d880ef04342288163115e29c415740758c0201d200bc645002d01c630386a102de3bec1928ab504f1009e274802680df162c63940678d0e1854177406186723aca02dc3b30b16058c0c782af1d6a06b438b87110e321dfc3b3871d0dd63a6c24382b1032217642298455044a027c2bf84130d3101663058ee680a333cc2e9825c809b2c6c638836f18c501163458f20807f3b043908a02807b04340b740359baa0b6c6f440338c262aca00ac0cd019e16e2009c2310161003e2ce84a70b2e0262006c60b1051002e25184a5020d001e2af88e4800b08ec19f40038d16388a000cde5001e003469080130002019c50a40018016003c70b84d3000a385420581af0126000c6aa80071f423dbc4618f851f6e06140c38dcb00660054708800b00063554188800119be) (ReplayFast.packedGroup 6 0x62010c007009d006e5638c44800f00040208037000e0e7c326865709ba002c3048bd51539001e00380010042195432c801b0c1607dc02a8b2f03ba228c0aa86570c9a006600c80ac800f000400d860b006e1784020864d0cae1374008800b0bca18242a68007072a151c0158aaa800f153400080210caa196400d860b03ee015459781dd114605540088037001617942f08609158e235c5d78547084a0e4401f803b1762001c086821516a900fe02086550c16006c00081f70cb2015459780b70cae0fcc01f8b188083000401086550cb2006c30581f700aa2cbc05b82d501be317400885e10bd2043a01fc01b000201540108b2f03ba195432c860b03ee228c0aa8657033e02dc06f8e1f18ba17a42f38495007e037413082d2807f000401086550cb2006c30581f700aa2cbc0ee88a302aa195c2f0864d0b6a1a044b4403b8002006c00885e10bca418c2a3401b803200dc0058021000200ec1cf803f02aa006c07d8b50807f000432b860b0cb2182432a872101220954077403b8002195c32c803b0122195432c803f04aa002c305860901dd00fe01d8721000100ee01080010cae1964326865502aa2d4410d80ac806f000432c86550076281401b403b905e000201bc00b0c12251a010c021006e00ec622800101f6085405c8be28077182422c8001073a30dc1cb8c39073e30fc32b86590c9a19545e084d514ca1174050814f06c62e0a01bc021000200dc622803b007e197461c403f987e012c01f8369186d00fe00086570c16195402b834506920c4c7a283f88077038c5034037809600dc1bb8c38806f012c01b8381186d00de000860b10c9008600d80010c1617942f0860900420e7c1ca8c4501e60004010839f188a004410d8be28043182c30480a68037195c32684e2800300ec02180410002182c32c86090caa006c0fb825100422c4c57b8afb042a2c6c2b983670a2a339437f873d0b7e2c7c29580468043195432c860b03ee1f740108251006e387c304821f0426305460d857300be04e401f814b16a9017e1b38c1b0a2a017c6048fb10d521cd41278c0d0a5616fc60f405f8c16219c7548f95181a304405a8faf02421cf45aa86b1169d00ee03681dd165e017c0318fdf0082000401d8213182a2cc46048b5507ae0dfc0a58790807700040368fdf03ba2cbc031803b008601043048b1315ee2b7c58382150b7e2c041eb8b1b163e1b542958b0a80db010400d4047961642ac12790fc8037006c0428af28037086400d40438082182c304856f158e03fc58d40418c161824020856f158e310c58d80430c16196432a81db019d01060238041000214cc29f804f990616fc6464047808200040238b1b162614b42df8b1e808f0104000804718d631c429685bf18e9011e0208001009e14b4447804b074a011c021404f8a2a000430585e50bc218242a0857306ce013c03685bf18ca093c39b86b5160208645a1809f17f101b66438c5f011630fc13e828118a206dc5c8404f808e013c10c8bee809f16fc10c8bf8809b002c0c54041843e0102023c06321ed010600085c1162500ae2a780f88003000410f802a800300ac000821b15e500ae02680010bca17842f4864d0c12179c01584150836106421c81030cfa002c51580fb17e500b60058956805700040268047009e00ac07e8043073200b41b380410d52086403d404187321cd410c836717d22f9418390ab20320d4c5f58bf30822026c03c8bf88057013c026800100560e4c021402b809a01041d3800117ee1454023865701f610ec1168c3d0056230448e8d8680831454020404f80022bcc00d804704fa2bfa026c0010c1618242b9804e808f013428a800101fa011c1b3806d15e62fdc5f48399005a2f94183807b0d521cd41a9841117f214b4042c21317b901ee109807b17ba05145f1828116f101b6023836701fa013428a821916362c0c585839900da2c1c183820d15ee14b458f841106a63e6c0848084808f03f4000804b020e012c305821916062c2c036836b160e0d141ef83ed079e2c3c56f8409008e1eec084c1ad15dd041e579837917d103f6000804f0c1618241c9857281eb0ca4543404f80862c6a026c04116360004021c21917ed010630586090add00b60208b07009e2bca000c043000100ae6df90ce800303f402682cd005603d401680010c12182c2f085e90ac60a6c46b810908ba2c1a07ec02b020a00b432b860b0cb2182404f8baf0ac6235c08681a5000d013601580f500020134084827f16050136015810502b203d2015c02d0c16182456380f50002013401680fd020e04440a885e50bc215342a188130cae182c326860902262bbc015807909ba2c5c07c84d10ab62a72015c5e1005501e632b864d04c2071c3ea80788227087c016411182222b8a083c60b0a7e438c2de8b6e81fb15341d340f5805a03d407e810715c6052457741078c1600fa07ec60b007e03d40a6814b169903d630480f4805b013432b860b0cb2193432a802d07262c6c07e80ad21c603fe1098c1a81fb03f4026802d0002041c7de40fd809a00b41c98b1b02963ef422e81ed0c1618244408895124e218a016c04d01fa00b41d340cf8fba07da016c04d06ce000430585e50bc217a432c864d0c12317470f856f0a2a03fc08982a511a600b440382ff0a9608bc16f82e100f20bdc0b2402d824a))) (q (q (ReplayFast.packedGroup 6 0x65c43e80d50f0a140c22640339ade35dc23f8d44803b002c00b8595058e007c06b80090d22029c09385af191e011c0a38d7b0242019c08e87bd02ae3a141d980ed02164244309829d12bd002e00e856f158e002c163808900c6049c2d78c8e803b050c09680d7001201f4088400b8012050c06b804d175602f2004c0ad1e1603dc00486911c0e3c2c00580ad0166041414e81a302b6057c58a8b191a1d002e0568f0b02823c2c088800b1e1602b40358089021a233c2c780f70c0a0a4c34280c6801704343028efb00123c2c056806b0112233c2c780f7058e1a4402481ed0016050c2ca8f0701ae1a1414e8033003a031a024c0f70e12068c0654009812a0574082829d1e161a440af80090ae61b6c32f82750092138a004c00902bd01ae056808700d602b47f885eb020a262c0ff80b6812b3c2c05680f680d702b4348806b012a381c58c4095812a02b47f884811e16192c324863d0d22167c0c380cd0d8225a405d83150dfa137a035c0ad1fe219242f5863d0c8e1a447a2848100d6021c4c58a090b3e416c0c38e5d171a033438684de80d73d147ef806b0b51021e78580f680d702b47f884810c9617ac31e8691099a167c094830305fe061c0e7827d0dde169c03583ff202a3c4c043898b019902b608280ac81c3107c0ac40ad85921a4417f8ed310be038434884a504ea02b20b6c59d01d905ae6b985bf1af505a60a181ef0221059e08f80e480970dbc02541658862012a0b1c461009505762b2804a82b311ec7cf415788f60f2a0aac47b1e95004624b801082a712640084151896e00420a7c4bb002105360bb80108297115c0084149894200420a3c49d0021031631f801081270b04049401b818a006a029c63f00a5027e162809e828b0f045df8ba681bf157402540d587420cac02540638b2e018a04fc27108d501d607680d500ea037a014c1430cde027c4a6400b801600a2045c00b0115050e0058aa4819b002c06641418016082209ec00b059d04ee00584b48273002c28641378016235a099c00b0a3504be005813c825b002c45b412b80162752093c00b1595049600591048247002c21f4121801640aa08fc00b213d046e00583fa8233002c3fb4117801629b208ac00b138d044e0058a9c8223002c4ce410f801626da085c00b148504260058930820f002c4c141038016293207fc00b13c103f60058a5081f7002c47140f9801622b207ac00b12e903ce005891a81df002c50640ed80162982072c00b1565038e0058ac481bf002c54540dd801626fa06dc00b1219036600589c281ab002c4d640cf80162312065c00b1175031e00588ee8187002c4a340bd8016240205cc00b116102de00588de8167002c46a40a78016028c00b83fa8147002c52e407f801618b484d8aa480cf002c55740578dd20372021c00b014500de0ba8010805307bc458401f894a1a443e880370b2a003402c80ab022a015c00f80cb0dee3dac2cf8a110052021c16f8042803f1a4401b81150156129402c800d0b2a3c2c0338f07003e28b40294067806e129402c800d0fa2019c390807e81172a1c52180f5025500de37b808b006e3a44053885e815b3a4405e40a78832110405e408b806e1bdc7488fcb088210e405e407f80521bdc3e886910592167c50880870176010e6778ad51f9500de014829f094a1f4416489e5006e1a444038a09008615cc5c940379e1600dc3e882c9094a1a4404580d5068a0684107893f13ca225403f8573027a04dc0a0409f83da035455281ef0ec9026630387b0805f05841118c3a80371654161826903e208cc42c90c68027129c05a801b0c82022416182b7005e004a044c5970946011a038ccd50746012a033c2cb1965014632d8a66804725bc02889ef004625bc028825d13dd014603389f30c6e161c4b78607013227744f1805113da10bc04f854d0aae0364275807102161864436405193c625bc03389f30c6e02244fb863d00a222fc14489148113019c346809913ba278c4b7860713e6161c31b880d173e1dfc352808901b213ac2b38071046a23d204fc0670b0e18dc4c88c6913ee16642cd83f701b102664b78099117e27cc31b809e813302ac48a408981321f0c2ce8587049641cc2ab8c2b1f4a0ec459281bb0111027e4f18051821a0142033c00b13e9014602889ef013e05bc6278325135e0d341f58ed121221dfc0f6891504ca17443e18cd70586322c06c89f30b4a27d403389f68143030c008409f8b0e27ca000c00101b5024600080e4811700040f44085800211ca03dc001097101e60008cb680db0004416406380020d9202fc0011a09015e0008c9c80ab00045ec404f80022d7a023c0011dc9010e00082468083000426c403f8002198201dc00104d2077c5af80b50d26187443780ec806f00042528691058e165c0638bd9016a1c0c3f380b318ee07ec12a40218aaa012a00dc2c5209d0066216804a802327ac785800b1525001e007862c8003000400386570cb2024400c864d0c1225fa003c037000e000432b860b0bca178432686090036055400c84e300420e5c2b7854b01f6004488040218002006c32b864d02aa0064271860b0c120084015c55f01f1006601b80070002195c30586590c9a182432a839f0031006e01b80070002182c304802b073e0e54844801a8057001c62385bf187d00661ca9089158e) (ReplayFast.packedGroup 6 0x9c84388f8806b18d430385951fb6335c783854d18d20c940b280fb007a299200ac067058600d40a1859500ce161c303824d0446005201ac0d709d2184c074877718f500ce3bb81030abe20da013c1110002033c033812113c6009430387390f861ec43b88269058634542ed85d1028a03ba012c58700cd008653c80d6803b042c08688ce802b035c00a80668037332c07940178196043406c4015824e16b2009cbbb094a08dc5c78fca8023193c000807e801f00044d34007800e1904036800101e5001e0ef8001800e0b1400080d3044642a40a6816100ce00540a1800f0b32412c25485890021000600380d3046608c416290a902e609a4178861d05ba2f1c00a86410b2e02d42538063007602c4000805c8023122c51f810a801f00540a188f900cd001e0338111002a050c2c48007059a003c0a6863901ca095c2e18102800f09a43518223046200540a18007003e003c0a6811b0022019c0b88161004a180c4aa84e70c062dec47c83ad02da10dc14c401188a2278a007cf790e06001c00880150286007c03384e7023612a40078017089e17f415e822300261e3c045876b11f603fa00bc007003600540a1806709ce046c0078017013e044411180130ee218e404c401b894a0b145dd4017802a004408d84a9059a003c0a182c500ce139c1348085057a035c0938223002615243c5813b0eee08e2008c703000e129416281a1152a0414008809d002a04b4007814304d20af4033822309ce004c3c5878f0eae1d2c76583dd0215004e2c0806f02d9004600382eb003e009400a812f05d20c54270400f800e129416281a1000e007c01284a5058a02bc054800f02a200440a780568023001c252801f004a02bc007815101521f7a007c0370022052c01c4007800e0534838800702921a4c027800702920534162800f048a0682007c14d15ad001e003870301ca00540a180670b3a003c15080fc801f019c7678102800f039400a81430abe001c0078066800f03940b0800701fa059c38f8066800f00540a180070026039431a86032145004e003816101ca005c033400784d205cc0b0809701ca00540a182c50036017c349806705ae004c06f8006803709a4255810b18421da43b5877f0f92019c0b68c91177e19c200bc3b316ca044a00ac01500ce02ac02182c5003a167400b801b01dd0076088859502060ecc30386371e021ec477d87710afe160c2ed8223086a09ca00ac017003600941628641029a052400a8cf70d26053c0a881a10152030200dc01b029a41c200dc017003e0c0400f80ab002e007401080270036011a013c0ab002e007c01085951d66049c06b8067024641c40b080d101cd00862f68021210a187c2b840218266009c033401d815600842e580ab003e0084221803501ae00742ca82c50c8241c416b8269179e05cc5bb803303e6141c03d896313ca01c2019c2c50156165466b87c7015e0952010c03501ae007c055801700ce16547838eb300c215a40f881f3064a055c07383b300823a0c0198020808f0b1416b8bc7150901063fe817320e100d628a8bb320e22c14621896a8067047c21780e2804f0c94073802182460ecc04087470ece059c241401d8ca225ea00bc2c50222010c00b801d0042009c134906701a6412c17882230066035c27f85aa8067166430385ad00cd009e162859500f2009c81a9098804f07cc0f882c50042165403c802705da1414030846c804f07c400b801d04160b1430e826920ce034c17681b3053604d43288241006900862ca8a28803b0b142ca801d064a12a403c81110c0e019c05580e70c6e0ecc605877d14c9007605580e1058a165403c811100ce010c00e80270766165406484230832008406b8cd71d661a5c0998ce31cc6012c736401d858a165403c801c804f0b142ca80790c3a079457a4017829a0aa200ac149029a0b1400a80370022026c2fc831f002d00862cd863716b2009a00ec0ab01cd005e2ca80390eea08442884015829a05240a9400b81ae002c2ab801c801701ac0058595008e005c0ac801f009a014445981f30042110416380090d22141c1c988050082012402985f10106140404b90c1002a00ca029c2c71bde254c0494049809a002c2ca82c7008200841cf8051008e01ac00f80491472047414e893480a30084026844100161654023806b002e0b1c00f869104a6014c26b805109de1b9c2f68059089a012202cc2d900ca0bf2028cb4500a1014e1638cf700b2014c0938ee2808f0314023404d8016165402682c7011a095400b801f16321a440fa829d04fe03c408e813e808f051c023404d809a002c08881ed002e002417284e1028e12a413c812700ce035c38b87110efe3a3c013813c809b002c050801701ae31bc2548123009a370c033406b80d6008421c84e080d7035c03384e90016005c25484bd02a2048c09387b50205008606b857100420072024c2c70016005c63780090d2216bc0248033037e0bfa024c00b003e005c63785af00120554019c12702b2351c6bc847f1ae1007600580170b2a007c0048691003a028430e804900d61a04860867d05ce05540198421208e0d82035c01d0092002c02c80090d22135c16382ff0cf605aa026c61d0222028400f8691119e042c022807701b901260058595058e187402c863d197e005c00f8691014a1ef42fd8c6f09ae)) (q (ReplayFast.packedGroup 4 0x3406b8c53022213ac2ca863b0e4a19d43a485111e0e0c9400c8080801b02841d9800b0c76028c2cd8bad0efe3e2c39280b90b92294a004c009005a002c03380a301ea04247c58c4f0e92041405083b30c0e048c09c895502c2066c04e800c801300b403380090142002c05180bd0212046400d8eb507661c5c388805b0efe1d9c07c857f059212942ec8483091212a40b08012801f0b240a4803e801b01cc44e83da8017002c006804501e5003606d800b801607ac087400b80060004033800b024a0b0c81082230552058400081110c0e028c31b80a10c861c6c3a0875901fe3b444f185db1fb22dec1ea86ed0e29002e033800b076603fa005c0a305860aa40179020800b1a2430e867d0246436a001c2c30c823c2c007907105ae002c30f800d000a430400186830dae0242006cf0b001e0874161800d0016187c00a82d703060bfa00ac2d720e209a414e8ae9052a04c485a400b92ce3c2c0058458800b009c5d982410486001405f8458800b009c30f8bb303da000411982d720e209a409082c310f600c414e8295026242d400a81f30286046c0158004802b26540a58084801b009c3208015028e0034033800901122ecc111814300ea16740a184e70ce600a43c58033026d0056134811101ca019c000859d0b0e005401a81430b3a) (q (ReplayFast.packedGroup 3 0x14003863d0d16015406d400181860094005852702d202ac08180230186007c0728001085e044a000c0c3000204ac00580250a4e181c033821b1321002e0618001022900260128c4f0229001e0088006800b008c0618c53000a1a2c005863b014618f408b8111020610bc3508efb00ce058c7c5877f0e92099c31d87091a2a07b405b8009001e16540348142801302041d98325065a2eb40108142800b0024002811305c60232002c00913da019c00681431352002c00980a1076618ec78e8c950ece16640024013801603ac083400d8d12002c051863d011e0034083801d189d003631e8689011e028400580670146) (ReplayFast.packedGroup 1 0x231e16044400280030002005c00440038046000c0614005804a000431d8267022e345405b40018046000400281010286019c07580230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30701 : (runProg 6 (evenMask 217) (s30701,get4 s30701 0) p30701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4286 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5634 u32 32) u117 117),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7482 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4862 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u91 Z1375 91),(R Z5778 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2313,Z6680,Z2313,Z2313⟩,⟨Z3260,Z7836,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5206 u22 22) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5992 u28 28),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2590,Z6898,Z2590,Z2590⟩,Z3509⟩,⟨⟨Z650,(R Z5367 u90 90),Z650,Z650⟩,⟨(R u44 Z1832 44),Z6188,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2741,Z7183,Z2741,Z2741⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4479 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5675 u43 43) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2019 71),Z6448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7613,Z3071,Z3071⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4900 u117 117),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u91 Z1430 91),(R (R Z5802 u43 43) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2384 126),(R Z6749 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3327⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5249 u22 22) u43 43) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1704 65),Z6028,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z6961 u28 28),Z2635,Z2635⟩,Z3609⟩,⟨⟨(R Z702 u80 80),(R (R Z5393 u90 90) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1865 u108 108),Z6244,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2830 56),Z7260,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4604 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5713 u106 106) u117 117),Z1108,Z1108⟩,⟨Z2074,(R Z6552 u28 28),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4983 u32 32),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1530 126),Z5846,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2448 u107 107),Z6804,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3385⟩,⟨⟨Z551,(R (R (R Z5279 u22 22) u43 43) u107 107),Z551,Z551⟩,⟨Z1754,Z6094,Z1754,Z1754⟩,⟨Z2660,Z7055,Z2660,Z2660⟩,Z3663⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5542 u43 43) u106 106) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R (R Z6310 u28 28) u80 80),Z1899,Z1899⟩,⟨(R u56 (R u24 Z2897 24) 56),(R (R Z7297 u28 28) u80 80),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4777 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z5752,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2253 44),Z6620,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3210 126),Z7802,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z364 71),Z5035,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1585 91),Z5956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6867,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3443⟩,⟨⟨Z599,(R Z5305 u22 22),Z599,Z599⟩,⟨(R Z1815 u107 107),Z6142,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2681 20),Z7145,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3727⟩,⟨⟨(R u65 Z847 65),(R Z5606 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,Z6356,Z1952,Z1952⟩,⟨(R u121 Z2949 121),Z7396,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4393,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z961 91),(R (R Z5648 u32 32) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1990 7),Z6418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7499,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4867 u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u91 Z1381 91),(R (R Z5785 u106 106) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2320 u46 46),Z6688,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u126 Z3293 126)⟩,⟨⟨Z453,(R Z5229 u22 22),Z453,Z453⟩,⟨(R u1 Z1666 1),Z6000,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6915,Z2605,Z2605⟩,Z3519⟩,⟨⟨Z654,(R (R Z5374 u90 90) u106 106),Z654,Z654⟩,⟨(R u44 Z1836 44),Z6202,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2777 62),(R Z7197 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z5683 u117 117),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2030,Z6468,Z2030,Z2030⟩,⟨(R Z3118 u108 108),Z7662,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z287,(R Z4931 u22 22),Z287,Z287⟩,⟨Z1458,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1458,Z1458⟩,⟨Z2401,Z6756,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R Z515 u43 43),(R (R Z5258 u22 22) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1724,Z6040,Z1724,Z1724⟩,⟨Z2644,Z7020,Z2644,Z2644⟩,Z3620⟩,⟨⟨(R u7 Z707 7),(R Z5406 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1869 u108 108),Z6264,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2842,Z7270,Z2842,Z2842⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4618 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R (R Z5720 u43 43) u107 107),Z1121,Z1121⟩,⟨(R Z2080 u120 120),(R Z6568 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3198 126),(R Z7762 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4992 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1542 126),(R Z5858 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2452 u107 107),Z6813,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3412⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5284 u22 22) u43 43) u107 107),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1762 u106 106),Z6104,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,(R Z7068 u80 80),Z2664,Z2664⟩,Z3675⟩,⟨⟨(R Z754 u80 80),(R Z5562 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1921 u117 117),(R Z6320 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),(R Z7306 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4817 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5756 u43 43) u106 106) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2257 44),Z6632,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3231,Z7811,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),Z5050,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1590 91),Z5964,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3454⟩,⟨⟨Z620,(R Z5312 u22 22),Z620,Z620⟩,⟨Z1819,Z6158,Z1819,Z1819⟩,⟨Z2695,Z7156,Z2695,Z2695⟩,Z3738⟩,⟨⟨(R u65 Z856 65),(R (R Z5615 u32 32) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R (R Z7451 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4198 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4435 u32 32) u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z974 20),Z5661,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1996 7),Z6426,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4871 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1388 91),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,(R u126 Z3306 126)⟩,⟨⟨Z462,(R (R Z5235 u22 22) u32 32),Z462,Z462⟩,⟨(R u65 Z1689 65),Z6008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6927,Z2611,Z2611⟩,Z3563⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5380 u90 90) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1848,Z6214,Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z7233,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4556 u43 43) u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5696,Z1051,Z1051⟩,⟨(R u56 Z2047 56),Z6488,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3123 u108 108),Z7672,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z291,(R Z4950 u90 90),Z291,Z291⟩,⟨(R Z1472 u30 30),(R (R (R Z5813 u43 43) u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,(R Z6780 u80 80),Z2425,Z2425⟩,Z3359⟩,⟨⟨(R u91 Z522 91),(R Z5266 u22 22),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1735,Z6050,Z1735,Z1735⟩,⟨Z2648,(R Z7038 u80 80),Z2648,Z2648⟩,Z3637⟩,⟨⟨(R u7 Z716 7),(R Z5513 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1874,Z6284,Z1874,Z1874⟩,⟨(R (R Z2873 u117 117) u120 120),Z7277,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4741 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u88 88),Z5736,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2089 57),Z6582,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z7777,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5012 u43 43) u106 106) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5871 u117 117),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u44 Z2461 44),(R Z6846 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3420⟩,⟨⟨Z575,(R Z5291 u22 22),Z575,Z575⟩,⟨(R Z1787 u43 43),Z6114,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u20 Z2670 20),(R Z7080 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3691⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z5580,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1925,(R Z6330 u80 80),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7342,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4834 u32 32) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5761 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2261 44),Z6646,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3235 u64 64),Z7822,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5196 u22 22) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1595,(R Z5972 u80 80),Z1595,Z1595⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3470⟩,⟨⟨Z628,(R (R Z5345 u32 32) u90 90),Z628,Z628⟩,⟨(R u44 Z1823 44),Z6168,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7162,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3754⟩,⟨⟨Z897,(R (R (R Z5620 u32 32) u43 43) u107 107),Z897,Z897⟩,⟨Z1969,Z6384,Z1969,Z1969⟩,⟨(R u121 Z2957 121),(R Z7466 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4230 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4469,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z5671 u106 106),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u71 Z2012 71),Z6440,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7594 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1392 91),(R (R Z5797 u43 43) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,Z3319⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u65 Z1698 65),Z6020,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z6941 u80 80),Z2620,Z2620⟩,Z3569⟩,⟨⟨Z695,(R (R (R Z5385 u43 43) u90 90) u107 107),Z695,Z695⟩,⟨Z1856,Z6228,Z1856,Z1856⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4595 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R Z5704 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z6542 u28 28),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7746 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z295,(R Z4975 u117 117),Z295,Z295⟩,⟨Z1496,(R Z5828 u117 117),Z1496,Z1496⟩,⟨Z2430,(R Z6796 u28 28),Z2430,Z2430⟩,Z3376⟩,⟨⟨Z546,(R (R (R Z5273 u22 22) u106 106) u117 117),Z546,Z546⟩,⟨Z1741,Z6072,Z1741,Z1741⟩,⟨Z2655,Z7048,Z2655,Z2655⟩,Z3645⟩,⟨⟨(R u7 Z723 7),(R Z5520 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R Z6296 u80 80),Z1893,Z1893⟩,⟨(R Z2877 u117 117),Z7286,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z5745,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z7785,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5022 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1581,Z5926,Z1581,Z1581⟩,⟨Z2488,Z6860,Z2488,Z2488⟩,Z3427⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5297 u22 22),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1791 u43 43),Z6124,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u20 Z2675 20),(R Z7134 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3713⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5589 u32 32) u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u46 46),(R Z6342 u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4026⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4848,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5770 u106 106) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2268 44),Z6656,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3247,Z7831,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5200 u22 22) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5980,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2581,Z6893,Z2581,Z2581⟩,Z3475⟩,⟨⟨Z644,(R (R (R Z5354 u43 43) u90 90) u107 107),Z644,Z644⟩,⟨(R u44 Z1827 44),Z6178,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2731,Z7171,Z2731,Z2731⟩,Z3775⟩,⟨⟨(R Z913 u84 84),(R Z5625 u32 32),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1974,Z6398,Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z7473 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4246 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4288 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z5636 u32 32),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u7 Z1984 7),(R Z6411 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7487 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z189,(R Z4863 u106 106),Z189,Z189⟩,⟨(R u91 Z1376 91),(R (R Z5779 u106 106) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2316 u46 46),Z6682,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3261,Z7840,Z3261,Z3261⟩⟩,⟨⟨Z436,(R (R Z5207 u22 22) u90 90),Z436,Z436⟩,⟨(R (R Z1658 u80 80) u88 88),Z5994,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2596,Z6899,Z2596,Z2596⟩,Z3512⟩,⟨⟨Z651,(R Z5371 u90 90),Z651,Z651⟩,⟨(R u44 Z1833 44),(R Z6194 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2743,Z7186,Z2743,Z2743⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4480 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z6456 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7616,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4921 u22 22) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1439,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1439,Z1439⟩,⟨(R u126 Z2388 126),Z6750,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3328⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5250 u22 22),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨Z2640,(R Z6999 u28 28),Z2640,Z2640⟩,Z3610⟩,⟨⟨Z703,(R (R Z5399 u90 90) u117 117),Z703,Z703⟩,⟨(R Z1866 u108 108),Z6248,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2833 56),Z7263,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4614 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R Z5715 u106 106),Z1109,Z1109⟩,⟨(R Z2077 u120 120),(R Z6560 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7757 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4987 u32 32) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1535 126),(R Z5849 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u107 107),(R Z6808 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3386⟩,⟨⟨(R u44 Z553 44),(R (R (R Z5280 u22 22) u43 43) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1757,Z6098,Z1757,Z1757⟩,⟨Z2661,Z7063,Z2661,Z2661⟩,Z3665⟩,⟨⟨(R u71 Z748 71),(R Z5549 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,(R (R Z6312 u28 28) u80 80),Z1902,Z1902⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7298 u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4790 u43 43) u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5753 u43 43) u106 106) u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2254 44),Z6622,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3211,Z7803,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),Z5040,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6869,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3445⟩,⟨⟨Z609,(R Z5306 u22 22),Z609,Z609⟩,⟨(R Z1816 u107 107),Z6144,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7147,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3729⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5608 u32 32) u43 43) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z6362 u28 28),Z1953,Z1953⟩,⟨(R u121 Z2950 121),(R Z7398 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4414,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R (R Z5649 u32 32) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7529 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,(R (R Z4868 u43 43) u107 107),Z194,Z194⟩,⟨(R u91 Z1384 91),(R Z5788 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6708,Z2325,Z2325⟩,(R u126 Z3294 126)⟩,⟨⟨Z456,(R (R Z5231 u22 22) u117 117),Z456,Z456⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z6916,Z2607,Z2607⟩,Z3522⟩,⟨⟨Z657,(R (R Z5375 u90 90) u106 106),Z657,Z657⟩,⟨(R u44 Z1838 44),Z6204,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2780 62),(R Z7200 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4553 u43 43) u106 106) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z5689 u117 117),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u56 Z2038 56),Z6472,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3119,Z7666,Z3119,Z3119⟩⟩,⟨⟨Z288,(R (R Z4933 u22 22) u117 117),Z288,Z288⟩,⟨Z1459,(R (R Z5809 u43 43) u107 107),Z1459,Z1459⟩,⟨Z2404,Z6757,Z2404,Z2404⟩,Z3352⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5261 u22 22),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1726,(R Z6044 u80 80),Z1726,Z1726⟩,⟨Z2645,Z7021,Z2645,Z2645⟩,Z3632⟩,⟨⟨(R u7 Z710 7),(R (R Z5414 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1870 u108 108),Z6268,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2868,Z7271,Z2868,Z2868⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u88 88),(R (R (R Z5721 u43 43) u107 107) u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2081 u120 120),Z6572,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7766 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4993 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1546 126),(R Z5864 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2453 u107 107),Z6816,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3413⟩,⟨⟨(R u44 Z561 44),(R Z5285 u22 22),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1763 u106 106),Z6108,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R Z7069 u80 80),Z2665,Z2665⟩,Z3677⟩,⟨⟨(R (R Z779 u8 8) u32 32),Z5565,(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨(R Z1922 u117 117),(R Z6322 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),(R Z7322 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5757 u43 43) u106 106) u107 107) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2258 44),Z6634,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3232 u64 64),Z7816,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5052 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1591 91),Z5966,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3456⟩,⟨⟨Z621,(R (R Z5340 u32 32) u90 90),Z621,Z621⟩,⟨(R u44 Z1820 44),Z6162,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2700,Z7157,Z2700,Z2700⟩,Z3739⟩,⟨⟨Z859,(R (R (R Z5617 u32 32) u43 43) u107 107),Z859,Z859⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R u121 Z2954 121),(R Z7456 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4214 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4436 u32 32) u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R (R Z5663 u43 43) u106 106) u107 107),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u7 Z1997 7),Z6428,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z7590 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4872 u43 43) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1389 91),(R (R Z5794 u43 43) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,(R Z3315 u120 120)⟩,⟨⟨Z464,(R (R (R Z5237 u22 22) u32 32) u106 106),Z464,Z464⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2612,Z6930,Z2612,Z2612⟩,Z3564⟩,⟨⟨Z683,(R (R Z5381 u90 90) u106 106),Z683,Z683⟩,⟨Z1850,Z6216,Z1850,Z1850⟩,⟨(R u126 Z2815 126),Z7236,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4562 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R Z5698 u117 117),Z1054,Z1054⟩,⟨(R Z2052 u8 8),Z6492,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3124,Z7673,Z3124,Z3124⟩⟩,⟨⟨Z292,(R Z4966 u32 32),Z292,Z292⟩,⟨Z1487,(R (R Z5816 u43 43) u107 107),Z1487,Z1487⟩,⟨(R Z2426 u43 43),(R (R Z6783 u28 28) u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3372⟩,⟨⟨(R u91 Z525 91),(R (R (R (R Z5268 u22 22) u43 43) u106 106) u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1736,Z6052,Z1736,Z1736⟩,⟨Z2649,(R Z7043 u28 28),Z2649,Z2649⟩,Z3641⟩,⟨⟨(R u7 Z719 7),(R Z5514 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z6288,Z1879,Z1879⟩,⟨(R (R Z2874 u117 117) u120 120),Z7281,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4742 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5739 u117 117),Z1127,Z1127⟩,⟨(R u57 Z2100 57),Z6584,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),Z7780,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5017 u106 106) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),Z5874,(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨Z2463,(R Z6847 u28 28),Z2463,Z2463⟩,Z3422⟩,⟨⟨Z580,(R Z5292 u22 22),Z580,Z580⟩,⟨Z1788,Z6116,Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z7082,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3692⟩,⟨⟨(R (R Z784 u8 8) u32 32),(R Z5583 u117 117),(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨Z1928,(R Z6332 u80 80),Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R Z7357 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4840 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5764 u106 106) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2262 44),Z6648,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3243,Z7824,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5197 u22 22) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3471⟩,⟨⟨Z631,(R (R (R Z5348 u32 32) u90 90) u117 117),Z631,Z631⟩,⟨Z1824,Z6172,Z1824,Z1824⟩,⟨(R (R Z2718 u84 84) u120 120),Z7165,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3756⟩,⟨⟨Z909,(R (R (R (R Z5621 u32 32) u43 43) u107 107) u117 117),Z909,Z909⟩,⟨Z1971,Z6390,Z1971,Z1971⟩,⟨(R u121 Z2958 121),(R Z7467 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4234 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4473 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5672 u43 43) u107 107),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u71 Z2013 71),Z6442,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z7595 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1393 91),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2346,(R Z6738 u28 28),Z2346,Z2346⟩,Z3320⟩,⟨⟨(R Z488 u106 106),(R (R Z5245 u22 22) u32 32),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6943 u80 80),Z2623,Z2623⟩,Z3570⟩,⟨⟨(R Z699 u80 80),(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1857,Z6232,Z1857,Z1857⟩,⟨(R u56 Z2826 56),(R Z7255 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R Z4596 u43 43) u107 107),Z35,Z35⟩,⟨(R Z1073 u117 117),(R (R (R Z5708 u43 43) u106 106) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2067,(R Z6544 u28 28),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z296,Z4977,Z296,Z296⟩,⟨Z1497,(R Z5833 u117 117),Z1497,Z1497⟩,⟨Z2431,Z6798,Z2431,Z2431⟩,Z3380⟩,⟨⟨Z547,(R (R Z5275 u22 22) u106 106),Z547,Z547⟩,⟨Z1744,Z6076,Z1744,Z1744⟩,⟨Z2656,Z7051,Z2656,Z2656⟩,Z3647⟩,⟨⟨(R u7 Z725 7),(R (R Z5523 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R Z6300 u80 80),Z1894,Z1894⟩,⟨(R u56 Z2884 56),Z7290,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4770 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z5746,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6602,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),Z7790,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5024 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1582,Z5942,Z1582,Z1582⟩,⟨(R (R Z2502 u80 80) u108 108),Z6861,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3428⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5299 u22 22) u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1794,(R Z6130 u28 28),Z1794,Z1794⟩,⟨(R u56 Z2677 56),(R Z7135 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3715⟩,⟨⟨(R u65 Z840 65),(R Z5597 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R Z6348 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2946 57),Z7381,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4042⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4850 u43 43) u107 107),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1369 91),(R Z5773 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨Z3257,Z7832,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5201 u22 22) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u88 88),Z5982,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2582,Z6894,Z2582,Z2582⟩,Z3501⟩,⟨⟨Z646,(R (R Z5363 u90 90) u106 106),Z646,Z646⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨Z2735,Z7172,Z2735,Z2735⟩,Z3776⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5628 u32 32) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,Z6400,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z7474 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4306 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,(R Z5637 u32 32),Z956,Z956⟩,⟨(R u7 Z1986 7),(R Z6412 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4864 u106 106) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z1378 91),(R Z5782 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2318 u46 46),Z6684,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3263,Z7842,Z3263,Z3263⟩⟩,⟨⟨Z440,(R (R Z5222 u22 22) u32 32),Z440,Z440⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨Z2599,Z6900,Z2599,Z2599⟩,Z3515⟩,⟨⟨Z652,(R Z5372 u90 90),Z652,Z652⟩,⟨Z1834,(R Z6196 u28 28),Z1834,Z1834⟩,⟨Z2744,(R (R Z7192 u28 28) u80 80),Z2744,Z2744⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R (R Z5678 u43 43) u107 107),Z1041,Z1041⟩,⟨(R u71 Z2022 71),Z6460,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3102,Z7631,Z3102,Z3102⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4924 u22 22) u32 32),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5805 u43 43) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6751,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3335⟩,⟨⟨Z493,(R Z5256 u22 22),Z493,Z493⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨Z2642,Z7007,Z2642,Z2642⟩,Z3611⟩,⟨⟨(R Z704 u80 80),(R Z5401 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1867,(R Z6256 u28 28),Z1867,Z1867⟩,⟨Z2836,Z7264,Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4615 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R (R Z5718 u43 43) u107 107),Z1112,Z1112⟩,⟨Z2078,(R Z6562 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3195 126),(R Z7760 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4989 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1536 126),Z5852,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2450 u107 107),Z6810,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3388⟩,⟨⟨(R u44 Z555 44),(R (R (R (R Z5281 u22 22) u43 43) u107 107) u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1759 u106 106),Z6100,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2662,Z7066,Z2662,Z2662⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,(R Z6316 u80 80),Z1919,Z1919⟩,⟨(R u57 Z2933 57),(R Z7302 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3883⟩⟩,⟨⟨⟨Z87,(R (R Z4795 u90 90) u117 117),Z87,Z87⟩,⟨Z1235,(R (R (R Z5754 u43 43) u106 106) u107 107),Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z6626,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3229,Z7806,Z3229,Z3229⟩⟩,⟨⟨Z387,Z5045,Z387,Z387⟩,⟨Z1588,Z5960,Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3446⟩,⟨⟨Z615,(R (R Z5308 u22 22) u117 117),Z615,Z615⟩,⟨(R Z1817 u107 107),Z6148,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7151,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3732⟩,⟨⟨(R u65 Z853 65),(R (R Z5612 u32 32) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4433 u32 32) u43 43) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5652 u32 32),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u7 Z1993 7),Z6422,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4869 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1386 91),(R (R Z5789 u43 43) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2332,Z6710,Z2332,Z2332⟩,(R u126 Z3302 126)⟩,⟨⟨Z459,(R Z5233 u22 22),Z459,Z459⟩,⟨(R u1 Z1674 1),Z6004,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,Z6918,Z2608,Z2608⟩,Z3524⟩,⟨⟨Z663,(R (R Z5377 u90 90) u106 106),Z663,Z663⟩,⟨Z1845,Z6208,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7201 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4554 u43 43) u106 106) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u23 23),Z5691,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u56 Z2042 56),Z6476,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3120 u108 108),Z7668,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z289,(R Z4935 u22 22),Z289,Z289⟩,⟨Z1461,(R (R Z5810 u43 43) u107 107),Z1461,Z1461⟩,⟨(R Z2422 u43 43),Z6762,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3353⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5262 u22 22),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨Z2646,Z7028,Z2646,Z2646⟩,Z3633⟩,⟨⟨(R u7 Z713 7),(R Z5417 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,Z6272,Z1871,Z1871⟩,⟨Z2869,Z7273,Z2869,Z2869⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u88 88),(R (R Z5723 u43 43) u107 107),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2082 u120 120),Z6576,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),Z7771,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4994,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z5865 u117 117),Z1553,Z1553⟩,⟨Z2454,(R Z6819 u28 28),Z2454,Z2454⟩,Z3415⟩,⟨⟨(R u44 Z564 44),(R (R Z5288 u22 22) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1764 u106 106),(R Z6110 u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R (R Z7072 u28 28) u80 80),Z2666,Z2666⟩,Z3689⟩,⟨⟨(R Z780 u8 8),(R Z5573 u117 117),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R Z1923 u117 117),(R Z6324 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),Z7340,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3982 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4829 u32 32) u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5759 u43 43) u106 106) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2259 44),Z6636,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3233 u64 64),Z7818,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5053 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1592 91),Z5968,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2541 121),(R Z6886 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3458⟩,⟨⟨Z623,(R (R (R Z5342 u32 32) u90 90) u106 106),Z623,Z623⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨Z2706,Z7158,Z2706,Z2706⟩,Z3750⟩,⟨⟨Z864,(R (R (R Z5618 u32 32) u43 43) u107 107),Z864,Z864⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7463 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4220 u22 22) u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4443 u32 32),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5668 u106 106) u117 117),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u71 Z2007 71),Z6430,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),(R Z7591 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4874 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1390 91),(R (R Z5795 u43 43) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,Z3317⟩,⟨⟨Z467,(R (R (R (R Z5238 u22 22) u32 32) u43 43) u107 107),Z467,Z467⟩,⟨(R u65 Z1694 65),Z6012,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6932 u80 80),Z2613,Z2613⟩,Z3566⟩,⟨⟨Z684,(R (R (R Z5383 u43 43) u90 90) u107 107),Z684,Z684⟩,⟨Z1851,Z6224,Z1851,Z1851⟩,⟨(R u126 Z2816 126),Z7237,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4590 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5701,Z1060,Z1060⟩,⟨Z2057,(R Z6536 u28 28),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7676,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z293,Z4968,Z293,Z293⟩,⟨Z1490,(R Z5819 u117 117),Z1490,Z1490⟩,⟨(R Z2427 u43 43),(R Z6788 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3373⟩,⟨⟨(R u91 Z531 91),(R (R Z5269 u22 22) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1738,Z6056,Z1738,Z1738⟩,⟨Z2651,Z7044,Z2651,Z2651⟩,Z3642⟩,⟨⟨(R u7 Z720 7),(R (R Z5517 u32 32) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,⟨(R (R Z2875 u117 117) u120 120),Z7284,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4744,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u88 88),Z5741,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u57 Z2102 57),Z6592,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),Z7781,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5019 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1579 u23 23) u27 27),Z5898,(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u44 Z2472 44),Z6856,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3424⟩,⟨⟨Z586,(R (R Z5294 u22 22) u117 117),Z586,Z586⟩,⟨(R Z1789 u43 43),Z6118,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2672 56),(R Z7097 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3696⟩,⟨⟨Z811,Z5586,Z811,Z811⟩,⟨Z1931,(R Z6338 u80 80),Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z7360 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5768 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6650,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3244,Z7825,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1598 91),Z5976,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,Z3472⟩,⟨⟨Z632,(R (R Z5350 u32 32) u90 90),Z632,Z632⟩,⟨Z1825,(R Z6174 u80 80),Z1825,Z1825⟩,⟨Z2722,Z7166,Z2722,Z2722⟩,Z3757⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5623 u32 32) u43 43) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1972,Z6392,Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R Z7469 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4238 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4477 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z986 20),(R (R Z5673 u43 43) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2016 71),Z6444,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7596 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z247,Z4887,Z247,Z247⟩,⟨(R u91 Z1426 91),(R (R Z5800 u43 43) u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2377 126),Z6740,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3322⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z5246 u22 22) u32 32),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u65 Z1701 65),Z6024,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,(R Z6944 u80 80),Z2630,Z2630⟩,Z3589⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5388 u43 43) u90 90) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1860,(R Z6236 u80 80),Z1860,Z1860⟩,⟨(R u56 Z2827 56),Z7257,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4600 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R Z5710 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2069,(R Z6548 u28 28),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7752 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4979 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1498,(R Z5834 u117 117),Z1498,Z1498⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,Z3382⟩,⟨⟨Z548,(R (R Z5276 u22 22) u106 106),Z548,Z548⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨Z2657,Z7052,Z2657,Z2657⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R Z5533 u43 43) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R Z6302 u80 80),Z1897,Z1897⟩,⟨(R u56 (R u24 Z2885 24) 56),Z7292,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4775 u22 22) u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R Z5748 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2151 44),Z6604,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3208 126),Z7798,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1583,Z5950,Z1583,Z1583⟩,⟨(R (R Z2503 u80 80) u108 108),Z6864,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3430⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5301 u22 22),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1813 u107 107),(R Z6132 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2678 56),Z7140,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3725⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5599 u32 32) u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),Z6350,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2947 57),Z7382,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4046⟩⟩,⟨⟨⟨Z182,(R (R (R Z4859 u43 43) u106 106) u107 107),Z182,Z182⟩,⟨(R u91 Z1372 91),(R Z5774 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2306,Z6672,Z2306,Z2306⟩,⟨Z3258,Z7834,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5202 u22 22) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1655 u80 80),Z5984,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2585,Z6895,Z2585,Z2585⟩,Z3503⟩,⟨⟨Z647,(R (R (R Z5364 u43 43) u90 90) u107 107),Z647,Z647⟩,⟨(R u44 Z1829 44),Z6182,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2738,(R Z7173 u80 80),Z2738,Z2738⟩,Z3778⟩,⟨⟨(R Z915 u90 90),(R Z5631 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1976,Z6404,Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z7480 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4382 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z958 91),(R Z5646 u32 32),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z6416,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7494,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4866 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z1379 91),(R (R Z5784 u106 106) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2319 u46 46),Z6686,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3291 126),Z7847,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z452,(R Z5224 u22 22),Z452,Z452⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6912,Z2602,Z2602⟩,Z3517⟩,⟨⟨Z653,(R (R (R (R Z5373 u43 43) u90 90) u106 106) u107 107),Z653,Z653⟩,⟨(R u44 Z1835 44),Z6200,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7193 u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4514 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z5679 u43 43) u107 107),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u71 Z2023 71),Z6464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z7655,Z3115,Z3115⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4927 u22 22) u106 106),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1447,(R (R Z5806 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6754 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3341⟩,⟨⟨(R Z514 u27 27),(R Z5257 u22 22),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1723,Z6036,Z1723,Z1723⟩,⟨Z2643,Z7017,Z2643,Z2643⟩,Z3613⟩,⟨⟨Z705,(R Z5402 u90 90),Z705,Z705⟩,⟨(R Z1868 u108 108),Z6260,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2839,Z7267,Z2839,Z2839⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4616 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R (R Z5719 u43 43) u107 107),Z1119,Z1119⟩,⟨(R Z2079 u120 120),(R Z6566 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),(R Z7761 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4990 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1541 126),Z5855,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2451,Z6811,Z2451,Z2451⟩,Z3390⟩,⟨⟨Z557,(R (R (R Z5283 u22 22) u43 43) u107 107),Z557,Z557⟩,⟨(R Z1760 u106 106),Z6102,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,Z7067,Z2663,Z2663⟩,Z3671⟩,⟨⟨(R u71 Z751 71),(R (R Z5557 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u117 117),(R Z6318 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z7305 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5755 u43 43) u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2256 44),Z6628,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3230,Z7810,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,Z5962,Z1589,Z1589⟩,⟨(R u57 Z2512 57),Z6876,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3447⟩,⟨⟨Z618,(R (R Z5309 u22 22) u117 117),Z618,Z618⟩,⟨Z1818,Z6152,Z1818,Z1818⟩,⟨Z2694,Z7153,Z2694,Z2694⟩,Z3733⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5613 u32 32) u106 106) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,Z6372,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7416 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4190 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4434 u32 32) u43 43) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z973 20),(R (R Z5654 u43 43) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),Z6424,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4870 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1387 91),(R (R Z5790 u43 43) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2334,Z6712,Z2334,Z2334⟩,(R u126 Z3303 126)⟩,⟨⟨Z461,(R Z5234 u22 22),Z461,Z461⟩,⟨(R u1 Z1675 1),Z6006,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2610,(R Z6922 u28 28),Z2610,Z2610⟩,Z3525⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7217 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4555 u43 43) u106 106) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,Z5692,Z1050,Z1050⟩,⟨(R u56 Z2044 56),Z6484,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3121 u108 108),Z7671,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z290,(R Z4936 u22 22),Z290,Z290⟩,⟨(R Z1470 u30 30),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),(R Z6779 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3355⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5264 u22 22) u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1734,Z6048,Z1734,Z1734⟩,⟨Z2647,Z7029,Z2647,Z2647⟩,Z3635⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5512 u32 32) u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1873,Z6276,Z1873,Z1873⟩,⟨(R (R Z2872 u117 117) u120 120),Z7276,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4734 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u88 88),(R (R Z5724 u43 43) u107 107),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z7775,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5003 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),Z5868,(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨(R u44 Z2459 44),(R Z6842 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3417⟩,⟨⟨Z574,(R Z5290 u22 22),Z574,Z574⟩,⟨Z1765,(R Z6112 u80 80),Z1765,Z1765⟩,⟨(R u56 Z2667 56),(R Z7077 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3690⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5577 u117 117),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1924,(R Z6328 u80 80),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7341,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4831 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5760 u43 43) u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2260 44),Z6644,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3234 u64 64),Z7821,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z5056,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1594,(R Z5970 u80 80),Z1594,Z1594⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3469⟩,⟨⟨Z625,(R (R (R (R Z5343 u32 32) u43 43) u90 90) u107 107),Z625,Z625⟩,⟨Z1822,Z6166,Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u120 120),Z7161,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3752⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5619 u32 32) u43 43) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨(R u121 Z2956 121),(R Z7465 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4226 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4453 u32 32) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z980 20),(R Z5670 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2010 71),Z6432,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z7592 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4875 u43 43) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1391 91),(R (R Z5796 u43 43) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2344,(R Z6733 u80 80),Z2344,Z2344⟩,Z3318⟩,⟨⟨Z477,(R (R Z5239 u22 22) u32 32),Z477,Z477⟩,⟨(R u65 Z1695 65),Z6018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R (R Z6936 u28 28) u80 80),Z2619,Z2619⟩,Z3568⟩,⟨⟨Z685,(R (R (R Z5384 u43 43) u90 90) u107 107),Z685,Z685⟩,⟨Z1854,Z6226,Z1854,Z1854⟩,⟨(R u126 Z2818 126),(R Z7250 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4594 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5703 u117 117),Z1070,Z1070⟩,⟨Z2058,(R Z6538 u28 28),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7686,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z294,Z4971,Z294,Z294⟩,⟨Z1495,(R Z5824 u117 117),Z1495,Z1495⟩,⟨Z2429,Z6793,Z2429,Z2429⟩,Z3375⟩,⟨⟨(R Z541 u107 107),(R (R Z5270 u22 22) u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1739,Z6068,Z1739,Z1739⟩,⟨Z2652,Z7046,Z2652,Z2652⟩,Z3644⟩,⟨⟨(R u7 Z722 7),(R Z5519 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,(R Z6294 u80 80),Z1888,Z1888⟩,⟨(R Z2876 u120 120),Z7285,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z5743 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6596,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7782,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5021 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1580 91),Z5906,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2482,Z6858,Z2482,Z2482⟩,Z3425⟩,⟨⟨(R Z593 u80 80),(R Z5296 u22 22),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1790 u43 43),Z6120,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7132 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3710⟩,⟨⟨(R u1 Z817 1),(R Z5587 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z6340 u80 80),Z1937,Z1937⟩,⟨(R u57 Z2944 57),Z7372,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4014 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4845 u117 117),Z141,Z141⟩,⟨(R Z1312 u28 28),(R Z5769 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6652,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3245,Z7826,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5199 u22 22) u43 43) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1603,Z5978,Z1603,Z1603⟩,⟨Z2576,Z6892,Z2576,Z2576⟩,Z3473⟩,⟨⟨Z635,(R (R Z5353 u90 90) u106 106),Z635,Z635⟩,⟨(R u44 Z1826 44),(R Z6176 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2729,Z7170,Z2729,Z2729⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5624 u32 32) u43 43) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1973,Z6394,Z1973,Z1973⟩,⟨(R u121 Z2960 121),(R Z7472 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4245 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4478 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z5674 u43 43) u107 107),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7605,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z265,Z4897,Z265,Z265⟩,⟨(R u91 Z1427 91),(R (R Z5801 u43 43) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2382 126),Z6741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3323⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5248 u22 22) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1703 65),Z6026,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6945 u80 80),Z2632,Z2632⟩,Z3593⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5389 u43 43) u90 90) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1863,Z6240,Z1863,Z1863⟩,⟨(R u56 Z2828 56),Z7258,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4603 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R Z5712 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2071,(R Z6550 u28 28),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R Z4982 u32 32) u43 43) u107 107),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1499,(R Z5839 u117 117),Z1499,Z1499⟩,⟨Z2437,Z6801,Z2437,Z2437⟩,Z3384⟩,⟨⟨(R u44 Z550 44),(R (R (R Z5278 u22 22) u43 43) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1751,Z6092,Z1751,Z1751⟩,⟨Z2658,Z7054,Z2658,Z2658⟩,Z3661⟩,⟨⟨(R u71 Z745 71),Z5540,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R Z6304 u80 80),Z1898,Z1898⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7293 u80 80),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4776 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z5749 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),Z6610,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3209 126),Z7801,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5027 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1584 91),Z5954,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2504 u80 80),Z6866,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3441⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5303 u22 22) u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7144,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3726⟩,⟨⟨(R u65 Z845 65),(R Z5601 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z6352,Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z7383,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4054 u22 22)⟩⟩,⟨⟨⟨Z185,(R Z4861 u106 106),Z185,Z185⟩,⟨(R u91 Z1373 91),(R Z5777 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2310,Z6678,Z2310,Z2310⟩,⟨Z3259,Z7835,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5990 u28 28),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2586,Z6896,Z2586,Z2586⟩,Z3506⟩,⟨⟨Z649,(R Z5366 u90 90),Z649,Z649⟩,⟨Z1831,Z6184,Z1831,Z1831⟩,⟨Z2740,Z7179,Z2740,Z2740⟩,Z3780⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5633 u32 32),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z6409 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z7481 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4280 u43 43) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30701 ok30701)
