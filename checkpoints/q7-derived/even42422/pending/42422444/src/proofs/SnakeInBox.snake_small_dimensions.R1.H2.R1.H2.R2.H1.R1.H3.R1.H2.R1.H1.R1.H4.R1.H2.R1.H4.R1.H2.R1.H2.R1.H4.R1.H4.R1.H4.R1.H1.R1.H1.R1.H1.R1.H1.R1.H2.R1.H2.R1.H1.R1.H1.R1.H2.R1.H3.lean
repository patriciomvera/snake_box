import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 972859988789952534) (lf 90117)) (node (lf 127005875298467) (lf 8486529180390187106332) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996997) (lf 9371981922920320254016) (lf 5167996997) (lf 5167996997)) (node (lf 24696913968) (lf 1130531060959739942) (lf 24696913968) (lf 24696913968))) (node (node (lf 109960827576452) (lf 6040223755) (lf 1044942872669356064) (lf 109960827576452)) (node (lf 169328347742228) (lf 126457259802696) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 126450683035734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105589) (lf 1103503968992739416) (lf 2105589) (lf 2105589))) (node (node (lf 29139004497941) (lf 704536) (lf 1071975470918910040) (lf 29139004497941)) (node (lf 140200686117023) (lf 94563772039212) (lf 140200686117023) (lf 140200686117023)) (node (lf 139652943691934) (lf 1103512759717183496) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 1035953265466703896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56629748359235) (lf 9371864823832450269238) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908841) (lf 137999044313114) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 6051207677487115059220) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 109960223064088) (lf 7969786155846221561878) (lf 1204359)) (node (lf 164929965760524) (lf 12214255668) (lf 164929965760524) (lf 164929965760524)) (node (lf 7449731147) (lf 1117002666804428872) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1103512762401538096) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401540) (lf 109956800512011) (lf 8560289139485441769508) (lf 918828891648401540)) (node (lf 105015642742935) (lf 17046683732) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1117015860944044122) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445881521099734106334) (lf 5534689829625983565832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546408279848181766) (lf 5771788312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691389105) (lf 1144008871808548908) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 1103492968776024076) (lf 15772475619) (lf 15772475619)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 128653330300956) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1035927976699183158) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 137999849668640) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178841) (lf 101165002129428) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 85767946993675) (lf 8191246163922941165590) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 112162400469046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101190345) (lf 1008918473160212556) (lf 15101190345) (lf 15101190345)) (node (lf 8523800631) (lf 1103490773108179006) (lf 8523800631) (lf 8523800631))) (node (node (lf 113260302041222) (lf 128649974693899) (lf 8560289140584953397286) (lf 113260302041222)) (node (lf 172627486793778) (lf 136354475212896) (lf 172627486793778) (lf 172627486793778)) (node (lf 6107521051) (lf 9372063008604333998182) (lf 6107521051) (lf 6107521051)) (node (lf 3293443) (lf 7231799291609604079624) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1026926274868150296) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 5772050484) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 134702523645972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 6124994649384040972300) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 819740900128636956) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 918836584202731578) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234498250) (lf 1103473179177041956) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457383) (lf 855785094202769428) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 15435874315) (lf 972867685371379744) (lf 581639)) (node (lf 105564995944592) (lf 139650460008506) (lf 105564995944592) (lf 105564995944592)) (node (lf 102157552558725185994768402) (lf 136347495645268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775456441) (lf 1130514570432561222) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 819740897712504856) (lf 999903583229689918) (lf 1812111379)) (node (lf 1564735) (lf 819749695819005996) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1130500272620437512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 891787497707929608) (lf 3260685) (lf 3260685))) (node (node (lf 102265185853586) (lf 128649974677528) (lf 102265185853586) (lf 102265185853586)) (node (lf 97926681079912863791333380) (lf 1144037459110920244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 1103472078725873686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244351) (lf 891789696731185164) (lf 3244351) (lf 3244351))) (node (node (lf 10773132750418740527108) (lf 85767679016988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262138234951729288) (lf 9371864829330008408128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61030076833871) (lf 1130534359360454692) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359091) (lf 8560181044298291658772) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155655) (lf 3539327) (lf 7305649325995941199894) (lf 155655)) (node (lf 1035927981061849222) (lf 102266124582956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 8265060189303468556360) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 138001058758704) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1026920777309929483) (lf 1044957166320730144) (lf 1155085)) (node (lf 11437512784544503578646) (lf 123158993305676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 1035951066443415638) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 1103509466953613406) (lf 2007229) (lf 2007229))) (node (node (lf 83418980732527781374738436) (lf 15435874328) (lf 8560262132181328658494) (lf 83418980732527781374738436)) (node (lf 140200551833759) (lf 1035922479140995116) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321433) (lf 1130485979237498892) (lf 15101321433) (lf 15101321433)) (node (lf 3408153) (lf 1044936277747367944) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1026920777310175286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 138001058578458) (lf 8121032807) (lf 8121032807)) (node (lf 3457353) (lf 7231799298206673846292) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 9060401176) (lf 909828289865531414) (lf 1597587)) (node (lf 11879686285) (lf 688180) (lf 11879686285) (lf 11879686285)) (node (lf 1695947) (lf 9150593976835685220424) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 138001998348358) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 112156226453515) (lf 891813892429758502) (lf 253963)) (node (lf 9076653869361651925142) (lf 15435874390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1053968763756265562) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067257) (lf 828743704423596040) (lf 17249067257) (lf 17249067257))) (node (node (lf 86871553228934) (lf 136347495333912) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 1144014369366392884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8634112179769926238370) (lf 1103512759985618956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 35736342749213) (lf 774704903452196892) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 16845832224) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 972858889278324756) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 425995) (lf 8560289131788860375062) (lf 11074084997)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 15101141137) (lf 1144026463994593356) (lf 15101141137) (lf 15101141137)) (node (lf 17114800375) (lf 1130525565012131902) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 125351037190155) (lf 972878686393663536) (lf 3288473613)) (node (lf 12685107355) (lf 136354743648356) (lf 12685107355) (lf 12685107355)) (node (lf 745557) (lf 1103463281693196296) (lf 745557) (lf 745557)) (node (lf 3482023) (lf 8191029983444245594120) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1053952271081603096) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 126450682986548) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1103490770289606676) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7969669056758351577100) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 9371765730346996776988) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125705) (lf 1144016568389894202) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676941) (lf 134702523777060) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 972878684514615316) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 94561490010123) (lf 101166881308704) (lf 1630343)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 5704933397) (lf 1117015860944044116) (lf 5704933397) (lf 5704933397)) (node (lf 136904835801273) (lf 1130525565549002822) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 85767544340504) (lf 972885284000301124) (lf 10403094675)) (node (lf 35738356211759) (lf 9371765739143089799212) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418639) (lf 1130507969201946632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 7305649318299359805448) (lf 3211535) (lf 3211535))) (node (node (lf 2214830107) (lf 123151745466392) (lf 2214830107) (lf 2214830107)) (node (lf 125907840311491) (lf 8486340043499488362550) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1130500273559961622) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375425) (lf 828753600296828940) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 1035913683047972892) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 1116998268757901376) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 138001058676774) (lf 131407411994831) (lf 131407411994831)) (node (lf 3252619) (lf 693636808134836246) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 1105944) (lf 828753600967917590) (lf 286739)) (node (lf 12483657890) (lf 11543429164) (lf 12483657890) (lf 12483657890)) (node (lf 15906480325) (lf 1026930672914825288) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 1103490772168654896) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 102260621656075) (lf 7969786163542802956324) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 1117018059967332438) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10000416900) (lf 900814488306286616) (lf 10000416900) (lf 10000416900)) (node (lf 1144019871287656606) (lf 94564040491052) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913040483) (lf 1130493675819008012) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 8191237149027105013768) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1144014369366638646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 8559964871516177481748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 128649974185995) (lf 1071957876451164182) (lf 872488965)) (node (lf 15906218149) (lf 15301640244) (lf 15906218149) (lf 15906218149)) (node (lf 13893198023) (lf 112156226519116) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 134705074077790) (lf 2007269) (lf 2007269))) (node (node (lf 647215) (lf 6040485899) (lf 1044936279760633894) (lf 647215)) (node (lf 136902151184567) (lf 15301640282) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 1144050653250650202) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018049) (lf 8191020976244990836744) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619768341) (lf 1026920777309929496) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231119024) (lf 105559156588596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603338648727339044) (lf 1130488178797658132) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777233) (lf 864776894657495068) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166948361) (lf 9371981917422762115126) (lf 48933166948361) (lf 48933166948361)) (node (lf 199018786078794) (lf 138001997414432) (lf 199018786078794) (lf 199018786078794)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 13691314252) (lf 891797393312579610) (lf 13221601413)) (node (lf 4362477615) (lf 139650191573046) (lf 4362477615) (lf 4362477615)) (node (lf 123159128408208) (lf 125351037157460) (lf 123159128408208) (lf 123159128408208)) (node (lf 17114783927) (lf 1103490773510832196) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731940489) (lf 139646433181707) (lf 8191237171017337569328) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 139653412798566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794701) (lf 1130488177992351752) (lf 794701) (lf 794701)) (node (lf 3211529) (lf 7305604282303086018568) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1008918473160097816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 6040502324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 1103503964429336596) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 7010456379322219577356) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 864776896402423836) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 9371981919621785370682) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 7305766418486741418004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 94567060389932) (lf 107764488110112) (lf 79791760533807327459983364)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 5704818709) (lf 1117018059967332436) (lf 5704818709) (lf 5704818709)) (node (lf 9187586568371679461560) (lf 1130534361642156102) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 1144000075715018776) (lf 909835988728627270) (lf 12013723795)) (node (lf 69823216705591) (lf 9371783753541599313964) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 1103492968507588616) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 139646433148952) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311429) (lf 8265006136212335362102) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 891813890684928012) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 85767947468828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1008911876090445888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 1103490771497566246) (lf 131407344877774) (lf 131407344877774)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 9060122648) (lf 8191102048734865047574) (lf 1106053)) (node (lf 15704998050) (lf 126455380754476) (lf 15704998050) (lf 15704998050)) (node (lf 1062962225558880396) (lf 1144024264971288648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 1103500667773452336) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 1144019866924613643) (lf 1071957877390688292) (lf 112710479093893)) (node (lf 135802102669479) (lf 15301640276) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 1144050653250650198) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 828739306377019400) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447000599) (lf 100059182432280) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028272) (lf 1026915279752085548) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 138001058463756) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 8560181037701221892104) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 10469720092) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1116992771199778870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1130534358689366042) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539285) (lf 7305604288900155785236) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 837755296490422283) (lf 8191237156723686408214) (lf 1409392645)) (node (lf 103915728511117) (lf 17046683700) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1117004865827668044) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 134706147819630) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 136347495596043) (lf 8191237165519779430438) (lf 1695889)) (node (lf 16644513974) (lf 17046683738) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007624) (lf 9372063005305799114848) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 6051207670890045292552) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 1144016568389681176) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 109957203165236) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 1103473178103300116) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801))) (node (node (lf 87045020344130017658339344) (lf 1116978477548339228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490512069) (lf 864793389076840506) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 138003205521440) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457381) (lf 828759098391920660) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 704523) (lf 882806692369694746) (lf 1105927)) (node (lf 106114751766673) (lf 12482986042) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 123151745499220) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 1103509465208782916) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187977) (lf 1144040758250029158) (lf 8560289146082511536176) (lf 1187977)) (node (lf 12953559213) (lf 94563637559340) (lf 12953559213) (lf 12953559213)) (node (lf 630813) (lf 1130493675550572552) (lf 630813) (lf 630813)) (node (lf 3326217) (lf 747672307484590088) (lf 3326217) (lf 3326217))) (node (node (lf 837756402579759250) (lf 6040485912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55530505183301) (lf 126450683035700) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 1130534358286712852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 7969687071156861091852) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338083) (lf 8486403079600620503068) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143177) (lf 918839882737614912) (lf 15638143177) (lf 15638143177)) (node (lf 7449960495) (lf 1103503965503078436) (lf 7449960495) (lf 7449960495)) (node (lf 3441009) (lf 8560172037099036901396) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900799099506311300) (lf 1053936877918584843) (lf 127555697704992) (lf 900799099506311300)) (node (lf 837769598262853778) (lf 13422477384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254343) (lf 1144042956669141076) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056379) (lf 1130525565817438282) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 12885426200) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 106115691405471) (lf 900814489246040108) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 1103503963624030216) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277077) (lf 7305703361494888349704) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 136347495645208) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 900819986669961270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 1130522263792844822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 7305793435686459179020) (lf 3227973) (lf 3227973))) (node (node (lf 10846928735012479320070) (lf 1035913683048022044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128656686547147) (lf 1144019866924826688) (lf 128656686547147) (lf 128656686547147)) (node (lf 7449944113) (lf 1130522264866586662) (lf 7449944113) (lf 7449944113)) (node (lf 3219847) (lf 101165136347158) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 999881586956828694) (lf 155653)) (node (lf 100066766635142) (lf 9371981903129110954012) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 9371999937318829768768) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1103512761730449446) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 126452897726516) (lf 972886377069330464) (lf 106507)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 136347495645270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 1103509466550960216) (lf 2105581) (lf 2105581))) (node (node (lf 46731190542357) (lf 737304) (lf 1071984267011932264) (lf 46731190542357)) (node (lf 105015911309471) (lf 94564040474668) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 909828288926007304) (lf 3277079) (lf 3277079))) (node (node (lf 103364630315148) (lf 1117018059967332376) (lf 103364630315148) (lf 103364630315148)) (node (lf 47834058006599) (lf 100061330178102) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274597) (lf 1130493676758532122) (lf 7047274597) (lf 7047274597)) (node (lf 3260743) (lf 6124994653782087483412) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 112155286503435) (lf 855785094336987158) (lf 1335431)) (node (lf 164929764360204) (lf 12482723892) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989319) (lf 1144024264971305032) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1130534360165761072) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 109960223211592) (lf 828759099599880230) (lf 253969)) (node (lf 135802505322663) (lf 737366) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 1144037459110920282) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099734106302) (lf 5682263782215928414216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84023517546408279781031942) (lf 123151745187864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744825) (lf 9371954890327439704108) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 1053942375477100598) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 134701985955872) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 855765297221861396) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 1026906483658555403) (lf 8560181045397803286550) (lf 4630814725)) (node (lf 3288719399) (lf 12214501430) (lf 3288719399) (lf 3288719399)) (node (lf 15101173961) (lf 1026932871938129996) (lf 15101173961) (lf 15101173961)) (node (lf 7986798679) (lf 1130512370872401982) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 136348502523990) (lf 855785096081817648) (lf 1187857)) (node (lf 1414164371814629402) (lf 139653010145376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 9372063010803357253738) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 1116998268757737496) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 6040485940) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 138001058529300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 6493929530858903093260) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 102260353433658) (lf 15638012103) (lf 15638012103)) (node (lf 15906726117) (lf 1130494776941264932) (lf 15906726117) (lf 15906726117)) (node (lf 3228009) (lf 882806691967041556) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122439) (lf 15704342539) (lf 1044925280483049504) (lf 1122439)) (node (lf 12886352016) (lf 12885590080) (lf 12886352016) (lf 12886352016)) (node (lf 14161559698) (lf 139646433181780) (lf 14161559698) (lf 14161559698)) (node (lf 136905775325369) (lf 1103500669249847366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 837755296490422296) (lf 1071961177267748926) (lf 5570207763)) (node (lf 35738356244535) (lf 819749696221659180) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 134702523547656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 972852292208558088) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 136347495596056) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1117019159478976564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 1130493676490096662) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277119) (lf 909804095509102604) (lf 3277119) (lf 3277119))) (node (node (lf 10773348923200854310916) (lf 85767947452444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 105558888316992) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 1103478676869480486) (lf 61030076833839) (lf 61030076833839)) (node (lf 3391859) (lf 8191327227616722354196) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 9059893259) (lf 7969732112650693017622) (lf 155659)) (node (lf 15772000419) (lf 105564659515436) (lf 15772000419) (lf 15772000419)) (node (lf 15906480331) (lf 109956934828104) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 864793387331960843) (lf 828753601907441700) (lf 42334217805837)) (node (lf 11437512780695877238806) (lf 125358016593996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 1117015860944044118) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941693) (lf 1130534363252768862) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 15704342552) (lf 8560262136579375169606) (lf 85771907383428)) (node (lf 864796144299327646) (lf 1053936877918912556) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 17248821471) (lf 1130488178260787212) (lf 17248821471) (lf 17248821471)) (node (lf 3162395) (lf 1071957875511640072) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 10469408796) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1035927976699134006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 1130507970409906202) (lf 7047274569) (lf 7047274569)) (node (lf 3162443) (lf 7305586274501646270484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 125353386082328) (lf 972878684648833046) (lf 1597603)) (node (lf 15906250925) (lf 704564) (lf 15906250925) (lf 15906250925)) (node (lf 1695943) (lf 8486529204579442917448) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 134703731900490) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 1026932871938015243) (lf 909828290939273254) (lf 385035)) (node (lf 9076626847213796245654) (lf 15704342614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 1144040757645852762) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067233) (lf 7231790284410349322248) (lf 17249067233) (lf 17249067233))) (node (node (lf 100065692762246) (lf 139646432870424) (lf 100065692762246) (lf 100065692762246)) (node (lf 9445602264933595545776) (lf 102260219002932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749209) (lf 774704903854850076) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964745) (lf 8486529194683838267446) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 138001460477984) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 999880487445200916) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 12214255627) (lf 101165404782618) (lf 13221568645)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 123159128408264) (lf 9150593979034708475980) (lf 123159128408264) (lf 123159128408264)) (node (lf 16712130791) (lf 1103509464806129726) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 128649974726667) (lf 1044936280431722544) (lf 2214731785)) (node (lf 12819325107) (lf 139653278580836) (lf 12819325107) (lf 12819325107)) (node (lf 745549) (lf 1130484879457419272) (lf 745549) (lf 745549)) (node (lf 3547567) (lf 8559964864919107715080) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1117002666804314136) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 128649974677556) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1130512368053829652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506485) (lf 8191029985643268849676) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 837755298235498524) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 1026922976333479994) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 138001058660388) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 999900282278887444) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 837764092583575563) (lf 882802288551657504) (lf 1122313)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 5973385285) (lf 1144037459110920276) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302812360920) (lf 1103509465343000646) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 1026906483658555416) (lf 999906881764573252) (lf 12013707411)) (node (lf 35738356211743) (lf 837764094328520748) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 1103489669972656136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 7969732104954111623176) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 125351037157400) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 8633913996089433210934) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 134702523662358) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 7231916387398939181068) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 1053928081825890332) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1144019866924777536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485263) (lf 1103486373450989606) (lf 140203773485263) (lf 140203773485263)) (node (lf 3375481) (lf 828747003898052630) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 196619) (lf 7231871356900223533078) (lf 548883)) (node (lf 15704883362) (lf 11543461932) (lf 15704883362) (lf 15704883362)) (node (lf 13758931085) (lf 1035937872303784008) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 1026922976333217803) (lf 8560081973902582349860) (lf 95118293082253)) (node (lf 105015777091751) (lf 704596) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1144039658134208598) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640414) (lf 5534653800828964536328) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85771907383428) (lf 94563637493784) (lf 85771907383428) (lf 85771907383428)) (node (lf 1144019321196298398) (lf 1008900880974135340) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 8560172030501967134728) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 100061598629942) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032777) (lf 1130525562596212762) (lf 8121032777) (lf 8121032777)) (node (lf 3277139) (lf 828747003763834900) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 136348502523928) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 15906218125) (lf 15435874356) (lf 15906218125) (lf 15906218125)) (node (lf 14966972619) (lf 1008918473160163404) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 138003608961118) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 125351037141003) (lf 1071957877524906022) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 15435874394) (lf 12886417590) (lf 12886417590)) (node (lf 15034163400) (lf 9150612004428334268512) (lf 15034163400) (lf 15034163400)) (node (lf 17248821441) (lf 8559955857719852957704) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 1116992771199516696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901296) (lf 1008911876090232884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1603336999258325028) (lf 134700106776596) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440941) (lf 7305577262904345001996) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293661) (lf 900805692213329948) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 9371999931821271629878) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245347) (lf 134703730999328) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375461) (lf 828753600833699860) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 1106004) (lf 972862187813208090) (lf 11074183301)) (node (lf 4362477613) (lf 105565599039546) (lf 4362477613) (lf 4362477613)) (node (lf 123159128375440) (lf 128649974693972) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 1053965465221333003) (lf 7969885249331675054128) (lf 11879456909)) (node (lf 12953559227) (lf 136355146301546) (lf 12953559227) (lf 12953559227)) (node (lf 794653) (lf 134699301470216) (lf 794653) (lf 794653)) (node (lf 3227913) (lf 7453178234893030866952) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 1117004865827602456) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 123151745466420) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1130525562193559572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 7231817308207136849932) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 9371810766343270563868) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 9371999934020294885434) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960551) (lf 1103490771363348516) (lf 7449960551) (lf 7449960551)) (node (lf 3309935) (lf 7969849205141493235732) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205138888510980100) (lf 94564040146951) (lf 108863999754272) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 1144039658134208596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445854496202495295672) (lf 1103500669518282826) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 11543085080) (lf 972886383511928902) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 864785692092792876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862863) (lf 1130514566271811592) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 7969741112153366380552) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 123151745499160) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878649893058) (lf 8486367065097252634678) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805189808295) (lf 1130512368188047382) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567))) (node (node (lf 125355869642884) (lf 1008892084881113116) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206375243971) (lf 1026926274868363328) (lf 129206375243971) (lf 129206375243971)) (node (lf 139654017663182) (lf 1130512369261789222) (lf 139654017663182) (lf 139654017663182)) (node (lf 3473785) (lf 738672804677025814) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 102263641554968) (lf 828759098526138390) (lf 1204357)) (node (lf 1417261) (lf 128654404042796) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 109957203279944) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1103503966308384816) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 918844280247222283) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 135802102669463) (lf 15435874388) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1026943867054456922) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388959) (lf 7231754255613330292744) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 102258474123288) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028256) (lf 1035922479141044268) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772459235) (lf 1130507969470382092) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 8191327221019652587528) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 1144014369366655030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 134701180551200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359063) (lf 7969687075554907602964) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 8560172038198548529174) (lf 2483134469)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1144026463994544204) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 138004682702958) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 139646433132555) (lf 7969885243834116915238) (lf 1302663)) (node (lf 136352328261814) (lf 125359358771296) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087627) (lf 9150621013826612281444) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 6124994647185017716744) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 105558753935384) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 112155823800372) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132933) (lf 1130494775867523092) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 8559955859918876213260) (lf 3211569) (lf 3211569))) (node (node (lf 87046200935750735069642768) (lf 1144000075715215388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 119310502125765) (lf 8486367067296275890234) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943843) (lf 138003608223776) (lf 16040943843) (lf 16040943843)) (node (lf 3506533) (lf 7305703368091958116372) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 1106010) (lf 891813891624452122) (lf 73735)) (node (lf 105564995944592) (lf 125356808634426) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 125351037190228) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 1103512763743715396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1450129) (lf 1144042956669141003) (lf 882809992917844030) (lf 1450129)) (node (lf 12953559197) (lf 94564040212524) (lf 12953559197) (lf 12953559197)) (node (lf 12839366270349736509468) (lf 1103473177297993736) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3178765) (lf 792708304429383688) (lf 3178765) (lf 3178765))) (node (node (lf 86871888846994) (lf 123151745450008) (lf 86871888846994) (lf 86871888846994)) (node (lf 55531042054213) (lf 128649974726708) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726957799) (lf 1130488178931875862) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 101164465258508) (lf 3440955) (lf 3440955))) (node (node (lf 55528894275619) (lf 918820091930968092) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270217) (lf 918839883140268096) (lf 14564270217) (lf 14564270217)) (node (lf 8523735143) (lf 1130525563267301412) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 7453376399873705295892) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900799099506311300) (lf 9060384820) (lf 130854232637472) (lf 900799099506311300)) (node (lf 169328347856932) (lf 13422510152) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 1144050653250650196) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105595) (lf 1103509465611436106) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 13422362648) (lf 1044946176573243466) (lf 1220629)) (node (lf 140200686117051) (lf 900814489514475564) (lf 140200686117051) (lf 140200686117051)) (node (lf 139653010940062) (lf 1130525561388253192) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326229) (lf 7969786148149640167432) (lf 3326229) (lf 3326229))) (node (node (lf 86321998758028) (lf 139646433181720) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878448541828) (lf 900819987072614454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 1130525562327777302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 7969876222341210996748) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 1116978477548650524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128656552321218) (lf 9371954901322555981888) (lf 128656552321218) (lf 128656552321218)) (node (lf 24696963176) (lf 1103503965637296166) (lf 24696963176) (lf 24696963176)) (node (lf 3416479) (lf 855766396733489174) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 1044917583901622294) (lf 286725)) (node (lf 126455045701766) (lf 11543150636) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996941) (lf 918844280784126024) (lf 5167996941) (lf 5167996941)) (node (lf 974899) (lf 1130534359494672422) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 864791188308672523) (lf 999917870841004064) (lf 221195)) (node (lf 34638307581975) (lf 13690896460) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 139646433181782) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105533) (lf 1103512765085892696) (lf 2105533) (lf 2105533))) (node (node (lf 46732801155093) (lf 15033171992) (lf 8191237178713918963774) (lf 46732801155093)) (node (lf 140200551866551) (lf 1008900880974118956) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 1103463281961631756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 972878683709308936) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1144039658134208536) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 100061598613558) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1130494776270176282) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 6493929535256949604372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 9060384792) (lf 882806692101259286) (lf 1597575)) (node (lf 11879686309) (lf 12885426228) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 1053952271081750600) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 134703329247300) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 112155823800331) (lf 855785095410728998) (lf 385041)) (node (lf 7010591510958326464662) (lf 15033172054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1053967664244621402) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445881521099733975230) (lf 666607513789169672) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100615985488019) (lf 125351036878872) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557171377) (lf 9150620983040286703660) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1130525561656688652) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 666609712812425228) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 139648446742556) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 1116992771199811638) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 138000520839200) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 882786895388737556) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 1053928081825431563) (lf 8191327228716233981974) (lf 9463472261)) (node (lf 4228259887) (lf 12214517814) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 1053954470105006156) (lf 13758963857) (lf 13758963857)) (node (lf 7986798647) (lf 1130514569895690302) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 139647037456470) (lf 882806693846089776) (lf 1140957193)) (node (lf 172627285393434) (lf 126459138850916) (lf 172627285393434) (lf 172627285393434)) (node (lf 12765570287405265141786) (lf 1103458883646619656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326211) (lf 7453160220494521352200) (lf 3326211) (lf 3326211))) (node (node (lf 10330573015638421454868) (lf 109956800512024) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235326147) (lf 123151745450036) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1130507970007253012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 102260621869114) (lf 13490512009) (lf 13490512009)) (node (lf 15906726093) (lf 1103478676735262756) (lf 15906726093) (lf 15906726093)) (node (lf 3359083) (lf 891813891221798932) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 16643981323) (lf 101166210138144) (lf 1237127)) (node (lf 105564995944592) (lf 12885606464) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972369429) (lf 1026943867054456916) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956185305) (lf 1130522267014070342) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812127763) (lf 900805692213133336) (lf 891820490707484740) (lf 1812127763)) (node (lf 35738356244527) (lf 8264961094718503436332) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 138001058430984) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 1044909887320227848) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 139646433132568) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943859833552900) (lf 837769591886659638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 1103473178237517846) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309887) (lf 972854491231813644) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 1008892084881096732) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 105559156752448) (lf 50033081294923) (lf 50033081294923)) (node (lf 110621361574202983892762670) (lf 1130500274633703462) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3424627) (lf 8560262109091584475156) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 8191093041535610290198) (lf 286731)) (node (lf 15772115117) (lf 112161729380396) (lf 15772115117) (lf 15772115117)) (node (lf 13758980237) (lf 109957203263560) (lf 13758980237) (lf 13758980237)) (node (lf 1666396739890462770) (lf 1103489672657010736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 80999653353768227677749252) (lf 918836583665713163) (lf 828759099465662500) (lf 80999653353768227677749252)) (node (lf 105015777091763) (lf 126457528238156) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 1144037459110920278) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058959936815292) (lf 1103512766159634536) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85771907383428) (lf 17046683672) (lf 8781650096957661364312) (lf 85771907383428)) (node (lf 1144019871287689398) (lf 1116987273641623596) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17248821465) (lf 137998104789004) (lf 17248821465) (lf 17248821465)) (node (lf 3195163) (lf 7305766411889671651336) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 100066027552796) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 1053942375477051446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032805) (lf 1130511268944838682) (lf 8121032805) (lf 8121032805)) (node (lf 3195211) (lf 7969669061156398088212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 873787397950718084) (lf 125351036649483) (lf 999900282413105174) (lf 873787397950718084)) (node (lf 12684992677) (lf 737332) (lf 12684992677) (lf 12684992677)) (node (lf 1827023) (lf 9150611991234194735176) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 134704671424600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385055) (lf 1053954470104891403) (lf 972878685722574886) (lf 385055)) (node (lf 9076653869361651826838) (lf 16643981398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1117021358502264922) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249067201) (lf 7305577260705321746440) (lf 17249067201) (lf 17249067201))) (node (node (lf 100066162565254) (lf 100061195714584) (lf 100066162565254) (lf 100066162565254)) (node (lf 1153027620231151800) (lf 1008908577555300404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 1103464382010146836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 828743704692031500) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732825) (lf 819740897712701468) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 9371972910223507357750) (lf 57729259986953) (lf 57729259986953)) (node (lf 199018987479138) (lf 134703328296992) (lf 199018987479138) (lf 199018987479138)) (node (lf 3318163) (lf 1044916484389994516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 12482723851) (lf 855768595756744730) (lf 10000375941)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 1008919579920498832) (lf 6040502356) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712130743) (lf 1130531062570352702) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 136347495645195) (lf 7305793455477668479024) (lf 3288473609)) (node (lf 105015911276699) (lf 128658296356966) (lf 105015911276699) (lf 105015911276699)) (node (lf 745501) (lf 1103464381204840456) (lf 745501) (lf 745501)) (node (lf 3383707) (lf 693629111553441800) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 1144024264971190296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 136347495596084) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130514567077117972) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 8559964867118130970636) (lf 3522869) (lf 3522869))) (node (node (lf 1368227) (lf 837755298638151708) (lf 1368227) (lf 1368227)) (node (lf 14564270277) (lf 1035930175722438714) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 1103486373316771876) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 1044936278552674324) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13745036271621) (lf 918828887084204043) (lf 972874282441244704) (lf 13745036271621)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 1035953265466703956) (lf 5973385237) (lf 5973385237)) (node (lf 9445854497302812360888) (lf 1130531063107223622) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 1035913683047514136) (lf 1044942878038360132) (lf 14161191059)) (node (lf 69823350956087) (lf 837764094731173932) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1103490769484300296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 8560027915313891016712) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 128649974693912) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342661) (lf 864791189650931766) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941383) (lf 1130507970141470742) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 7453277316283856453644) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 1116978477548601372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1008911876090413120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 1130507971215212582) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 7231817313704694988822) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 94567060045848) (lf 7305658333195195957270) (lf 548899)) (node (lf 15704998060) (lf 123156845821996) (lf 15704998060) (lf 15704998060)) (node (lf 15906480269) (lf 1053952271081701448) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 1103492971191943216) (lf 2007251) (lf 2007251))) (node (node (lf 112710479126669) (lf 1053944574500093963) (lf 855785095276511268) (lf 112710479126669)) (node (lf 105015777091735) (lf 737364) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1144040757645852758) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 5682227753418909384712) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10470203524) (lf 94563771711512) (lf 10470203524) (lf 10470203524)) (node (lf 1581121) (lf 1116987273641639980) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1103478675124649996) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 7969885227341442498568) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 10469670940) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1008906378532274230) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 1103509462390210586) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473749) (lf 7010456383720266088468) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 97318390243469) (lf 15704342580) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1026932871938080844) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 134705745166440) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 126452897726548) (lf 7305793449980110340134) (lf 1187975)) (node (lf 136352328261814) (lf 15704342618) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644833497) (lf 9371972933313251541088) (lf 16644833497) (lf 16644833497)) (node (lf 3162371) (lf 5682272789415183171592) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 102260219002904) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 109956800512052) (lf 1597507) (lf 1597507)) (node (lf 1603338648727093284) (lf 137998641659924) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457325) (lf 7453151215494289850380) (lf 3457325) (lf 3457325))) (node (node (lf 35736342700049) (lf 1026906483658752028) (lf 35736342700049) (lf 35736342700049)) (node (lf 57730333745161) (lf 7527136375461634375738) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 138002265882656) (lf 16040960235) (lf 16040960235)) (node (lf 3391845) (lf 7305658332095684329492) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 688139) (lf 828753601236353050) (lf 13221666949)) (node (lf 4362477585) (lf 112162668904506) (lf 4362477585) (lf 4362477585)) (node (lf 123158994157712) (lf 136347495612500) (lf 123158994157712) (lf 123158994157712)) (node (lf 2039929) (lf 1103500669115629636) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 1053967664244621323) (lf 8560181059691454447664) (lf 1187981)) (node (lf 12685107373) (lf 139653681234026) (lf 12685107373) (lf 12685107373)) (node (lf 696397) (lf 137997836353544) (lf 696397) (lf 696397)) (node (lf 3260681) (lf 7969687068957837836296) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 1144026463994478616) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530236715075) (lf 123151745499188) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777123) (lf 1103509461987557396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522871) (lf 7305604284502109274124) (lf 3522871) (lf 3522871))) (node (node (lf 1859747) (lf 900805693018800156) (lf 1859747) (lf 1859747)) (node (lf 119310502109321) (lf 900825484228100160) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523735147) (lf 1103492970386636836) (lf 8523735147) (lf 8523735147)) (node (lf 3375473) (lf 7969876226739257507860) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205143287027277830) (lf 94564040146955) (lf 118759604551712) (lf 9740205143287027277830)) (node (lf 12550824099) (lf 112163608428616) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1117019159478976596) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 1130522267282505802) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 426008) (lf 999907981276201030) (lf 12013756563)) (node (lf 96114251527134608588390430) (lf 864785692495446060) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 1103500665089097736) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 125351037190168) (lf 103914386186389) (lf 103914386186389)) (node (lf 918844288368394372) (lf 8633941017687197483062) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 1130514567211335702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 1044936278015803404) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 1144000075715493916) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 1053947873035239488) (lf 113263389532354) (lf 113263389532354)) (node (lf 139654017630414) (lf 1130514568285077542) (lf 139654017630414) (lf 139654017630414)) (node (lf 3539321) (lf 747680004065984534) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 102258473893899) (lf 7231916392896497319958) (lf 1335429)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1008916274136924232) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 774704907479523460) (lf 109956800512007) (lf 7969876235535350530084) (lf 774704907479523460)) (node (lf 105015642841255) (lf 15704342612) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1035951066443415642) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388927) (lf 7305541231908302716936) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 109955995041816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 1053936877918961708) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 1103490769752735756) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 8560262102494514708488) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 1008906378532306998) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899593) (lf 137999715434528) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408215) (lf 8191048004439824875540) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 85770967351324) (lf 7453376400973216923670) (lf 4630618117)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214409) (lf 112156226535500) (lf 13893214409) (lf 13893214409)) (node (lf 8523800679) (lf 1103489673596534846) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 9060434006) (lf 8560181054193896308774) (lf 1695879)) (node (lf 16644571321) (lf 126458870415456) (lf 16644571321) (lf 16644571321)) (node (lf 6376087579) (lf 9372063007504822370404) (lf 6376087579) (lf 6376087579)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 105558888153112) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 112156226453556) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1103478675661520916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 7527091322972686172188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128106595147973) (lf 8633941019886220738618) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 134705744511008) (lf 16040943819) (lf 16040943819)) (node (lf 3539301) (lf 7969786154746709934100) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 15033491552) (lf 1044936278955327514) (lf 188423)) (node (lf 12886352044) (lf 128655343566906) (lf 12886352044) (lf 12886352044)) (node (lf 5839151171) (lf 126450683035732) (lf 5839151171) (lf 5839151171)) (node (lf 206716307046488) (lf 1130534361507938372) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 10469212184) (lf 891817192172601406) (lf 1204243)) (node (lf 12684992669) (lf 1008900880973856812) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 101164196823048) (lf 3195149) (lf 3195149))) (node (node (lf 102265185861787) (lf 125351037141016) (lf 102265185861787) (lf 102265185861787)) (node (lf 55531042086981) (lf 136347495645236) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 134700240994326) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 855760899175350284) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 8412634117704157593628) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012041) (lf 8412634137495366893632) (lf 15638012041) (lf 15638012041)) (node (lf 7449927759) (lf 1103509463061299236) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 7969885233938512265236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109960357789828) (lf 5637570571) (lf 891820483057057824) (lf 109960357789828)) (node (lf 169328347856916) (lf 123158724870216) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470535) (lf 123151745499222) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056429) (lf 1103512764146368586) (lf 2056429) (lf 2056429))) (node (node (lf 29138736029715) (lf 13690830872) (lf 999917876880851032) (lf 29138736029715)) (node (lf 106115691372703) (lf 918828887621337132) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621381278) (lf 1103509461182251016) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162391) (lf 855785093397463048) (lf 3162391) (lf 3162391))) (node (node (lf 103364630364308) (lf 1117015860944044056) (lf 103364630364308) (lf 103364630364308)) (node (lf 1026932878649892996) (lf 918834385179476022) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 1103509462121775126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 7969885229540465754124) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912193109417990) (lf 1144000075715526684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128656686538946) (lf 9371972915721065496640) (lf 128656686538946) (lf 128656686538946)) (node (lf 202317522337840) (lf 1130525563401519142) (lf 202317522337840) (lf 202317522337840)) (node (lf 3359103) (lf 882787994900365334) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 7231862349700968775702) (lf 548869)) (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 918844281186779208) (lf 5167947789) (lf 5167947789)) (node (lf 811091) (lf 134702523875376) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 100061329932299) (lf 1044953867785797664) (lf 614411)) (node (lf 11437512784544503578662) (lf 13690945612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 1026943867054456918) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 1130534362850115672) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 15301640216) (lf 7969885257028256448574) (lf 46732801187861)) (node (lf 140200551866527) (lf 1026915279752036396) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510288929) (lf 1130484879725854732) (lf 6510288929) (lf 6510288929)) (node (lf 3326231) (lf 999900281473581064) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 1144040757645852696) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1008906378532257846) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1130500273828397082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 828744804740546580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 5637341195) (lf 891813891356016662) (lf 1335443)) (node (lf 12685025453) (lf 13690830900) (lf 12685025453) (lf 12685025453)) (node (lf 7449862223) (lf 1144024264971337800) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 134703463465030) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 112159246434380) (lf 882806693175001126) (lf 647185)) (node (lf 9076653869361651925158) (lf 15301640278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1144039658134208602) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099197104318) (lf 6124985639985762959368) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 100061195714612) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442819) (lf 1103509461450686476) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 774704901304713244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 1144014369366687798) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080077512) (lf 16443179040) (lf 136355080077512) (lf 136355080077512)) (node (lf 3178845) (lf 891794094777696276) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 8560262110191096102934) (lf 10000343173)) (node (lf 7449485359) (lf 12214550582) (lf 7449485359) (lf 7449485359)) (node (lf 15101173905) (lf 1117004865827717196) (lf 15101173905) (lf 15101173905)) (node (lf 7986667575) (lf 1130522266477199422) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 139646433148939) (lf 891813893100847152) (lf 2214731789)) (node (lf 105016045559963) (lf 128658162139236) (lf 105016045559963) (lf 105016045559963)) (node (lf 794715) (lf 1130480481410842632) (lf 794715) (lf 794715)) (node (lf 3449251) (lf 7969669054559328321544) (lf 3449251) (lf 3449251))) (node (node (lf 10330573011789929414664) (lf 109956934729752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624729795) (lf 125351037141044) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041038983332) (lf 1103489670777962516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 7453160222693544607756) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 8633895967397272535068) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 1026922976333430842) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726061) (lf 1130500274499485732) (lf 15906726061) (lf 15906726061)) (node (lf 3391851) (lf 909828289731313684) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 17046683659) (lf 882796790993436704) (lf 1368199)) (node (lf 3691421747) (lf 12885639232) (lf 3691421747) (lf 3691421747)) (node (lf 5704933445) (lf 1053965465221333076) (lf 5704933445) (lf 5704933445)) (node (lf 141303956185273) (lf 1103503967784779846) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 918820090991050776) (lf 909834889216999492) (lf 10134659219)) (node (lf 69823350956091) (lf 8633895976193365557292) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1103486371437723656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 7231862342004387381256) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 6040502296) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 837769592289312822) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1130494776001740822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3350935) (lf 8560027917512914272268) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 1026906483659014172) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1053947873035190336) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485287) (lf 134702523793446) (lf 140203773485287) (lf 140203773485287)) (node (lf 3473779) (lf 8560289130689348747284) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 85763786211339) (lf 8560027923010472411158) (lf 548875)) (node (lf 15772115107) (lf 11543412780) (lf 15772115107) (lf 15772115107)) (node (lf 112713566560397) (lf 1008916274136907848) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 1130511270421233712) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 102260219002891) (lf 7231916400593078714404) (lf 81000833945388945089052676)) (node (lf 101717107957927) (lf 128656551526476) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1035953265466703958) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1130534363923857512) (lf 2089087) (lf 2089087))) (node (node (lf 10470203538) (lf 94561490010136) (lf 8781695136252470034526) (lf 10470203538)) (node (lf 1144019871287689374) (lf 1144008871808499756) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140752589668568) (lf 1103472078054785036) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244315) (lf 7969849198544423469064) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1116992771199762486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047258185) (lf 1130512368456482842) (lf 7047258185) (lf 7047258185)) (node (lf 3260747) (lf 8191029990041315360788) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 1044936278686892054) (lf 1089541)) (node (lf 11611185293) (lf 15033172020) (lf 11611185293) (lf 11611185293)) (node (lf 1958095) (lf 9150620998433449492552) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 138003206307928) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 9060401236) (lf 999900283486847014) (lf 647199)) (node (lf 9076653868811560468630) (lf 15033172058) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 1144042956669141082) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 7969660047360073564168) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 100061329932312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151792) (lf 105558753935412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1603338648727339076) (lf 1130485979774369812) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375405) (lf 7010429357724455305228) (lf 3375405) (lf 3375405))) (node (node (lf 53328528777241) (lf 837755296490618908) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745221) (lf 8634112154473037873206) (lf 57730333745221) (lf 57730333745221)) (node (lf 199018987479114) (lf 134703462531104) (lf 199018987479114) (lf 199018987479114)) (node (lf 3342687) (lf 828752501322055700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 882790193923620890) (lf 11074117765)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 113263389507728) (lf 123151745466452) (lf 113263389507728) (lf 113263389507728)) (node (lf 17114783975) (lf 1130534361105285182) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 139647037456474) (lf 7969876242132420296752) (lf 3288604689)) (node (lf 12819325083) (lf 136354877866086) (lf 12819325083) (lf 12819325083)) (node (lf 794709) (lf 1130485978969063432) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 112155823800344) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 139646433132596) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1103500665894404116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 828747003226963980) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 864776895999770652) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1144016568389943354) (lf 15638012101) (lf 15638012101)) (node (lf 1067481769849749676) (lf 1130507971080994852) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3260783) (lf 1071957876316946452) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9739988966106397196292) (lf 94563637493771) (lf 104465953177632) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 128655746220096) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1053967664244621396) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 1103512763877933126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 1116978477548142616) (lf 1071964475802632260) (lf 10403111059)) (node (lf 34638576148527) (lf 8633913990591875072044) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424395685918) (lf 1130512367248523272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 136347495612440) (lf 2214830101) (lf 2214830101)) (node (lf 125907571875973) (lf 864791190053584950) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1103489670912180246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473729) (lf 882806691430170636) (lf 3473729) (lf 3473729))) (node (node (lf 125355399856260) (lf 1144000075715477532) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1116998268757917760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 139654017663206) (lf 1103489671985922086) (lf 139654017663206) (lf 139654017663206)) (node (lf 3424633) (lf 7305604289999667413014) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560952975371) (lf 7969741119849947774998) (lf 77978150488493595035746308)) (node (lf 128655344107682) (lf 125355869110316) (lf 128655344107682) (lf 128655344107682)) (node (lf 130305886822541) (lf 1117002666804412488) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 105562176667712) (lf 999900283352629284) (lf 95118293049477)) (node (lf 101717107859607) (lf 15033172052) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 1117021358502264918) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563509310) (lf 630578716770140168) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 1116987273641295896) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 1008900880974168108) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 1130500272888872972) (lf 7181459523) (lf 7181459523)) (node (lf 3178785) (lf 8191246156226359771144) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 10469687324) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 1026920777310191670) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835916005) (lf 1130531060154433562) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 7231817312605183361044) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 85770967089180) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 130304007577765) (lf 16643981364) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1053954470104957004) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 138004280049768) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 128649974677515) (lf 7969876236634862157862) (lf 1302673)) (node (lf 136352328261814) (lf 16643981402) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776136) (lf 9371981940512506298464) (lf 16644776136) (lf 16644776136)) (node (lf 3187075) (lf 675614713043927048) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 102260353220632) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 109956934729780) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 1103472078591655956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522861) (lf 7969660049559096819724) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293657) (lf 1035913683047710748) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532535098123534344) (lf 864793388674187322) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 134704670638112) (lf 15906726091) (lf 15906726091)) (node (lf 3424613) (lf 7969741118750436147220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 1106006) (lf 855785094605422618) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 12482936890) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 139646433149012) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264484952) (lf 1130525565414785092) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 8560262124484747264048) (lf 11879456905)) (node (lf 12685107357) (lf 139654620758136) (lf 12685107357) (lf 12685107357)) (node (lf 696349) (lf 1103472077786349576) (lf 696349) (lf 696349)) (node (lf 3293449) (lf 738665108095631368) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 5772050456) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 125351037190196) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 1130531059751780372) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 7453178237092054122508) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 900805693421453340) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 900825484630753344) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 1103500666968145956) (lf 7449960527) (lf 7449960527)) (node (lf 3408241) (lf 8191237155624174780436) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79174032212100) (lf 1026915279751708683) (lf 122058139484192) (lf 79174032212100)) (node (lf 12550824083) (lf 13422461000) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1117021358502264916) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 1103503968053215306) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 12482723864) (lf 1044943977549987910) (lf 14161240211)) (node (lf 106115691405495) (lf 900814489111822380) (lf 106115691405495) (lf 106115691405495)) (node (lf 139653010940110) (lf 1130522262853320712) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227925) (lf 7231916385199915925512) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 128649974726680) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 9371810780636921724982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 1103500666028621846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 7453340366678639755276) (lf 3195205) (lf 3195205))) (node (node (lf 56628540203047) (lf 1008892084881145884) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576194228418) (lf 1116998268757950528) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1144045712696983758) (lf 1103500667102363686) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3187075) (lf 792716001010778134) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 105557411430411) (lf 7305703369191469744150) (lf 1597573)) (node (lf 164929965760548) (lf 139649520484396) (lf 164929965760548) (lf 164929965760548)) (node (lf 6375989323) (lf 1053952271081717832) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 1103509463866605616) (lf 2023603) (lf 2023603))) (node (node (lf 918820095555379332) (lf 109960223162440) (lf 7969885242734605287460) (lf 918820095555379332)) (node (lf 105015642841239) (lf 16643981396) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 1053965465221333082) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773386943) (lf 7969624018563054534664) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 5637570584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691421881) (lf 1116987273641672748) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 1130512367516958732) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 8560289124092278980616) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1026920777310224438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425608) (lf 134701314785312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490135) (lf 792714901499150356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 85767544340491) (lf 7969885235038023893014) (lf 2483200005)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190349) (lf 1117004865827684428) (lf 15101190349) (lf 15101190349)) (node (lf 8523800663) (lf 1130511271360757822) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 125353386082390) (lf 8560262118987189125158) (lf 1695903)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 6107586635) (lf 9150639029324633423974) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 828744803935240200) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233365) (lf 1008911876090232856) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 1144026463994478644) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1130500273425743892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260721) (lf 675616912067182604) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919787536) (lf 819740899725983772) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 110514274869385) (lf 9371810782835944980538) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772442827) (lf 138004682096672) (lf 15772442827) (lf 15772442827)) (node (lf 3359079) (lf 8560081965106489327636) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 15436144742) (lf 8191327230915257237530) (lf 319495)) (node (lf 11879678096) (lf 136351925076026) (lf 11879678096) (lf 11879678096)) (node (lf 5839151123) (lf 128649974726740) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456473) (lf 1103492972668338246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 774704900767711256) (lf 972881985465417790) (lf 1543675923)) (node (lf 864795044787617948) (lf 1144008871808237612) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034775) (lf 1103478674856214536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 882780298318970888) (lf 3244301) (lf 3244301))) (node (node (lf 102265051635858) (lf 126450682986520) (lf 102265051635858) (lf 102265051635858)) (node (lf 97926090784102505085681668) (lf 139646433181748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 137998775877654) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 882782497342226444) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275589) (lf 9150503880653881835548) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107668906121) (lf 9150503900445091135552) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324327) (lf 1103512761596231716) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539313) (lf 8191246162823429537812) (lf 3539313) (lf 3539313)))) (node (node (node (lf 109960827576454) (lf 9060401204) (lf 999906875724562464) (lf 109960827576454)) (node (lf 1387137825643986964) (lf 125357748158536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 125351037190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056381) (lf 1130534361910591562) (lf 2056381) (lf 2056381))) (node (node (lf 29139004465171) (lf 688152) (lf 1044953873154637912) (lf 29139004465171)) (node (lf 140200686117047) (lf 918828888023990316) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621381278) (lf 1130531058946473992) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 882806691161735176) (lf 3211543) (lf 3211543))) (node (node (lf 103364630364300) (lf 1144037459110920216) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 918834385582129206) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1130534358420930582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 675621310113693716) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8634112159970596012096) (lf 1679437) (lf 1679437)) (node (lf 24696963120) (lf 1103509463195516966) (lf 24696963120) (lf 24696963120)) (node (lf 3383707) (lf 891795194289324054) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d46c0816b043a262292fc1a124bb0a54096525b8e3649663f486d2825b019409652558cee33cc8ba8ceea48b017c92252018cf219d490081a1052a0c4a900d1f31ace07cc92a82470cf219dc10a821923ea00740118027038e36848f28dc303123614042920119ba17e4068807b07ba380292bc1370371495633b8421084a494e6fa91751be5494602e80b32416048a926c0dd01ca4932927c27b03a20b0a736c54d0aa239b2926d1e51b09492e05f83129a3f19dc8ba83f9081a347a924c0cf019a33525ffc6770cea2ffc2ed8c02a48f468432c5245806601ba3a2c74504f539866fa85511cc1490e3fc86dca48319dc6c28d910aa245d46c7523fa23a1eca8eac60d23aa1eca91ec5d3195d48ee027809ca41348243935239886e488a91bc18702ce02cc04792358dce1fdc36d5229808a0272902c67f008a011c0c04723885248a2361c421084a398235bc7230e561adc36186cf0f0a4812919c6eb01651af605986e70dd61adc35e86cf0f0248169028072a4631fa43c0522f8e561eb43c2522d80be01846f9522b83820862914c67723a1489e33f867b0cf219d4312861905560ccc1865225867a11fc1c852238cea1402910c0270431487e33b8421084a487670b91751c25486e8ba8e68a43347d48e252178e02047290ac06f000604728a9c04922a51cee04682570dba1fe439d5213808e01da908c4290181483e90580b2a40f481c059520d8fd21c02905c70124131fa437552078dda459c08e47418d861d02902c0070715480e3fb86fca403017401a80cb026e47fe03791bb816646ec36751fb80ce0a4c10147118fa21c428f9c6790cee47020f9c6790cee07cc8e0c1cd043107ce0f991c0a2e70a0c18a9172a38347048e291f30452388a8f9d1fb1bc238140e191c5043619e433b8219004e47946cc808523e647f40678dbea3e719e433b8219004647cc20d91b70182069474551fd8486017c33c8675016646f437583150d7a0c34393828303f147ee8e0822f2389476e8ed8722a3f3063c08e517384ae45cc0fc51f78fee1c8a8e9c7f90e19470669591c523ea36fc06391c10106086c33c86770cea089410c8de1004e00ac01d91e51b32059c04686db0d6e1c2c8e9830f017e06940d083fd1d1635fc73f80e50986053a8e9d1c523a647d633f867d23e319e433b91f0a3e7471433f867d0cf219dc33a80b7061e096406a91f1848247be0e38218a3db10cc280477d8fee1df23c7c7110fa21e3a8f5c717037546c633f867b0cf219d48d851e98cf205728dac6250c32019403382ab2369479e0688076a3cb06748ca51e381ce049a72ec0cf2382017c0dc87170e361adc35e86e70e461b4c05981fb00ea01bc2a48385006e39c489e8e5ca3c31c0c3e88728a3bf047403791dd8dfa476e3fb86cea3b31c648ebc7f90de947563ff87e0a3a70c8471d51d1881a0fe28e7c6c30e551f1e3fd87c6a39b0a5409351cb81a6097a8e4c72b01661b0c37751c78cf246fa8e2c6790cee08520f9d1c11b7d07ae0f5801d03e5470e1ea807ca383061433c8187031236646bf91bf81de05828dec25701661ce48ddc7f70dcd46e6026809ca36f19dc211841f1ce245d473f51b58cf219d405d8312a36702dc18947db80ce0714101407d80c601f2364c6c90fb546c606b8333061d184633e86210c2201240258544a35f18d434a91ada23e195a8d5c069067e0e6a8d4c01f005607a28d3c04b2271465633c8160a24310dc28047558c6a4482365c6cb0ea907468ca8756839f073c0e8862ca30f0b6c8c351a58c6a1a5a8c7d18f0ead468e13e91a18fda467e3fd87448d8f1fbc363876d06314676326862f0d620ac43374769839600b2366c6cd0ed1466e3208696a3331da43a7c7ff0e9d1d1e3a3831b0d8e1db28cbc7fd232b1ffc3a1519382320a223f2c7e50c19464633a86490d45463e3ff87eaa31b1b1c3a982888f371ffc3cd518b8cf20b4413a8212a3131fc43a34529804e00a42945187812a05fa8c2c6210c2644c28c1c255036a0c7222ac6930bf61ff43ff87d48897112c05c8454a3031aa4336517f8c820bb4143517d803600a41ba4f7b9ef60874867517b838e084a8bcc06322ef035c03b5141868e45028bac431068e0ff2339c6af0ce545ce39187f70e7145c605b80b909f145be33a86ad22db0b64346516b80d20e5a8b4c78322cf1f4438151658732155c2b0862c839707240e5862ca2c701a42188396a2c310cc1fe515f80d219ac325839e80f30f6c03c515d887603028adc0ed08c545663258670a2af00a4089515580c601da8a9c06307ba01ea8a8c4af0ce5453e3178672a29b18bc324866ea29710b42294bd38cea19dc33c8bd2a293169c2d1864b0cde19ec316514780c6035c03d514580c60f5c03d51438c92193c2cf514188620fd2285c50b0d1944fe67984c319f544de1a09136a27b10ac27dc06907720cfc1cc44f789f602fc27b513b80c610ac1e28398a273018c06c83d100f144de204842907e944d621583c5072d44ce16e868ca2630b6c346512f839a0842896c6590a6244ae3f687b58ff61ed2894c5cd0d19449e2b88208a24b110422480c0a24718d42bd857f0b021744890c6590d2a447e3f5911d8ffe1ff288dc0f702b5446631d865aa22f175c2ec80b2a22b094c300511384da0b8c1604209839a0822888c253043d) (ReplayFast.packedGroup 6 0x35b46bd80cb049249ac44292f701661bac3f48727260522168e3819d1a1a35b41248d5f019602ac312861903ea0abc02d867f0cf60cbc6b48317110a4bea686c06b2512343406592491b493436055819f238e061405f805b0cf234bc12491df255e04dc69a8dbb250e03a4686815f0106058c981872b0f5a4aea981c6770cf24c0a8efc05b242a1eb439581f9002200148ef52898156067c0c2805b0cee19e4697824926024a246dd8137242a1eb43959303a45607e290ac05b0dae1c1490a53018196031497fd2e51a194a2669782490156061405f805b0cea19dc94487d10dda1ca40fc81fd001a152405985f72573109c8db52899a5e02ac8e3819d0c4a18640fa82af0cea4a2494592b914a1482690481fca57302fc33a867725714a2605591c7033a189430c81f5055e291a697c0ab238e0674312861903ea0abc0cf818500b619d433c92891b563924065813700de1b3c36986d50fee1fa43e886fd0e364a2c08e8121174e03742718d2ea5fb19d433c8ba705ce2d9a945c71d0e06061402d8679026e047409080dd09be34be0af81630375222e34882f48ec71f443b140ab815606748e3805b0cfe19d433d86791abe35b406582491a5e0cbc945831725f6222c1788898a5f7471c6af819d1ada0c5c0cf8d7b24d6061497cd2fd237934be8e3819f1af649ac0ce8d6d0492357c065818500b619e497b80b30dce1fdc36d92f91a1200c497d92af1a5e03a40af8163011a4bf610d91c4a5f7471c97c8d090062067c6bd926b033a35b41248d5f0196061402d92f723fd4be68e3819f1af649ac0ce8d6d0492357c065818500b64bdc05986e70fee1b3c9438d2f006604f403752f781064bd69728d08a4d719dc20f84231aea45d46b940ab833a016c33b8679050a4a246d580cb026e01bc36786d10fee1fe437386fd0dba49ac05582431c16471497282190436346c013808d02c6057a935c19d1b5604dc065819f1c92061402d867724d6351406f811f08fe390c8ba8e45010e107c059526b833a36ac065819f1c92061405f805b0cf24a1c0748d1b02be020c0b180b3083e108c9358e44a517382c1428d68a3df19d433c928a9b8f19dc33c91ef1b8d4bce07392eea5ab071c96a52f180ca04aa977c065034604a2976c10302022caa3bcc7e90ef14bae07391cca5d30cbc15e47878ece1e1a973c32104c54b9633b867904520852971c0e702214b868d0928ca46b48d405952df809e08bc96ec1c703d14b6e37480b2a5b3032c6d052d781c2037c6c291c71acd4b5633b8679044a085a957c133255d4b4e92d81b8a5a30a4c1974db9838a47ea6bccdb91af14b3e0299272a59b016c06292cc9b3b032c0628da51b3a48ec68652cd811a01c4965d2590dbd4b26072811ca58f137c65a52c58cea19e40ce830e8e8b1fec3a252c3a32a4b060748182a57f0b9c18c52bd995e132463c52bb8dde1b8c059841f084649ac6da52b98d224ade2f98dbea56b20043acc7fb0eb14ace02d80cb031206e408e92b1a41a1c6a957c13d1abd4ab605b8262a557300c13491a2a2ef018c0239176a53b034c94e52a980d210ac953c33f072d4a960298110a477034c11a923aa5471fbc3b6524f85ce493a950c7f518054a7e28184f6a53b08d412f529b803601140c1815ea5331f443764db99b72357c0a18cce9b7304ec09c8cd49af335e46dc813719ed4a5e33482b8a52b02dc05d9212a5270194073812aa52317cc6bf52838cea19e4190830c980718d432c47a58ff61e925e9c3c3089d1fbe3f887ee977b2f4c4854aab8dde02ca537cd8b238e35b252ec6770cf2297433a8ad50cfe19ec55582e105ce0bc45378a4f065a0ac45698a35121618d41348bbd04fa1d343b987f50cb62f4e2528a9c977b19dc48581051539201e8e38d888f3f1e7c3d88806955719dc33c8a5d156a19d456a8aab0c7e139434b88010ff61d649414bb3826209f25b5c26904f91d5e18a86770cf21d5c5b58bd296eb19dc33c8bbd0eaf19d433b875705c60bc460147578cea19dc5d982e716e91b3618c86cd0ead2dae1768b6aa51f18fc2718696a51b09a413d528b833a0c4a8e3c19b238d4a1e33c9286a51319e401880331a363514943c0e902e6057a942c26d05e20b0a941c2c304d228d2940c6750cee469621785f28ffb1ffc3fe91a4a4ff1bd43fc86d0a36302dc8d8513fa27e334293ec43b0be549ee21780c0a4f3498c18952538846107c929522981a248a293bc6750cee17ca93ac0e923c949ce0e281e8a4e302dc8dc51cd80ca06848e65263817e17ca927c269249d204e1278812a4c31fd432c4813902649840229218a4c3204c92ac06324c547f621483fca3eb018c06c83c500fd204e93081f32402497c40991f50842109492a51f583e6480492f92611026033c33c8677042a086410d8027038247948fe808519a1204e06786790cee085410c91f50046009c01591e524e249b40428813026e356a938c6770836108421383fd1cf203540d280c0a4df19dc8ba8d1f1ae600c409b806ea4c348040f991f30cee19d4310861924c249249378db522ea15fc6d88551159a1754568526f810e1084936c6790cee085410c821b038247f2935c67707f2347c1ff92698062023a933c7e90e4d4996099811ca4c3018c930926381b201da930c67f00360114024804723ca47d4686817f1b3a)) (q (ReplayFast.packedGroup 6 0x15245ff406d85d21c4c6dd86dd0156360403680ab1b0202140c280bf0cea19dc6d483211b4a033495b8da5084e49b2389c1a51b551b061cc83a100e50e5e3fd87e30c1901b636e82e9017e19d433b8679061a0a0c036824b256d01b602d80e51a2e36d4261841f010a045c0c280bf017601ac981872b0f5a1bbc36087050e2602cc9648123029e49240368d7908fe058c6d88d9d0782070c1cb8335002d345e05f86770cf2344e1fe8bcf8056086249cc2e714751c0e1428249022e061402d806b127235e496487030fa21ca498149398cea4a7a39ec3c108a51b761748da08bbb19d433c92fd05c60bb45e742ef8cea19e45b78bf905e22ee2174c2e905de177436e873d05064a0c6f4473d8dba0ba417785dd249a02ac6c281372566059c37ed2e51a251b7617782e90bba045c05f86750cee379491385f324011ad619f83748bbb04dc065805b0d6a354c36e871b0e3a1fa43e886d30e4e1bb439f806f026e371c0188005000200bc0658185017e016c33a8677048624e405981fb02c617742f98e5c8dbb1ad409b80cb030a016c0dc81630dba1bf438187f70fa21b3c39c86ed0e5201bc0178001000a00c401b873d1273061405f80b70cea19dc1218257016607ec10d85dd013a17cc695473d816e345c9538e0e8dbb061406581370372058c0df8d530d6a069405580b700b638bc07281671272047c39e86dd0fd234946ed86d3009e027c03780370826395a717cd831b261b7408f80dd01be34c46c4c0530215354e33c86b5026e032c055818500b619dc68c86cf0da61fdc3f486fd0e361cf40df81b91272361c12182570436085249cc163034a0614072816502ce047c36e8e1d1a4a354c1218257043649c236ec67509be138c55c46b58dba0a0c0d28137019602ac0c280bf0176016c9418d891c66021407292d51b9600d40e18d190d9e1fdc35a86fd002e047c19a847f08ee38a471783c1072d1b760558185250e24e46c38d8906421b7249cc185250e04dc065805b01ca4b2495986fd02c6059c3fb86dd0d9e34646e383211271346602d928a9273346491d8dca85df0ba409b80cb0156061402d82ef12724a1c9448d8b1c16039496492b30dfa058c0b387f71c8e346c3678071247600d46e752899272061409b82ef019609248ef4e3f8baa2ec249cc2ef01560ba409b80cb1b0a37b40728e3f25664a2468942ef822e02ac0d382e9026e032c49c8d851bda38fc68982ef2513058c0b28d3b251249c2957c0bf24ed4a2610d805b25ca08bc6f28dc3048a00d412b806f0e1b496439e42ef9c7e344c0558d8505d204dc06581850cee19e40dc870d0e3a0bbc3e8873f042a4b9410d82571bc938fe0558d85010a0ba409b80cb030a19dc33c816703721c743e886e1042a086c018808c8e1b0394042870d029924e6055867f0cf624e40bf928925ca0cba49cc2851c7d0ba633a8679062a0ba4141830d12720a149448e3fa4d2391c0558d8b01ca021408b81a7026e032c05f805b0cea19dc71f80710d9e1fdc35a8017066a0ff427b8e450a064aba71fc0b7005e00c401b8d1b254e38fa957c0ab1b160214065818500b601c436786d30fee1fa435a871b002e06ec19c92af1c7d49a633b86792455391e08b80ab034e19d41d092691c7e0ec4723929f8a1213da934c0ab1b1603940428117034e04dc0658185017e02dc02d929f023e1bf43fb86db0e2e4abc0dd8503089a0ffc20992691a354abe05b816502ce351468d804d254f104c04f529f817e02ec33a84f70a12391c23d92a71c854a2605586790cea0a0c18682851b16039408b81a7026e032c0c280bf0176016c0b1929f03761c6c3f486d30e024a2408f83a109ee1424723847b0762390c9538e3ea53f02ac33c867505060c3408b929f034d4a2609b80cb00eb016c03a470d8cea1c343fc8719253e06ea49cc3150cf219d41748283061a04dc6f682e305da24e2174c315026e032c055818500b60ba436e8d8525921bf43fb86cf2512370c945c03500dd4a2606580b700b601bc01780311a2608bc04e4d2f806234ba36ec0ab030a02dc94386dd04c6361a36ec185250e1b7409b80cb00b64b2437e87f70d9e4ab468b803100dd4a1e09b80cb0486477a697c1670119343696a8de085d30ba433f80ab02fe1b7602d8137030a1b7496486fd0fee1b3c09b80cb030a016c8ef806f048600d49728dc68dbb04dc06580ab030a477c12192e51b0d0ba633f80ab02fe058c09b80cb022e061402d8d85010a039496487030e021f443f486ed0e1e05340a782e90e4637d2174c085030a189430c84c31bfa06941578ded0eae0b941f480b28157061405f86250c3219dc33c91c7033a067c0558d0d05d247cc15792d91bda37f46d09253238a086410d80270056057c1fe81631bea021c36e831725fa379494592e50fa2344c370808c8dbb04dc92992d903724acc38e92d70fa234ec3709287011a344a174c0ab033e0ba48f98dfc85d33434055819d030a02fc02d86770cf247cc96c8ded1b4204dc6979253238a086410d80270056057c1fe81631bea021c17487f90dba023468992e51bca0c5c12291bc85d31ba438c80b305d206e2929c0310066344c9438d3a9a6b016c01b83b300e134be33b92529a1b02ac8e391f31acd22160c280b70d220bd418a82628157067c0ce91c7030a016c0558d0d1abe) (q (ReplayFast.packedGroup 6 0x1b760938ded097a188430c86750cee10ac21791171c85049e25e806d0cea049c20d85010db91c8e20d867500da13f425e81490cfe19dc2c383f90e4644dc284844302fe394c4fe8e650762275a36ec677119e4ae4745842508421b7473448cf883649da093ce2f097a01b433a8bcd24ee049c6fe8e050d22036c46780c0824f0644042805b179a49dc09580b3024e01a40368ca981b603023abc1670ead049e25e86210c3219d433b857f1cd232a40934bcd885e04ac5e6842b23912f360c8808500b602cc37687d10f5612f431086190cea0dfc2bf8bcd1bfa38146fcc691240232ac23a83870a9637e461383d91c012f360c8808500b602cc37587e90e4e12f433a86770cf2485c2a88bcd19560bc491581fea42f0644042805b024e02ca3c6c7f90f1939a631086190cea19dc7348e710afe1a4491e8caaa417016c05986e70fee1b3c03980050bc1480634884f0a39312f433a8e691ce21a4455c51b79bda32a46d451179b523a1e2bf8ca98aa232ac2ea8ca89a374b9468d4e5da4ee36a23c0c0b32416047a003c0b30dce1bac3fb87e90d9e1e0403880070711395e33b83fc9c9f019c060472b832202143954e478172097a71dc06d244512f671784bc9c671ba43fc86b9010a016c33b86790432007401381c1038e370c01a801701c2044469d46e380b61b8a377c05b0ddd38be03686751c1f10b42804d0d8a1213f2093c6eb0fd21c9c8f98e0505c204ac036805b0cee19e468681c3043207e4011802705060a140938d7e9bb70a148ef4dc7848a09246f24dbb88761402395c0e5050a4942377c5510bc112f694084bd1d1619dc39591751cd2109404291f31bfa092c2a88dc70dde39240c88dba9b8f36743954dbb9b7619dc8ba86bd1cd136ee33b91751cd20e9c89b8e568e5712f42608e788ddf0214036805b0cea19dc33c91f31bfa0864189824b03820a0c0fc872b0f5a1bbc0598db1830e36ea692c6770852036c69283fc9b5307cc7274d9d80da19dc33c80c30432008c9084d79806202426a9ce7f0c42186433a86790afe39845e84d2f819a107438f4d2b819a108c2a7871e97ff2ffc0594d1f8cee19e410c80230cfe19f433b8679042a086406081c71a3d349601280c09a470a842bd4d1f81aa090268bc6790cee344610c802b086a0ff25ffc6eb24b201ca4fecdb113fa161a378c6f101651aee3f486ba93fb059c68f489980b604dc08f47e3816e097a036d1f300d91d5e33a8691098627f2389c7131b751c7e1d686bd80b61af236ed1751cf11b0e3f492168d8304dc95945878d8639c420e8e7e85d339240d18d6c81571b9c059406d817e19d433b85f300da0684055812b8256092c1268dec825738141248e4e81571b7417480ab030a016c33b8679025638146cc8dbf1d1646dc04280b30dce1bac3fb87e90d9e1c7c3938219042a07040e3821b1bc200d468c85e103f201cc0f181430506161c71d8e87252e3a3a095c6dd05d204ac3608dfc8e07486c73c46c18156364c0428185017e02ec02d86770cf2086401581c1038e0ff46ed8e79006a10842f080b30a9215443738e690fee1b02095c6dd00da068433f86750cf604ac19787031a2e1d5c6d08ded1bea379434887e28eaf49a43ab47e3862e130c5fc4757884e061402d808501661bac3f487270cf619fc0d0832f0bc207e42a8828311321a443ab87e31b6a130c2ee48998a9202fc05d86770cf2390c10c802b073d1d5e34887e3062e1d5c2ee47e3810a109c33a8bf90fc61d5e2618e168e0719ec33f806d03420cbc21380ab030a19d433b86791b0a362c6c08d870d220c5c10c889903821f8a095c4270dba02ac0958d850156061405f80bb00b619dc33c821925ca00ac0e08d0b010600c405985e10dce15242a887f71b1e1b0636786c08257109c36e806d030a02ec02d86770cf2021405986eb0fd21c9c3818da10432009c981828302551c0e21386dd030a016c04280b31a2e1bb43e887ab0dce1fdc36786db00da068433b86790eae1a4438184c3042a4b9410d8d2f1a451d5e04286770cf20854972821b1a5e346a381c6dd030a13b4055867f0cea4b9496a817f13fa06bc0b38d191a211b8e05986eb0fd21c9c33b86790aa208640e081fa8dbb032c06680c525fe3692036c2e900da02ac0c2805b0cee19e46ad8d671af60214934926b043200ac9578d7f04961b742f080cd018a4bd46b446dd817e02ec2a48551073e35ca2f0d1c903f50ba603681a31ace06946b68d5f0c4a186415780bf0cea19dc17487570bba4a4493480ab1ab6021412480cb030a02fc02d85e10e561eb437786d701660fa4212926f1ae9178612486750cf207e417182ed14c10ba603681a31ace49a40558d5b010a06946b682491abe032c3128619055e061405f805b0cea19dc36e81fb0a9217842fb8d691afe15446b991751aea108405986e70fee1b6c17445e1a4d202ac6ad80851ada061433f867b049e0cbc5ba92af1afe17843f146dd80b601b40d181a51ada02ac6ad8d5f019602143128619055e061405f867f0cea19ec33b872b0f5a1bbc36e832f16ea445c94846dd80da1cac3d686e305d302ac0d18d5b010a357c06586770cf20854972821b1a5e3422036c2e90dba01b438182e1022e02ac0d347038e0602ac6c0406d80da0ba46d547e38496016c06680b30dd61fa439381fb0ba6) (ReplayFast.packedGroup 6 0x3940b3803b018e005c35d808c91b30a146b98d5f1a12154406385e0824f01b44e288d91be633742a581271c0123664e288d9024e39b24e2c67916d22e840a589c491b301b46778cc719aa15440b389c48e031864310857f00da19fc33c8d031c0a35fc7388127050a3a3c2a78b691742052c972817f13891bae1578d75050a38fc5d746c38bba02fc93b86770cf2068c36186ea8bbb1774036870119d1177633c86770432008c39385dc900f035c011801d079601ea393c0db0e0710ac06047018cf219dc361c6c30431177633c86770432008c940870101ae1772380c6eb0df3036c377c42d01811b0e06b86c28dd71864310857f00da19d466e8d0319de44fc7148cfa8d771aec36f46c38046177600e807686ff48d4048412787ba168c308807a8103012c040406da3e601b433b86791af6049a0f9c7d10df1049e2ee81f3014602b41bf812700da016c33a86770cf236146c391c50432086c1878313038245ca0f9c6c31b3a47cc70986c30bba19dc8ba837f024e188430c8d851b1e361c68b81f30afe10942a8886124d91b0e8f9837f0c4a186436186eb238e364c96291ef06420aaa375c0cb024e3602361ce130bba0dfc17081271b0e36446c286c30836108472e46c3824e3644043926d06fd17761bf812700da189430c86750cf20c3c1898321100e0aaa1bfc12700da19dc33c837f1b16058401488d906fe17748f98dec87d3016c1f480b28bbb049c1bf8a6f0bba06246d545dd8dde0dfc705812714de362c33c806d02c203a46a281331b26491436787f70dce090c043805b0cea02cc20d841f0e050dfe8f9837f024e01b433a85dd23da275a2eec6ef1b8e19dc1bf917507c6049c03686790bba39a46c78df3019a471c0b080e91a951776377837f0cee01b433c85dd02c200a48fe45dd9b8e345c1f1812700b636646c38d852482109406684291cae0d046c683a724161adc00681fa86ff47cc1bf43e980b61b0a1bfc37f25021bbc093806d0cea04ac69891c707d206544eb91211ae50fa6377928106fe04ac698867900da05840748d93238e3534940812b0dde0dfc69891c70c4a1864157812714ba17746fe842107d236fa2eed1c5010e19e4036816101d203746c991c700b602cc37386eb0fee1fa436787011ab234fc2ee92531ace34ec099806e8bbb021c02d80b30dd61fa439386e70fee1b6c10d812714ba46f42e985dd0bc207f41f3800503860a140488d63045e342269fc05b1ad234fc7198de49a63049c0368d991b0e36446c78d85010e1084698923913ad34c6066812714ba016c05986e70fee1b3c6988d5b050a174c4fe4d31819a049c72480e71a62491409e8d809c9301b4034812886ff47cc1bf4e3b862e06e21bfd28102561bbc1bf8e138cf201b40b080270cee1b8e33c821886ff0dfc2c381271b3236446c286e303163602371c087024e361c06686e29b63282c50482e7143d352e6b98db11a9535366fa8d751a9a36c6142813323bd364e06580cd1b4923668fe8e448ddf36c48f986ef024e01b433b867911b2364c8ba83fd1b1e00a40b04d9391b24a0409586ef00da34940938a5d00da016c6c78d991b0a3644043842125aa4b9491c8d831a16275c0e180c50ba6178246cc6ef00da19d428092810dde01b469286190c420dfc2bf812700da19d46cc8d851b26036c348855111b20302692c67f0cf2384a377d1f3024e10b403686770cf21bbc6bd842b1b1d1bbe0368d25024e275c940812b00da19dc33c8d7b0836049c33b86791b3236146c8808725ca086468581c1018a1bba361c2030dd60a0c3614d5980b635fc6ac8e051c670a149324e13a3d2058401080e90182034c0c14df98efa1b3a6d8c12700da19dc33c8d8b1af748840b049d7832a06646bd91c71b251c8e3ef87730ee20c72093c127019a032c6d29301024d12f68e9877e824f12f40938df91b611c0e2808e4885df1774177412793ae049c25e806d1bf24ae46fe8dbf084a108439186770e0536fe33f867b1b520cbc6df831714cd37f690f8e229bf3233c4ebc4bd13ae4a046d8c1f30cea19dc55c85d51569275e8f98df9024e01b44eb8db11a3d275e6fc812700da275c7298df29bf31864940862106fe15fc25e86750cee46dc25e92810c3218841bf857f1cca021402d812b01661bb43e887ab0cea275c7028e131c7637e46fe4e13885238cc19e8df493af4a04732812b13ae19dc33c82191c260852732c191030e36aa717c3ff089d384e0e0821b1cc9275e09384bd00da38bc4eb8e131ca710ac68f49d7a3e637944eb8e229c5f38bc17085d1085e3972717c1271c5e384c215806d1a3d38be0939281097a47cc7178e529cd319dc90e4e65810a016c05986eb0fd21c9c25e91bd03f20a0c2ee4e5386fe1864310857f0cea382c6f28e231c3a38a634885511955049e8f981268e4748e43914db18856390a36ed2b1037d043602a810c824f01b409386dd083649dc0f992b9084234942c392391cf11b7636e81270cf201b433a830f064246d465446dd9b6210b436e4db1824e19e40368675061e0c846d8842b1c5136c6217812703e619e40368675061e0c846f4806d0cea049c33c83130506021402d824b0aa227f690480b28dbb064c6d84127824e036c25e806d0dba49dc4fe8e43179b01a406049fd9b5237b44ebc6210c3219d433b837f1d0d)))) (q (q (ReplayFast.packedGroup 6 0x5421c6c06107190e2e030838a811b020c04643ed810e0fb21c4c06107110e460308390871f01841c741ff80be07fa0fdc05f03f507f602f81fc82470174091411f80ba047a090c05d0241047602e811c87d7021c1f543ef810e0fba047c083011d0fc604383f08f83019490947b78fe21f923a9c7f10ea51ec63f887b68e631fec398478b8fd21f0a37bc7e90ded02ae3fb80aa8ee71fdc3c547718ee61dc23afc7730ebd1d363b9874c8e6f1dcc39b47978f621e5a3dfc7dd0f951ee63ee87c08f131f743c447af8fba1ee2362c7ff0d891eb63ff87c48f571ffc3df47678ece1eba3bdc7670ef51e9e3d687d288c31f4423047a38fa21eaa3c9c7d10f451c763e8871c8d731fe435c47778ff21dda390c7f90e4118363f3860c8d8b1f8430644db8f4e136a230c79308c1005e36280168d7f1afc00b46b98d72005a3b2c0cb00b61d9266ec0e500ba47e239ac1870e69336631791808ce718bc3394cd58c5e4562668c069226915063188540999f019c893420380ce080a103c067040d081603382048d4f19d435346a38cea1a8a168c67905a11a8633a86a08d4b19d4352466b8c5e19aa1ccc069073104be032812e80ff018c03f412980ca04a229fc6310a7d151e31885468a8718c42a145458c6215122e0c6770b8101ee031807a8cdb18bc33646718c5e19c2337c62f0cdd0e6e034839a873b01a41ce4ccb868e458a663c049228d2efe06c91528413019c1044baf80da340a5bbc06d19f52dd60368cf694df01b46794a0380da33ba4fcc06d19c1275e0368cd493a701b466749c780da332a4e2c06d19a123660368ce8919f01b467f46f58d561a32369c0cf030e038409e81650066491436886d30ff21fa437a871b0212133c0dd48078b921a323c8c14303751d96969806e8eaf01948f14735810a03840b2814c8e27104c227470b8fba1cd2380c0cd24891bf612280cf062e095a376c6b305b244a2375c19100be0a14964439f80d20e7a374d20d0ec119ee90a83318f5a1d92194c3310d0a0ca22eec7670f21130635d80770cf219d419092ad061d01e63fb870a80ef01e426080770d75161e04180c9043a00ec04644c1a3e601e48e386250c320abc33d867f09820cbc15940778dd21774031867f00ee479c05b85868dd303a494a91948dcf037c098811c8d8700a41bd44c1a3e6130235dc06d19c9130603c84c100da1aec67444c180f2471c3128619055e130435dd1790bbb011c33f86792535161e0c191e88983052452e91c700da19d433b867919ba33cc66a8ccf00be0924043818b050a4a046818421238a4b549728219043633646638027018e00ec1bf919507ce067c5d3869119f50ba6015837a80f347cc03c4217838a07ba0dbc0b701721402093c04922f101e609380791b0e01b466892811b3206dc2fc8d9680f301e40939281042e01b40db8ce8842f36a470585f91c9906de06c80630cfe19f433b867907ba454c03d801d008a090410b41b580c6012403d40b39742160c5cf407985d2049c6e3867f0c4a186433a867b065e02cc0da8df51c2e39fc6da805f062e033c03c8e7903460abc6ba8b75050a17545bb41b58166049c0da81a30c4a1864157867b0cfe0cbc26082ee836b19ec33f8127065e0ba42c38de51b4a37f47118e1d00be06d2059c67b0cfe049c19782e91b8e06440428675036e37d470b8db500be0c5c06780791cf2140420d85dc80f301b467980631b6a39fc0c880850cfe19d433c92b90d2202cc5fc8bbf0dce052c3fb89d30e2e48140bf81bd01a2141403c8e74836f049c1748675036e383c2c345dd80be4be22c3c67b0cfe049c19782e9243204ac03686751a06335489f8cfb062e1a445fc41b78cf619fc19786751bca36946fe8e2300be06d47078e1c836b371c0c880850cea130c3488bf912f606dc0da84ed01664a643d542e9824e19dc33a92630cfa19fc33b8679042a08640e382410046086c4678dc7032202142c382e900da337466a924900be0c5c8de458780da3384174c0d124f5070637680b28257011403191e6824f19dc33c85dd030a049c6c58d911b0a021c02f8249255e366496a92e5042a08642108d831a16086c00e803b02560dfc0638d80825701b4668840322723632093c06d0c42186433b8679024e04ac67481c1043200ac2c3412b8256049c03691f519e504ae0e0812b024e19fc31286210c3219dc33c82e9055e4b54972821902fe00ac2c3808500da19dc66e8ccf1a06335466c8cc700be0a14210803b02ce031c4e3923707ce27022c3c8070aee44ea174c1c1024e177433b867903460ba41e28587003a08622c3c0b7017601ea174c06d0cfe340c67d8cd525ca05fc3ab8cc683834abc2ee4127810a17740c280bf245a49dc2c3812b024e39146f68da91c8649a419e8551038235b40728d1b25aa373c01d80170d721fe4374877f016648940638712838337b405f92771b52390c2a886190c4215fc33f811705d236ac2618d1b25ca059c0bf89f8824f18642ee80bf24ee18842bf86250cea19dc0938df51cfe398437580bf24ee39fc73086190c4215fc33f8675034639e43488d531956052c50192e502fd049e2ee80bf24ee04ac30c86210afe161c9168085030a02dc05d867f0c4a19dc33c86c3055e1c0496a92e5042a08640bf821b0382049c46c8df31ace368437e8dc3067a) (ReplayFast.packedGroup 6 0x11cc303860b0a664c0413e437d8f2a1e643d7874d06f94cb61ad932b8a2614ba8b1c65105fe458a8d0c58d26561ebc29886030c1219648d0827ea6571d243f9827f0c0a1962994c6350cad4c5e28c9316a44b46243d8922504f94c9e2e985150b554c961b3836f00591b0e00d86c2a6470bb418d53218656093c2fe531f9dde429c1d390a8a63b1ec43ec531b8c964c66358866c9c9b393403953178b3214fa98ac2e10d45087e397821ea627447434a531189f21a9a987cfa11f26059c796530da33e2daa985c27d26131d343fa865aa60f18c42e5868ca60b163431d912ca60714c4980c7af0e914bfe133810104f94bf6133827ca5f7144c29851938c8e464a8c6c74d0f31458e35686a49f47155431647bf8f7e1d727aec41d22c53d467a892fb1f4605ac7ae504da31a200a7a8cf5120993e563db88029ea33e540b68f50a5f705940b38f2e9ecb05ac7b252f9839a081297bcd3525eb477408e448195322a141ac8a7683ab180c303848083a7074c0ea862ca5cb071410252d9a44e0b7404f52d781b61142711c33f1c454b56043841f01554b4e124819924654b3602692c4a59304ec09052c581a608a405052bb833a0b3c0ac52b98c7a1a5295bc43907394ace11292b1838e08423fec7fd0fd54abe2c68535254f44ac32c52a38a2614ca94fc0571b514a6e8f385aca53317f494bc6c90fe5433e8678388a52b3cdc09d8f20a5230acc337528b89860faa944c7110dc2023a0a6c18f01ca0532943d2cb0119357e0208d5ea50711bc256527f876211bc93f8070a503037c0728f22a4ff49fc084527781ea05823c0c05d0f0149c602b853d03dd49be02b802c8a47148c936c6530c5949ae212854b071549a605c8205003a01ea932c19b01de04ba916c4312459483e0c4920f0241498e0ce82cf0615494e1678210a49b08ec924c0d3014149168c4876ca483026c0c1523d946e1634518523b9b9e0cca91cc5110a610456358868c821f045400d810ea46f175434a522f81aa1142916c347073148ae3d887c886fb09fc304853286e70dcc00f837c8f9b1f3439bc7372221489e06a80a0a44b182429744c589ca1312911c26705da0a221a1c6270a8214fc02b834306e91cbe3d6872ea43f1d6c8c48b6a8b5f17542d7521d8a36170290dc51f0059485e31a865aa4271fb432d52098c62201a902c51f0a3a00b2900c0870b5d47e616a868ca3eb4a8c18d51ef84a608828f6c45b098947ae13482c4a3d3021c8f151e78fde1f228f1c5130b611e1602f87852462473c8e4d233001a07ea8dec087084202aa8dbc01b03d146d68c380c0a3330cfc1dd916a8c1b1ee43064dab837236ac046518180a2027a8b9c05303dd4596921877ea2c70cf41d6915f871645666fc8072a2af017423f87e722d2048a8a9c16d01194546122831705e5453631881eea28f00dc06683b300e5451629085c0a27f091418b8aab06620bca89cc0c9080600f404851358192100c01e837ea25300dc1d3838b219f37e403850cda19e434c1d890cca19f0e9c1d590cea24f011404f5121885e17c288bc4f3018200840ad4e8f833603bc0ac4e8b8b9a1062743c08d1b5606ea73fc0d7009645123b2c31703161d9273cc195050a047273ac04d022139c61ed807e9ca70f049788e531ae939b60d0812893fb0f644fe4e6981b6097a732c03500e539862b3856d0c59397632886a09ca70a4414d834b86960d243164e4da3b607ea724c3211c5139161a283749c8710b41ed84529a7708ec69d4e3f878245aa132d23b046a05f416d82649c67070c68c91db03f138a606d82629c470ef41cc4e1d82ce06e270bc06503420302709c03100dd383e192868c9c1701c4702d2cb011d38068cc83189bfb473400d91549beb480c8f54df38a3614fa6f6c3c500f537960d2830a9b9f069437c4dc7866e0e226e1c1a100ca49ea6dfc129005245aa6dac1bb011e36ae92187189b530d141bc4d878876361a6d2c437073d368621b839c9b3b1bdc36f4d97834233ba6c9d25b0375363619f8d8b886e45aa6c3c69f0be9360e01381109b0313440dd4d7f84d20b026bdc4571a9935e601581ee9aeb10ac8b54d7384f6467c11fc76b063108f611f823d0d190c8e191868c9adb0cfc8b542b585060ad26b4c02b06ed359e23f81229ac702ac8f54d5f88de04220f9c1f30d7d356e01181e89ab30afc1854d538d3e14026a6c6c50e85352e02491549a8b153c19b838a9a7f10ac1cf4d3b882a0282698c439018134be2e2868c9a571a7c1884d1b86d617248c2853e9a1706840964cdda4063372684d25900dd340e06a841301410d161a283430c5933fe03791dd19b933ee354914c99ef011c8aa4cf381ce4a54094473b819200ec10e873a99df039c0944ce9878e0e72672c13719b9338610d86fc93fb19a42d242ad809a4b8a152c2a50c3e0ab244cd22f07150fa603383e88fff007c8ab473b81061cea1bfc08306fd178602f85e08ff7017c4fe47f9818e48da3fbc06922c91fc60438d2e8fd3090c69546b780c21ada395c2490e551f9e20f92248fcb020c96647e18c5e457a373c1890dcd1c9e03487268fbb062444c47d383124a1a3e8c0831af11f2e036913e8f8b014c0f447c38c5e4542039c05b00e501be02d806e80e3016c038414d810a05320fcc05f03f102460418090829f02140a74151810a)) (q (ReplayFast.packedGroup 6 0x3d2605d802102c20b5c0ad4d1f80c601a475680651f1604dc06581970a0602ec1ff840908263f6c7998087083e00c468f8f991e9205740b18db49e93018c0348ead019601947c580671f6a02d402c82bf05a60b5416382611fa23eec142913e9a3f04dc0658f6090b70e848688857017a02d4034802500323f7c1ba83ff0826216c7e28f7108a6018c0348f01018a1aec286937920e61a349b68f6120b5216e68f83a1004a00641ba84091fbe018c35d90d110ae2174032936b0a1a3d24346847f26da40a47f584c310b53d2645784c91179347e42e80651f0e11fc8f08828918b130c7c94897912e3c041d890e4912f0eac1d18efe90af3f5442e83a1017a02d403280590046231468f8eb110ae0e9c1d683ab112e3ffc7c69021206e411c06693ad2016113c800803507fe104c0c683851e913ffe42e93c910ad225e26e80bd016a019c0328fb7202e42dc85f93ab08fe225a42bc85d1faa231468f8eb109ba0e8405e80b500d2019c032885721763ed480a83b1076a11dc9d590b5112e42f242bc85d1faa23141d080bd016a01a403280590046215c81f8f8b203e0ec41da80cd048640d482193ad089e40247ff8409006a050c0c6903d00de4b54367485790ba3f544628d1f1d6213741d080bd016a01a442b8fbb219a434c9d583b508ee435444bc897089d215e462806910ae04ec09b908290af090c46280cd10ba065c75884dd23be376c1418857220d468e8d18658a20f01a4883850f01761acc3558310a797033412180ab0f021b3c001806e9a3f2314034885d00ca347c87993c92055347e034885d00ca0eac42b9026918b21740348063118a3c5403293c91d8d231642e806900ca018c4618ec310af11dc42b48c388ea215a44bc0bd0176008c8688fdf275a104c1208871112e347c34648978b02199c35986ab1186225c4629115252e300a9d5c6850a1d3f561d080bd016a01a40318fd727163f547568cc91d5e0e8c7558e291fbe4e469e584529fab4e2c7eb83a1016a4e441d383ab27563f549b58e291fbe4f2e3ca825ea723217403480651f164e447ee53c988fe215a9c8c4772721044e010801902254f1e0ee8281260214d29e2c3a127813f7e05e80b51fbd4f0e3fe8c02a77b3b449c4c2d502b14dc61d18ef8870b090c0e1821d06fe02441c286df24ce07ea192c3251c514c2601080190215044e16e8112a20b192433550d1804a006431883789fbf10442274fd7817a018c0128e57098107560ea855290bb4e2c42e4faba6122daa7ced1051c9243427c7c44f0b92169a766c7ed233e4bf242ec06300d221747568fdf00ca3e2c75885091fba04ec414882589162092758c3a126d521769b8885d07423ac41d383ab1d9a01942848f8d27263ea2766d3ab00c6271c0328fe31f1e3f5c2868fab27124f0420893bd1d9a3e729e0c0bd016a113a9dec0cb07fe104c79c8f6182ce3d82758c0631d624dcc03180651d423a949de85091d5d4efe36287eaa77b04e49ddc47b10514ee628c8540a76f169c2d285190a894ed605a85a70b96097a3fcc0850ff14ece16d82bca763144429753af8492376a9d6c53d22e515f68cf82808af315f430d8578a757009400c863106f2351a9d4d025026e41c29b6c021003205d408950518a7a4db27b0c031011e342436f4d9d82da36727aacf5520a205ac7b04f5582da05947aa53a780d201947ff81331f4d4e9631a8692a74708e412d520f850a092490753a1867a0faa766c0bb0042056c99f81609d471d143f64e979d2e3a9474881671d453a5e9d08e9702d63b329d0c16d02ca3a529cfc1dd0a6936760478d9d02111d1e3a38b6aa2bf0054002915e99b3192466c539d86c21ddc368539b870e3f128f0c06500c647829ccc64d05624c626b9c2671ae544a619b9128a72f48e49cad30104f54e4e09b88109e2f01a403280631e363b2423d8f16a72304ec414538f9e0a04e475f51e183fe4784754806500c64e360988ebea3c301940ff80631db907fe0ff8137027a3e1a0ffcfa102663fe2091c1ff23c2048a9c5c0210032044283bc13720ed4e2609981371f5547e633c91f8a70f176c349538586321dc440441f18032008c2e485cd03e14e0e16e9240a703467c13e482fa6ea0de2415c82f26ea20aa9bfc0b504c54df617d937b85a60cba41ec83710794de6034806500c6409c780813720e520864178821070e20a29bbc5cb0a8d4dd6034806726dd4dce42e9371899e214a9b7c5190af54db600c802303dd4dae05e80b508a54da61ef807ea6cf455400e8202a2a3062c8a853658486178235bc6b703f54d8e10c821326c309bc9afc2d505a14d760cd8128a6b70cdc1d18388a6b3070c9abc24b03f54d561c580b103f54d4e0229338a387012c8e1439988720e629a8c56525c94d3e2f485210ae94d3605c869f0bed4d2e207934986820fd29a3c6510d454d1612380c924654d0e0e78202a683027499fc2d70d194cf62618150869f0d3c316533b80aa0dea99cc0d100f54cde16e817f266b060c0748160936b1eb43a1492582520aba43dc87b124a23ac08289e6924b0404083895c90f724944da8103168d20f64068825020e206241bc87b106e041441e487b8206040443d53338fda1ed429753318cf20b4c346532f8c9e1a828b6c6370cad1e56359916c8c0f34fc1f04533808e01f21bec35b06fa) (q (ReplayFast.packedGroup 6 0x2082778c3a1096e3672770c03907093b560e193649da7142427c4e959b26114a164c085010602ec031802100463b4c74a82c904220b740ac4ed3810a021c05a806300321bdc96c840d1da53b4614192629d8705b46d5c0c71b553ab67eb80bd016a19a471493b508a6169c12f86310f2939e60c480df1cf2483438d81bb037e05b418a8e291ed501b62818189019601b405a80190e2639e490691670e361b540dd81bf1a32058c18a809d04c6383411e908e9cf321fc73c8f9c8707062406580df0e02090c3679259240647dc3ee838707064722755c4630c5936766ce8113026620426dac16d02ca3d626cec1131b3a07c409a93ba9b3b07c46ce8db5070620a26dacd9d00c6044c4058ee300ce3bcc6ad81f1074236d414182851e1e062403380631de6037c05e80b500b2392477d8243019e07043c0871d08fe3c5c22980bb016a018c28181bf03760c540b181650622445c76a4db59016062403180df016a01646da9207018e033c74f8efb1d4f08a412f4db580ce018c779824304923bec7ed8f0e9b3b018c08981311dc5356e08980fb23c22042389c0bd016a1c4a684cfdf21a202f405a93911c5121fe0cb885d88fe047a42bc40906e90ad60e182430e7620f418a86df24ce0ad40fc483d843a023218ec25306390ede1d98e5083e3044c0f883b701f64e9c408482b8e02090c8dd46f7817602d4010801902ee4e2404e43b780d2019437b8189030e3fbc7a486f703120194034818d208235c40f88113027a018c50180fb07423ac428583b710fe060c40646f7874202f405a845303e2044c09e80cb00661bdc684871a904b00646ad47899c1e096a37bc50303e2044c09e80cb03760ede0898163107907c603480631406044c1d080b500ca33b47808ec301be07c437b8f151dc204c40c4811f241a1c6c9b983b7018e033c74e8ef9117e21fc70793a2876f140c031806900ca3b0c0c4813119da280c0dd83b702da22fc74e470f82da031c04746f780d2018c0328ec3026a20a2373c6f70e1d0ede031806900ca3b0c0c480df00ce3bc405d8059076e06ec38d8719241a474c3738e7905063c3418f830b057e0b1c39a8ed0876f01a4031816d1d3a02ec05a806900c6008400c816302ca4ef404e438582da36d20f8c06300d2019476181131dc204c40f8838500c601a478c8f01076e20cc331858b0b1e20aa1dbc06900c6164c78c438580c601a41c241f18226018c03480651d863b8409881f1070b209478a42df8072031c6ce41f18b02044c031806900ca3b0c0988f01090e19a43c483b682270e8405e80b508a607c4089806327163a92089c2df0a0607c41c2885710ba0e840348063031a044c35d8ce31d523c0477f8423066e3a9c7558e99117e05e49844eab8dca02f405a806300b2008404180c7007a1bc4124844f1dfa0ffc047816302ce4aec7674ea780c601a478080651d7e11fc21180bd0f0e1d9c1c884ef0a92154434785f51e15044e0f8806900c6044c9c58eac917f1434346887f817a02d420a844e8227217442b838503e222fc08983a100ca018c9c58eab1d420e9423f8eb310fe3e1245fc85d117a215c1c281f1022622fc6c9c50d0d1922f626e80bd0176019403180250042274c72b919508fe1f2c45e48bf80c6008400c8111199122be32e88a7a52e17ea43fc0630c5e19a43578f13119e22bc1ad8357117e201c45348718742019403189d3199a3b041d28ecb0a1a19a46c9411380ca018c43881131d423b2c9848669276521c603183a527163aaa089c063004621c443f8eb32612044c16b821090ff1a2433f868b0032008c33481e90f2a0af2438c47f0d160e847c7868b00c63acc7768547022621c443f81dd117d0b7e0f8806700c64e2c75341f180d2019c0f882df27163ed26c9cf850d190b7e7c0803703e2215c42e80691f123ac42819017031a0b7c7e2930900ca01a481380cb02c6364a16fc0cb0a1a140c036806900ca4e2c6a48f8b0d1a40d47dd8d9302c60b7a7ddcd4900da383c18f8fbb200e3f4216fc069016a006404e8f3300ca3e2c09b8feb01960b7c6c98ddb02ce3f441638f98a06b01a40328f8b026e3fac6a480cb00da02ec3ca82d51c523eec3e98ddb05060c2c7e8501780d24e2c7d35007850a1f4a6c9c1371b2601ba7c7c669276d3e261d080bd016a008c22785cd0b8a084a7c2c0bd016a3e3a7c1c21d01213e06034838503e2019481a939320f9347e28c853e8f131e24419881b8fe619720f8c1f1074e0e14032938b1f1204dc7d241f190ba0e8442b8385074e0eb49e281f1103311fc41441f180da121c05e80b500ca008400c90251ade3e2481d86691066114c32e85030a1a1fb47fe919f01960634085881902c62dac0dd881b0e360b5c92c868d1a3207c480343858742009400c837500420064088838490b70194031818d032e3ada1c2c85710b6217468f8eb12792018c4e383ff08460e8486880651fbe104c2868f211efe1a340c68385064a3e121c2c06500c63a840628031075a3e440338f8300b200640118243070a0dfc80b8f80a03f4dfc707c3271c1d405e10d853d03d940563349009874212da7ffc1c303f13fae03380691f6a090c1248fbb1fa23f6e190937e9fab176c2a94f618bb60bb495c4d1f90ae21741d08eb1271601a40318a0321a23f7c286868d004a00647d38d1f06e9) (ReplayFast.packedGroup 6 0x2fc6894ff5829247aa7f8c029003e04427f7c02702c1111622280c09fdb041413e4feb8c5e1abc34647ad8f5a1f527f4c64105da1a527efc0fb02920602036c5150c6e01b20e8c1d11afd3f6e1738c03231e35fa7ebc64f0afd3cfe79f88029fab16248b64fd1a32e1a527ddc36b262d3ed60cd80ef02b53e76751865c9f1f16342fe4d1f8b2e347a7c5c7c70fae17ea7c4c63d270d3e168c4828091e3041c08288f08afb15f43f64f598a263d649964c8989ca32227c1c01f03dd3e06307868c9ed716348964f6584b2090208ac62f02293d6691585b09e9b17542c685269e97071c2a24f4986d615127a3c5d5235d3b3676691189e8b47d488c4f4386e2079c2a24f419f823f3c3488fca9e7f1fbc6014f198bb64ae278bd1e70b5d3c568c68280913f006444f4f118b1e4cb2787c6490d49126e24d849d09123082786c49112ad3be6213837e9de70bc494292b50d292ca631a863b16513bc6994911916513b8605d901e9dbf160c9cb45858cf24d02132c0d304c90c2e065830a814716140514059819e016276cc0c71dc13b2631e8fd49d8b020c9a24ec180be4b4a3c8c0cb0f213afe0cb91569d7700ec7c14e7983264cf26ccc03922a5131622d84c48fcf01843f347e580621f92163c19f058d36460cf815a8e1f00e43874d8f81de4d726c2c583247134ee176919a9a5706946954d1781aa34ea3e8c0c50fa11f0e35787c29407021433b80871b2245d46c791f31b0a345c6cc86210c3239e245ec67902be00a433b815d017e0ff40ce8076817702ec0318069140602f433a88bd0a022dda616c6ad18593ad62e1921c8e27067c3894eb18d524412756c6a923213a4e2a886b69d0f02148f54e798aa215fc4304e5d886e4662717c24f065d37d60ee822290ef37d443b85c310f137d62e585c711a936d63f786589b3b165c336866b0aee15d4149843723321f6c2a14d5b84de0a9a684c63f0d2530be17d86a2985b0bfc9a34c2b804e006c0f74007800e000400790ce94eb146c2e1854093b704dc9d748c38c024a5c32e48bf819a1ada45ad1dd00e1220e19b838c90e310d42de85f08d6f457c35b44fd8876069434f84fc90b71aac352483d8992135c26a89da906f23a447284a111dd20ce6da8f6520a520be0ff8f049057190c31c863f198120a60ff8ebf03fe04e476e480b8b1e202a412c58f0b16164c65d48218ca614642ba48198b122a0240ac0d704c5203653f880b8b262b223c7c35d06b629d23c4c5830b1e16346174721985a1624615438380620e0a389c0f702c11c0602283dd26711bde1ed935283f3070c12481f88cc7034489341ed838e07b2293c635235a1a4a1ccc55d07310e160e6821287070314943806e8617063c09b8df519c90b261878e5d06150b1e21984fc856b171429383f30b8107c64c4899d03ba262a0f0c7210e49044e2478493093231a2056c0d726d1028e31b851126661962036d3bf0cb100962a893568033019400c802503e2044c03683ab200204f4408406d80ca018c4e983a11d8e0e8c1d48ec11d963f7c3898d091d263af4758806d11863b22036c06500c63b1c66689d30a163adc828813f02da3ae4406821d05ba205200cc0191d6101660b6883c803300946ad81f102260e8400c83a700b201b401985090a1a140c032806313a602f405a868d117e3f7c7fe90391e8a032c09e818d1c5e0e12036c06521a235ba02cc3ad074e00cc28483a10176019c0328059015a028c036813d030e062c0c6904920723fc4819901920a20b1c18f830b201a0a0c719406d8146019405d806700423ff47fa900520061c4c3348ead20a2064c0cc8f3f1fee3fcc7f48ffb058e05640b182b480b30eb41d380330a1201941d0806700b201b47fe8ff5200a400c3898ead08463cfc7fb8083018a090c96d80ab24861c84367806f20a23fcc0e1821d107a04040f0406d875a0e9c28483a100ce019402c80cb027a01b49e082c92072404c81d8f4508463ab437b901d1fda090c380808523750b26032806700b21c4c2048f4d1e823d2c7a38ead0846021c4158f4280db04f406580330a060e141ff93c4803314240328063004a274c6ad81f102260e846668eb71d92216c0368d9300320b241c18e928033108c0328063016a006438992d90dee3b041ff840d1d6a0cdc76280e102ca130c1f5878f029d0e0e0328063004a274c66681f11ab601b46c985091d92216c2118eb70a06044c1d08039018e05b41c18ecb0cc6086c16e88371d0d198e031802500ca019c75d81f10a9e108c66689d31ab602d44128eb91daa1e2475e438380c601940338ebb00b23ab475e824325b6490c41e808d1d72086c412406d87421a2c7ef8870804b4dcc08986630266202c0f883ad074e00946ce80df1ab60e8403380590a06143428488210196206485c838300da39e240cc1130cc604cc40c81f09043019c02c907f20ce42040cb842308fe3ab49e5906a8cc700946ce81131ab607c433181312012018c3348ef1074a3b7a331d373004a36746ad81f100c6198c41986691052142423f8f11074a3c7a331cd9d0742195425b40259b3a356c80a83a11b3a356c0f88113105e2084099802500320de444193750cc612da441c06700c63bc4441854f1db1220e45a810511053bc60318ee4905f044c09888219b3a356c0f883a1004a00647788663105e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a648f547b78f7a1ed43b887d706324ecc2fe4699a7be2a949ef869920d60b5c289933f136a285431f845b09ca4e8c2ea869310061edc5244a1596aa2c5c63e8b9d03ba18fc1338c5904ff144c22b86c50f661d0c951847104fd26d66518bf116451cce83f8c6a8d334f7c5c38ae524360b845348b1315861ccc50a81dd04a6175464686990d2a12ec30289b524391cce56e873304a64e125a9c02704251cce5b0873316a52c4e58b8ca327d6094c2ea8c8c95cb144c5b88b9515ba2c8c58b8b1315ca175422d8fe90f6e200a5cac25317da2fec2ea8c8d1fd234245ca4c8d900a1b242ff4bfb8a262fc65d48c8d26f22d825f6cb55173a4fa46b94b7197f62fc45f68b3316e23e5631f845b09ca3e529f5cc7d0e66328a9f4cb9d05da328a9bcc1dd04ce116c6a6c6471a9a409a6bdc6c50f664bea5c3d3df0a264de45c38d7b27c7132458b4d7ba7be144c9bc8b87210613240ee8c7d173a409c3238d7a970f31645a28c4f170e4f8c22d93e78c8e099c6a653e58132060a9f1cb0520662e1a7f6c2671fd94f860ee8a1ea7bf131c2678a948f6f099c32387b6a7bb05240be4f9584ce3e549b24b978c7e19045cb53db89c2138c4b353d98a2616b27c2c5d50b59088e0ee8f8504454f5e2678a0ea7ab133c2638c5aa72b099c0ee939525f51c8e3918600a7a7094c88a876f06314f462c78a76a79f491413e53cda33e1c2227cc43309f1111621e84449a6301a469850539616077482953c9820a07741be52918c924a429e2c6790426009c015846303a54f060be8e7502fd4efe29f805703d14ef62ce8eb08edf1b243b7510b870e442a6cec5191b394c463569310a77703cc97853b58c9e1a8a9d9c5d105c23ab29d6c25314c54eae1298a6687f310a41fc51d78baa4ae23bfd1d70efd4e8e9d193a7899e131c5a153a3968a13245aa4d83803a360a9cbc253160540565818be50baa40529c9d3250a7d4e462ea8fe8a717131c2678c62a5bb4b742a0538984a617f29c3c0270056118a9bfc36f0a854de6182921aa6eb1f5c3ea87c7223a1a4c30185aca6db1f5c3e385aea6cb17543208692894f129c6184c418a32150a619c2d7186530c66208c30986746bc0aa815718654a6e2ea85faa4db0074015837498670e143288924986330cc26884c718613f56318851924d9303e60284d1181d228e00c88a29e974a6c32c4c298c6e14549df8fd4850f099c31d8286983b133c61444a79e9630742534c298992328260ec21306e2360a253cf4b05ae104c0c1449b983a126c25389630226315260ed365183a30a29b5c4c718c14d966278c69092a303a614cc290916322a9abc6350c7618dc5d8534782520a927a5c5c91e954cfe32482fb26723ab421d933f09f14d1628a85d30b59472e8e5832ea67b09d416844a789521244253894684ef0b5c8d7815705ae46bc99e8155025109d613a8277005940a61f39028a3fb47f420c534184a60c6299fc19f254d4a463549290a67b09bc1828651070a0aba8ecc10923b206ea99cc6ad05f61a92999c34107ed4cb62ea93a48bbf14542ef85aca613176c22a5303a4360b8496cd3850d29249617b826f124934262728d08a5a717543f687eb0f8e44742d784bb27494ae694c8c02a56b15ec2bb92af887245aa953c1a5231540565c28253202a410a7ddc5c91f754a1e31885c9216948ae7f482ed270930ce62c84cb1865229e2ea88a71805486e326826f05ae486a399c5d50c7e1a52110c2d70e66060c04482209f0b3e14399521d8baa16ac3018694a35f09bc18282d0a34307748d784712341486e168815502ae0e1449251f3899e131c62f51eb993e319a81bc2f7206d472631a91c8a3cf467c3ce50358d5240d28f0cbf5163a32945d182531ae707746b951c998061d1689687ed0c121d128d7c1dd0b1a4abc9cf91ad8c0a4e52801c4e12005466e0ee8a14a32f2c7c8198ba4a323464426584c71895464665084d1188d46360ee8a1ca31313942708c8a93ff462465084cd13fd462626384d313f545b60ee8a12a2bf44ac32b515780aa0dda8a9d0512545449e9818280a22f318c2658c3a9e973d2c1095107970a131c5c351059606131c58250d188b62c024f2c1dd1531278e4f184c7099a27924f1cc5909a6278a363c6c70cb1433e0ee82ed1ae542f6953932aa177116c62a50b988ae320a505c1dd141527de26b89f69887132426a8c42967b132426a8b3ca16f04142be4f4b8a3e3d2a64fc4c9099e327a4fbc4c9099e27da85ac679267d312626484d51891423e13383972425321e2728c86a10713242678b549883132426a84cf188141fe26484cf194524ae081892aa0fb183c3098574936b26d413d506b84de0bdc32682b1070a0a9a6bdc2671af5419e2a3854106e2486a829d027171941469808280a0874e147f44c1d891a128460e50418a26099c32090270e921d0c3d786c508ce4a8a472c10511c940f60ee8ea39d46446281cc65b0fda1ed48cf92a308e20a0281bc3851ab540d632486a0a0670774813c26704f50d3e1a6834ea03f0b4c13782f705a140761708318a0330c1432886a4a02f0d1c21883f6a02b2e141768c62a027116422b8c7ea01b18d431e8cba9d47099c7514f598b1e3d622bec57d0cb5402605f8310a007138c63f4ffd85b204527fdc7c90f624caa787c6a91e1d3d161768f449a27) (ReplayFast.packedGroup 6 0x2c0424a8af692cf259c250848d1835259e62684951819102e205868c8443088410f897912ce2c7c58549678a262c344888ad9161e2c045708f95160508864bc821f04422c7c1108b0d0f761324589848b0946259a3ddc4c91672122c5a84221961a2de41108a15169e2cd43dd8b2e942b144c57d8b2108b6125c50a892c961b110c2534979843e328c58684c912f12c365868b4c92932d2c4b6848b129124465a98915091624425a9c4a3091e2be25a5c4a3091e307a592cc5312c2125c60a4b2197c61eec62b4add98aa258c24b8c169297252c245896e92f33184641848f12f1051e1d38146924b2cfc2658b5e90370f8c2d844db816e0c4225dcb2503ba2d8a011c02317e10f9e1f38c3e84ef136c658421f84ee2d4c40d84bb043d008e0118212903709dc25386b3043e0b5c5eb8b53124a206c2648b2090372d4c49284a70d660b5c2648b4b207a206c5af49258a262b745f6892495bb2b745fb4b5396a6129c35982d705ee084c8e5801d18d12b7660e8b2715ba2e4260ed03d169e16349698ef097ef2d0c6318add83ba2b725ebc4a704ee1acc10f865505ae0bec6198ba785720cb2590c81b16412d2e5d3881b8b1a3d1c5fb82e11c5d12ee40d8b4b099212ea5a5c4c916952e7626484d516fd2d6e7518a4295e7132426a8c4490372e745ad44bb961640f45c6427784ee087c40d84bb17ae2bca5fac4c916392f5e2c68bd70cba13243f68b210f8e2f9e2ea93d897af144c2c68c250b1a094c5fb8adf89922d7a25dc58d09762d2c5858c7914d307748e444bb94d212ec5874a698a26163425d8c25169d206e56f84c917ae2f9a13bc21f14d2206c13b8af389922d6c8d08b1c84ef163428984c915e62b6c32e87ed0f6a4cac2338b0504ee2b8a579c5130b1a094c61284c90b1a129c3558b510c72195c3f987f50d921dc42fe85d10ba62bcc5ac481b8b1a2fd45a58b0b03ba3e74304881a97eb144c5fa8b0315b23074582827715c12fd6289858d04a62fd4612c1dd10352fd625386ab168218e432b87f30fea1b243b885fd0ba2174c5a48af38c9e40743514a69843e163457984c916622fd45348af495e716345978be715e629a60ee8a6897f3194c2bb44bb8b1a4ca43f986c90fda1f1c2898f4d0baa17f42d584bb272d2b7e5fc8bf50baa16349948adf0fd92fde2ea929926512f5e5f28beb0b1a4b4c9944b0d98aa2c3463b8b8f18c2116c64f4b7b83ba283a58fcb1f09922fd46578ba305da47825bccbe718f22c2c5a58b8d04a6433a58fc4c916b52c4e0ee8c2720822dea57dc51318164de45bc47bb8b1e094c2ea8bd50bf90d567bd909c84434054631421f988e319c110821e84ff0b5c0aa92a6843f1f343dd8355043e09fc2648c5484ff139431f85d50d262b7c400421f894e1acc16b8c61163e320c31f85d516ba077413f8267174a0bdc19793d9049e087a4bbc443096d1eee3dd87cd98ee132465647bb86aa2a7c26484db97ee2c7c2ea8b5d03ba1f349ec435598f613246584221894e0884835844306aa4af426d84c918a62e344b0863f09ca116c08c84830f3a467c8298b4a89b730944bb8b1d18be4f245ad435588860d5426d84c90baa2f543dd858f0bf51eee5bc8c0b128a1904272845b02321e7c9b244db8886136c22185d50f762dec60d8afb0c822ce40ee8b1289b72c0c5c28c0d0b1e4e545a1435589b613245878c571722306422d835489b72e9c6138c851642318c323858f08ae35345af42218442132454e84c9094e2a842ea84db0b1e17ec5eac5d526ea12ec9b644db8baa13242218bd518162bdc272825326ea4f442fe43558b1e191c6a68b4e84432ad411084a706aa129c22185d509b61eee1ad858f1645136e5eb8c1b15f618fc129922b26062dea1aac3ff0a06058c26d8c4d17ca1dcc9cb85d5088630342c785fd0fae4dd49b687b509d24cac1aa83ea8443129c6428caf1642318c5fc845704a6110c613835b1e221eec3d8879708e603ec1104d098c9634226a6c51303ba099c6bd4d098d5e12bc62cc59b0cd5311e62c8c39988e13242658c38988f318426a8c4698cf328c6334c698222060a633cc6709922fec6348b4c98cf31846418457195a144c13b8c6716b9328e31786492789228e45184c9113d327e2898a14991b47546c24c7d85ae0c1c0aa82d098d74094334903a98d331545868c7704ee144c50a8b8e98cf2e949f3919698b30b5c25386790b9e3faa60ec45921a12fee22c90ba97e3111c21f80c097db16344534add8c6a2b725cecba3207a2c72492c925161d2e568d68530970f17541298c8d0d252dc654b84c9155d1e7e3cf848295bf1f1c9ec481b903614c250ac1dd04ce3532492cb2108b22b7c5828ae88d33194c49244a78d32129c5b88a1518c92dc634c84a727a92d8665984cf18e12d163b986da90371ebc40d4b239ff64f62534ca690cb92c5e2648b9c960b18ec8474699962e1a645828b23168a466c64f84c916c218e463e4b61a0722d56235846d22a52d1658b869921062c12591c69918392c4e133827e960b319c6348b05168a2c4c6274b17899e1a649b584c7274e47cc8828c4d16270774289858d15cb18e48964add8b1a195c534d12b25f52926252848d12d11a6634c93df094e319434c93df094e28562648c9a8fab4c4c3ea49b585da175482147bd84fa479c2414699a7be)) (q (ReplayFast.packedGroup 6 0x59c7d24f999f4e059c7cc48999e623ca4799842503860cdc1d188989e9f3d6c0b28f4e87ef068c1fb8029025d412e0b5904aa04340845648583159d40ae564918d146d3d367a68600a04316342c48ac4a00300d4038473f837a1c7439f4ebda71e050c09b902a9d733ae40a1813720413ae675c8ebc85330a640a190009d7304e477d42999dd604e475c41cf8412081414c81cea447039408f521d85b605fa90dc43326913d960c481371ec9484e1d583ad1fc9483e7348328a40f074c108470d8e1a095a8fac429089d47ce45e89c4a3d70ee495451e7867a10741c551e5806201c28f0c0b7017e113a8e5c47b128d47260d1812c8dbb062436e811ca36f04c479651ad838607ea372c77b0dc939c606c8e70a34301240f781e9232f172c29f518b85ba171c7f549d98b1e27628c4c5190b2e15028a9c1cd040544fe0238110a25b10c41a3839ea2571e141c59127801e440600a85e0a1af109c2f250d180ba017c1454b95820a4e023a2c7450c062e523a2c7450cb1433e10081e88f5310cc1fa44eb89d6053c8e987a8a17719dc2e28114900b176c91c90bb0f6a0b843eb93208c1b0d642fd931d0a5d154e30685528f731ee440250bb9e3248fc6c24f8b8ae20f82610c5d518420cbc12792b88b573e2c2d550b9881a48ba84ec6af095e19aa84ac4c320a9423e2a8854d21ed22fe12188bea1070b5c1688617216a17142e6918a97ff016c5ff507f806603840b280cb029e31dc0385077832e11dc5fb506b88464d6a829c0d900c60694377504d883a0cf41c4504387723632820c0e1030e053a705c3b10806382a81ec505031a1e4281cc0ef1b2140b6019927ea04b063c08f4d67832e359a80ec5bd0be5405606a8429081a027c805c01f07e9400609b900a9fdf03340394fd18c7e41349474f9da05a41dc7834f95884a070c44c4f7b8b7a0fda7b9c10725f90b0e13482c29ed716a42f84f65819606e492d80709e9b4a5c32c4f43826604c47724f3f80d2019c032865318d218a41574f118b8e45ba778c5710409016601c80589af704c46bd49f781363a2a4f1c9f713c53b8e2e68f429a2316f46884ebb81923aea6ccc0c71b31318e2e58c6297db19e45f64885849a2212763c05f241d39b602e92069c5f062c89f4d9d8c96367244cc551113200926bdc18917ed1ca639486d500de00140fd4d7384b203026a6d17d15f5340e355850e995f44843534ca38c72484a650cba309922e3264fd1f50cb1325e18080c096db4f3c5b647fd8ffa4ca2642c0931ec931ee025807c98f30b9c96c4c3f8c3a187c07c40d181a202825edcc3f17b613545f24c77a3a61b422b7c56f0c59303e16d81829813303c26784d5181131a6329857a98cf0fec03b4c638a3e07942a04c53830605fc07492a4989309cc0b0493d805a055c99e482b905624f2623c2e71fa24a3214dc29b0c59311626e850e987f13242658bd883ff07fc76e938d1d5130ce3489094984f3fbc1084a5594aa135452b4c258d1a4b0c0bf4c2185c21d525a5c51b0a822d2c60fc0570a7d072631481c9277d30760ce8160982b009c8db43e799060f9c64b40bb817605fc0c18bed01d249d402a8077068200b25fdcbf51f523abc09b8f8c97ef037c08f4bf597de3b1c09e900097df04c40998ee297db00ac013816123ca02fc5f4ce5700ed0d361a683f497c70aac73682a697af462464184e319412f568438f1d21ae411c3e990be970f054c0be4b798c82488a5b6c2e706352d8e86f90fd0d2244025afcbfb21723182530c653164218b2529ca5114c20b8c539493994a624e451e4733a7161cca5aac2ab16a703cc3164b519542132455c4b4b8a364b72590c27116412ce60288d02964b02e42fb4b2184e600b2529c2ed05e2294a3ddc05f27951a4e34987ba87073c141c18f72963f0b9c1604b13827a3bd24b9d3db12e613944b4497b92f62c3626f8970800f01840034afb80aa044257cca29091a28aa57bcbb705e22db23a9c753100503ae07580ed0c592b96159866c95bb09cc1534a15812605fa4b6c0c112c3024c99b4949857a4d1a49ec637192924ee51384d5145124865ce8a4292233cfc9d2489f8b8e19dc3ca4277913e09dc251848b12e1227e62b8965092e30623e6cc49222d1eee4908be88d2724ec13fc48d1276129449e42779846123c4a64023843e008c25384870d66143c13f843f0a02129c359844705ae0bec12f832e844307748934023843e008c4b687bb177a1f32011c21f0442008c13b89150d261324246896119091a4e44f86930a2616344a48b4f18ae077457246938a262cbc5f58be303ba18d42c685d509ca14c491f8692913f2f9463193970b1a475a13bc21f04ee129c5078443122109de11087bb0046227c26482769293094c2ea8bd51f1d24ee5f184991275227e13b8c7b17d2315431f84e5170d1eee10f8221094e486c1818b0d0f76252459247bb913e1eec0ee8b54913f227c5f8494b8992299a4a1cadd1296128c2478c2092432fbc2478942804709bc2538c7d004508861108921043d25b65fa8b0a92c318d42c6846b2179255e25084ab12ad2486490891592c21234252891492c32c0424c8912924324844b6851318a612644b0496d942a2d045c181dd2609248624684a512da2484497858d2729285631c8499123e07747b5497992f212842468af892f3) (q (ReplayFast.packedGroup 6 0x3ccc065818500b60684797824d03363c8c0429233246233a425b83a107a64fec1c55441878e12da674c5490aa233a479954399e4a050c79694391e6d50fe213943d1e72068c94a5439a87a50e479494371e42509614b9424a87b10942108f331e6a50ee1e08ccaa873092c0c28f2501964e9c1d083ad07663ccc9548f30a86f04dc792543588fe0e3aa19c00f07224bde2a492f88e3f039479d8e91019607149a892e51e6615242af8f3d084a44a49388f3081cb48540728f3d1d22032c0c2871f1e4e00d467f806f1e461b3c0cf92031e724f4423f84771e663cdc2b883c1256d1c7e0728f3d1d22032c79792f71e660eb438f80751e721b3c0cf9203110b3394791470d9d223cbc18b824501961f6c79380350e1a086c0e68ccf0412084c79985490b7a3d7479a40e5a7d63a4406580e51e46067c44292158506454a442cf2f1e72032c0c292150662221233dc0cb062e19ec17a52f78ae24b9238fc0cb030a02dc1d6847f0846001c12283e99e56089412f40e5a86a0614748808501ca3ccc2a584250e3d03960e680e5286a3a441f484211e6a50cc1a38185017e3a443ed828325ee3cc41dc916a87d30394042818507d150d674880a5049a091c7978f2b039a06840ce8f251e423c8c09b92b328673c9c01a8cff28630a0c10152b38fb60c0c959540b834a502aa17c571274950b606d8f2aa7ef50a49fb8f2ea85707348a993f9284d50a6122824d1e563cf406d842f1c9d509e06b820522aa3c840258f310a923c9406b8f3b050639c479b83af027201fc1e28f3308f64f248b48882a84b080c01392f0a7d717e47954123a7d6113a006c00b001a048aa11d41d037d508679082a11e5d2d4e0788b52a83f3cd48968f32a83b04dca00541b88fe500292ed25d1e5950660d28d52a82f16a410c541580c6035c0605413844a0972a08c2bf02c60562a07c18b048a02aa8edd1db03f950361218ca91e55502e217869f1a1933461a38cd0a4df0d1493754099e5a501e14b8f20a80b4bbc790540387ae31ea9f3c19703264f9c7905401825e3c829ffd16b017201ea829c42320a63ce29fec3dd00fd4fee19b8f30a7f30a5c79653f7a2a64fd61498f2ca7e7017c37885e10bba00541f853f1830a063479c93ef885a3b4a9f6cbbf0bf23cea9f5c4091e614e9e2a693a71c9b00040068e4c9bb73c8494a8ddaa7d30b5c0c153e7a4ca3c8a9edc18502594c3e2fc8fa38e4e3caa39fc6fd062e062c39f455b8ab63e8a632c3bd07312f4616e809303052eee25284a918c92ec65dd930e96e72a841738a5685c72dcc5e882e317612da65b982ed05ce2da27fcd0751dba04ec7fc53d9a2322eb27bfc13b0282050c7bf52578196495a489ccdf062e339a487c8f112c9237e46f890f135204144d3490f8202040c56c48df9226237c083890ea7534ea477f53d1826e04829e7c33724d54f2e21c93ca842f18c410b53cb9de215c4015839ea793062423d8120a78b3a3473585511bfd4efe23d9374a6530144318834126510ba6318801d05d14e9e125920a9ae323d447f810711b935269ba8ac18c5e352454b848d15813526317848909222a7a553ca9915921234553497b9ae2398c6a4897b26e94e9621c839e9cdf4e942a6854f1cdd4e96701854b1be126de20690168027004c1c4492b91da27a408289b691e323c449589baa73b133c2698994982314b4608539797222f241718bea941728945058a6a8103035c040539581ae01fa971c05525c5463e1dc853e9f3744648c79112906720cc7cd538f857a0aa2899c5cd22654e3630f86290ae9408e837813720452db61348b6c9ea30bb47a84f998c62172c3ca4f559eaa3e629c5c7db27714e16793852d1e614e060b381ba897b1f9c25e8e78a5bb193c29092dca0cf17248335379805600a413c535b8b9214fa8afd15f26552f1616e935a939b1bd426684c913951bd64e684d71789183633a86f484d7163c30640ff84d603fc13e536d8c624db248cc22924511f4696587d091c32464496810711c1491e31d9247204d35e602b8d7906f1466e8cd8abaa6eb11b4549536d846a07aa9b5c60904f52796507863113c94d96318862f0b4d1e863be87a0a6b735cc1974df99bf241328fac40d01aa47d28ead1d50a5d4d1e0e1824303f54cfe921870ea67b1b3c0375329881e0dea990c3e1230303542099180a63b0ee41e18e5898eb24a40ee8982937327b408289b898e331c42c18c7498db16242c68c6c92d712944b5499b820e266a4bdc47b08ee399a4b9c97312f625fa98ac653055d3d2e28a85d30b123d2a989c2a7055606845aa8128a60b0c642e89314a60707743a252dd8bce15d26b4c01d1ad14b4e2f38c2ca587172c2a04d9d8d523ab46ce9034a57b179c81a52a7887610cc8a252a38c9e179c2bb473b862e091439d52998d1605fa8b9c1c522e51c363868d189b9f40d46e78eac8f3f18fc3cf8696a3b3037c0c491d881a30114068504b809e489a7a7c2f104da0b025ddcbbb20963d3a600c5c90a8d2eee0b68f4e96e730045dd82f116e53a4e2128e92a52f11ec6bd528f806e0ce4201939d24ff0314039525b8bde17c421d86a4a47310ac1ce46cda2260b8c366504f8d5a325c3524f5f86b214ba7a9cf5302d605947af4f539ea605b48274f999f323cca917cd75003e01ea7cdcf371f36059c7d4522b9f2e) (ReplayFast.packedGroup 6 0x8400d8275057e376c06e8027002203cc07b8f2107fa3c8c79a85f70a9215c47998e53097a354c79c4e53a6be0e122fbc2070bee0c149b14ddb80423ca41258f3d002210bca064d458022497494a4ce982523c824edc3c31ae919ee3478f2503120a0c7958011026e3cb41498f2f285219ea45ac01102510a6e13980f30535221606b92e690bb0f749ca47dd8196050c03843d3831a3c920fcc0d900fd048609c8f3681cb0e841ef83d51e763514798401180223a447928ce91e6e0f4c38381f91e42039479983c50241039609c80e51e524f2442e87dc83f322d479580111d22276c0fc8f3b01ca3ca405b81a1024e3cbc79391550492070c00f888503f533a645a8f2b00223a441ed939493b71cb41e9c787024207e479d80111d22039479483a107b60f141e88f371e663cc42a7888308ea11ec1e98f38916b07e479d80111d223c940728f29030a090c067812107420f6c1e283d11e6e3ccc798854f066e44ac9a884230e5a3ce43c381a3071a11ec79048858a92153c89d8f32824300440908e908dd70f7405f80b704be38a422986ed23c10f4e0d18f20864b108c1e98f3283f300448e18e90824302dc03f401181ca3ca402f818500223cec0908f2f034206740d288851e4a3c8479192811e72032c04281f9064a3ccc1e98f2d1c924aa47958f31048600dc8ff43d3884e107c79e86eb1e690c960908f2f033a3c8c0428f250196069479c81a11e424a0444280e51e520614211847f10fe1eec8b38f2b0daa3464112c1d31e4d07e61d083cf07863cc47998037116a21fa090c0111e7603947948185017e02dc12481211e42066c0d18f231e723c9404280cb03f2089479583d313b61c5c19249db81ca3ca402f818525aa02ac79a842708463cf479983c30dd70d1c1cc43d3862a38a2112c1f902423c8479280cb03463ce40088f3b030a02fc05b8317044a0c960df85030a0a114c1ec8f36844b07e40908f211e4a032c0cd8f23010a068c79c80e51e52092402f81850e2e1c740558729084615249648f3283f304847908f250196066c791808503463ce40728f290492004479d805f030a02fc05b8d071a0a33a41ec8f2d08a619a428194411e66108c0e0871d03f23cac18b8169037907e61ec91e1017e02dc229832504be17346c94121a86e039479482850492061405f80b71a0e34140fc86eb02423c8c792819f0196401c79c8e331e5611dc23f8f2d1e4e39a41928f371e6608dc1e08e9483f31c148e780e51e520a140c293af03f203347938f2b03a708947344011802205460658f24802300440728f29030a0544799854f075a44ac1248f2f110a21748ee807482a303947948011030a341c68281d31e6a021c812815107a633a479e88851e5e276c79092af0052394c79649db84920a143fd8549256d22160d08f25026e3c820a8d02503a63cd404389db1e72004405f8ddb1e6e054469a91991e61054604380e51e52017c0c280bf016e1b3c36a9259240601e496a871d1d82090c79781a1033a22147928f211e46114c94084c30a06054436681be9bb7039479489db1e720ed46ed502583a63cd404380e51e52276c79c801107420f0479b8ce91bb701d4367925924063b0479781a1033a3c847918477250240920e9c0e51e5200440c28ccb0742074c79e85bd22e9074e12593a68247074c10c4011817e02dc05389db1e72107c79a801107420ecc09140119bb63cf405389db1e72108c79980110d9e107c79a8075287633a24edc0e51e5206140d181a51e42276c7974ddb814e02c40728f29030a109ca1e8f39034606946ed8f2ea6a302c40728f290a9e108c0fe8f390346069479087dd850a3cba008d1f7240602c40728f2926a215240fd81fd00224e1479082851e5e06947928f390fba107c23b8f3519960f0479b5385817e068c79c841f1e6a0d1c9b3c5bd07f94d4605380e51e5206149a88f2f25923ce40d18f2113b7276c7925351834a3ce4964c41f225a3cd2959c3c1247148560678f2490bb06140d0819d034a3c84940885d1e713bc60668d18910b06840ce8f25110a3c82072c0e5284a3cb2072cef1242a0392778d1c31e764d9c7788f3d039a4e1238fd3f51e5d03967788f3d1e42061474883d31e4a032c38f8f3701ca4b248b386d500ea01bc1da83ab006a3cec79993511e4d3bc679081cd1de24acc97ad4371d214ace7908f25027239c479b471f9d2204dc38f8f3d039a3bc238fce91026e032c0c2943d242a4bd40008003006a39b479382470e3e4acc79552f5826e4854065818527f601bc00592f4a7f70f4c02d81850196485467f91ff1e4609340ce8f2e81cb3a4479b8ce908ee11ec79c8f33033e03947918f251e76032c9a8921519fe00d47935385a84e4faa9b3c0b726cd470e05b93fc9de308142af8f3b1de23ccc10182830a92061405b93fb23863a441d680e51e72108c9fc8f2108fe50d48b4d169024103960d181a51e42039479251c39e7645548e1804918824e1448353fb9de23ccc102855f1e763cdc1d482030506152405b93fb28723ce40d18f211e4a039423d93c922aa1c1c025878711063cc2a1ccef11e6611d448053fb9e6e06840d28f211e7211dc48044ef88ea41ac27787a30f050f4e1e98ce99e6e050c79243d39e4a04dc7908f2d07a6509479443d3817e50fca1c8f3b026e3c8479686692882)))) (q (q (ReplayFast.packedGroup 6 0x540028391023247fa2abc1911e4203e479482951e5a0a147248f2e852b047c799842503223c840c78275010a03e479485510ff5070608f8f33084a03e4794855103223c840c7808504ea0a0c3fd8121823e3ccc0c88f2101ba008400880c3018210b42148f391d7e3cd207cd025004e03e49fa820281f303e479d8121242a3cac42e8d44824303e479d855f0d3a047c7998f3d084a0644790818f010a09d406e80210022494423f8f3902421be4795412183223c842a48f2f01f23cec2af8f3d0d3a017408f8f33084a063c13a808515560374928847b1e6e11fc79c87a7004e048415f82112382171c2d492a70bca00443478d0c82430644790808500ba38bc79240f98292047c79981911e420084008858101f213b4090841b01821c7c06d80d91e4a1b3c7958e912406339409b82830e1904860c8811f0292160407c84ed1e42063c0428f3300ba09d406e8021002202ac0e086cf22ce1a746b38f3908761c7c06040f9987e4e342ba862701f1047e0c88f210f46048479480111f460a54748811f0aae152413a8029242a34fc21c916b074239349054d3f9e7a17e479d802913b5048634e8120852b34fc2ab802100220e5414a4d3f8052006c9ff411f823e3a4420d802100220a5606c80c0823f06447909437023e029c20d80290529047e014841b01ba02bc0c88f210d9e480c08f916b00220f041e18f3708ee3ce469f844909fe3ac448284890922258a69fc41b00421f3e00880c08aaf00a469f4121885600a48b58191074204848b386d5078a3a443888f2b0f9e4a541dd83c70aae3cc23e7d21500e904860c88f2102421e8e0c48f248243064479080dd023a4bd41e481211e491c4600887268d3b009ca184557a28e3cea280d2150aa23b549f68f26852b01d41d0916a8323004414a81911e66140479a869d1e7a03cc07880291a0e34141fe85bf0c5a4c3c79d8561073d064634e8f3d0042004414a80c1018606447978d531e5203bc79182750aa210943d145018d3a3cf40108011052a030406181911e5e354c79480ef1e4609d421085011e6615443d145018a021a7479e8011052a03cc07880291a0e34141cf864f0c5a155c9878f3a8a031f3c799869d1e7a10840108011052a030406181911e5e354c79480ef1e4609d406e8029073e152438885011e711f3e34e8f3d1aa63ca42a887ce8d3b1a7414a85f51a0a341c07880f31bb616f479a85491cc21f3c7994ddb8d3a0a542f947cf8042004414a80c1018606447978d531e5203bc7918275083a1e8e3d181871e491e8e04287fb0506342a388c05f010a064c3fd81c105061c4418982bf1cf11a760108011052a030406181911e5e354c794805f01de3c8c04280f301e209d406e8029004e341c682869d0d3e18b479c81930f463cd420f84c303821bc438885dd1cf20afc10c85a90a421f3a3d1c5b907f90a5614a8d5301de13b43d18d4582a23a423d1cf2308523cd42168f39098610ac79e8f25019e3cac3d1885d0af11e8e794842b1e66154455943ef9c923cb214ac1911e5e0fbc796829527b50fbe21480ef1e46021413a841b1aa63ca402f81c10e221bc42ee81b103223cbc06e80271e6a0fbc10c82bf1cf21e8a1f7cf350836021413a805f0de2177491992590b523ad41f784c30f4710b479c43ef883600a400d83f107de0cf419c83ff1e663cc41bb83a1077e0eec7488d4500e906c620d80dd004e10e421d84351e663ce479a84c31cf20cf46ed41919aa63ca402f80ef1e4602140788275004e0b840c881b109da1e8c20d8439087610d43788f331e723cd42ee84c3067a470c1f847a3836213b40778f2303220b846a98f29010a03cc0788275004e00446838d050f4615247308f331d82435c2d485bd1e723cd421184c327e5435e86b8ec08f4706c43d180ef01e203cc17080271d8200446838d0521af435c2dd862ca1af1a6c28047a3836213b40778f23010a09d40c88d531e52017c01480f101e61e8c37885dd05c2009c79c93671e6a130c76085a90f9f0fc419e87ce8f471e8c79c84230f9f4e9479947a39a0e34149d28f330f46107479a47a38be217d42dc869b0c5913b60108011018649ea0d8c0ef1e4606441708d531e5203c413a80dd0042009c0088f3d2256030c060842b085a3ccc79c85510d2206c43e790d6836310b479c84291e6a130c05387110f46053c27681b11e4944ae79e912b01de3c8c04282750322354c794805f22762aac3d3802922ea3ce492e85510a9a3ccc4ed8f3aa4bb1a4417080f101de09d401390d7a1ae470e2d48ec0a2eb44ec0148da51e6647246a98f290aa203bc791808504ea064414187faa2771094210941ea25700448958653025944ae07782e101e603c40138d071a0a18b42908ec184324d7c1094d53a7f2354a2b9c56b0ae618b26edc3f1057e505a13ac0271bb609d4101471f81b23c947488137075a01d213acec11e7a1c7c79982751bb603740088d071a0a0a0c139912b0a92179c2f4856f01e63c842808f391d7e16f479a512b9bb6409601382049d83376c0138203049a4094797471f9bb63b0438f8ddb00520934a178f3ca04b4fd46ed4ec19bb6354e013820284eb376c0138275040517de73c8f3484eb376c13a8f3d049a1c7a13ac42f004e08640108ddb0052006c0138d071a0a09d42fb82050adf15a42b745f78052) (ReplayFast.packedGroup 6 0xf740fc41d3a7ce06de0cb8199284106c600880db1c9d064615f915081eb04dca0440258a36151200cc02501b23a4407a8f2b1e7610bc79681b11e52090c7929215000e00440e985490aba3ccc0c88f3707b219a42d380190d6e0e9c798853d1e4e070c0fd91f70d9e346409b8ce88033001c00c8f39001a50120c8cf3b0aba3ccc2a4802501b23a4407a8f2b085e3cb40d88f2904863c9490a8143032201d439488bf0d9e1c74057801923ee06dc79c81fd062a0c5c1418d2b1e5d074e01280d91d2203d47958f3b085e3cb479292150bea1a3c13a89fd1e6e050c03a86d50e3a23ec1e183cf1e663cc40e98f2f1b0e3ce400c818d0a0a13ba13ac3a1032216943348f368363157c10485f5052e19ec7904025885e00440d880f51e56090c79d8f2d1e4a48542178007002209d479b83d90cd2114c2d285090a92157479c8f3300320634012847f19d109d679d93fd1d223c9421780110286204406041d38286062c18b81b78a0e06fa0d8ce4f1e5106461d883ab1e623ccc2ae8e2281f30cfc63240f59e7610bc6838d0501b603d407c8121889e3cb408fc0db1c52383c2e6825e81f3157c794885d1d2215241d083d9079e3cdc79880371e5a39247928f2f0fba092436781d323ee46b479340f581b610bc68291210bea38a4788825e81cb0a0c1508e291e5e0c5444540b5800e22d2058c3ad24d5029e0c692d480430f0c79d8011261d00662118f3307860c9200ac00d1e72108c799841f1e6a0d1c20d8e3f1e4a3a4409b8f370a0a2412007c0db24f500367928e91026e003c0068f2b036e029c05880671e523cb405a8d05050a38cc793825f046e3b82007c0110df2003a006c137014e02bc003801100ce3ca43e9900700320a0c79780751a561b5418a871d2846140c006400f9e4a3a447958137014e02bc20d800f1e520054797831700420a0c33d80e50a06142436e81bf1e6e17d4001871b0ae2157c92c8f3324261f72072c41b002213fa010ce91026e1c3479d855f041100567928e91001e3ca420d80110d3e13fc7928e91026e004428491251e6e361c2b8855f1e66484c8e5400f826e029c05780b1000e00443e9900705063cbc6958315001a140ca118d870e3a1524394400d8d3e106c27f40078022341c68280210052047c79980151e4603d407b800708361094211841d1e7a3ce479a83fd07ea16e4316869b17e20b1a003c00d1e72003c08f8f3303223c840108011085a3c94060818901b23a4409b800708f63b4c79b4007823e3ccc0c88f2104ea03743c08007010e0e9c79a91371e61003e010801101861bba006c027001a3ca4a18800d1e5203940c88f21032e047c799847f002a3c8c07b80f504ea03740138d071a0a359c383878701f24944043800f1e6a0e4416785492382081c2df82a30c5903e6013812081cb0034794802701ca03e4090c1210a92081207ccf2f01f2047c79980dd03223c840728d670e0e1e1c0068f29032e11fc00a8f2301ea09d40139251001e0e442a481b1040e3cf415486510d22231a07cc11f1e6603740c88f2101ca359c3838787001a3ca40cb847f04ea03e4a19925081f3005479180f71a0e34140e7854902410396006869d1e5100360c88f21001a0a140728f2e801b047c79980f91e7a15440c88f21032e11fc13a80dd0242003492840e581ca3cac07c84dd00220a0c7968321062240d415d41b787de3cba07cc1b101f23c920d8c029036103e60728f2b09da06447908197023e3ccc23f827501ba1e049288137236e0a1474888851e5d03960c88f21032e047c799847f00ba09d406e801b242a03e47488f25052a3cf40db87810de204e43c38f3701ca01f20dbc027010e3cd40db82f58b7a086214ad21503223c840cb811f1e6611fc13a81c18aa200920dbc0151e46047c79981911e42037415f82cf1e5e0a146b386e922a103e690a81911e42065c08f8f3308fe09d401480250aa23cf407c81b1810e3cd421a936681f306447908275032e047c799847f01ba50dc3c040258f0a449c1c84015823e3ccc0c88f2100ba09d4042818f01f23ca414a8f2b036248542a480151e7211fc21186f10f0e44041c84015802a3cf40128f2f0d3e008400881c1036e0302012c2951e5603e479481911e420a1401242958042004465481c1802a10bc79e41b1802a3cf4217811f1e6606447908011002a3cf479581b1050603e479482851e5e506479c847f0042030490a818f04ea021402e81c10de21d9c96d91d301ba00a414a868f09e2130c9b38f34852b004459283130b7a0afc2fb41c183223c8407c8f2903620a1479780151e7a047c79980210022106c211841d01823ce479a85bd269906c679580f91e52047c79981911e42009479781b120a63a443e98f2483633cac0128f2f242a005479e81911e42063c042811f1e6609d406e925108fe361c79c4025a42a005479e80f91e520644790818f010a047c799805d04ea0084008802525b62aac39591d30f1a0cc423f8f39036203040db868f05ea0c5c792402583223c8401080110836030406c8e91200e3c9200ac11f1e6603e4794855103223c8406e80210022070400a80c3242a04840608f2b050a10b42148f2f1e5a3ce479a83211ab212f200ac11f1e66109407c8f290aa20644790818f010a017413a8aab0de2473c3c382950aae3cac28080251d22)) (q (ReplayFast.packedGroup 6 0x127e8ac904c891316b43df82c087df03a40ad4145820205149e692fc87d315fc2bd85d10b02149a1e9cbd719710e3e1c785830b1629fa1c7ca810b1e2b12005c82500150cc630786190dd9053e01e80c702ce4a240a74325859e1c4a188c04900f90b1e902854285472ad42898ab0852b14642cc937e850b0b740be4237870a4c52112c6391545044e0898225094a12a4627422788524742112c1131916044c24f8c5483c732042718c9c832b06544be8963091225ba0f0c19f09f1074e0cf8160838309bc62441b7905220ba0cac1911492256a0c8c49d1e1905664a78951093a254a0a8c61d0c560aa2090c6b305b60cb2072c64d017b363c15440698b9a113a033c06700d102d675e8ff8815f172c2a240a9a17e0a14823407586a60f8c4fb40658d06106406a809c80c7043c0ff4021819e0a5200cc16d0e75005616d832e801b06740bd400b8f121c82002c2d70009001e0698ea6800b026449e40038b8a4512000c0010506002c8a98f288003002c79480b51e42018c7488f25026e000403280c3000e02bc7958247048a000c79e8f2f1e6600640e683ad00ea00143678cdd1e45002e79680b51e42018c7488f25026e0194061800b1e4e00d400082491e5e090c7958321000e097411382b3050633fc79181832575002e00082491e5e090c79583212825000e00082451e5e091c79e82431e524fd466740018002018c03280031e6a002c79980b51e42332c2248021002a3cf2001c0b51e42018c210841f0005002e05a8f2100c610942118003801a3cf2000c0b51e42018c7489437016a3c843d1800b00023ca405480b51e42019406180631d22016c8ff8003006a39b479382830fb502a60328007010a3c8c0e68005a5762f449294001816a3c840318e91286e02d479080650186018c74880a9062a000436a871d1e4a062492b84d3037d000603280c300c63a4403780bd00020012054c00b016a3c8405487a3000902f605a87a31e4100160578f2b016a3c8403280c30172018c748805b015648cc8ff87bb0d9e499c002807503f60e841c38549073a3cca054c0b51e42019406180631d2202140548f231da2477a057c0db00c9002e05a8f2100ca030c0318e911e5e0654792813700164ebc794400ba2a6002c7974011823a477468c400b80ca50b405780851e46002c14180b51e4206540318e91000e00447928137062e0474360870502c60cc40ac40af850602d4790819500ca030c0318e9100b602ac9198717241a02d4790819500ca030c0318e9100b6001c00880db1e4a3cac67283171c5e3c8ca08925680d30714937406580ca3ccc21580690f9d0196003801100ca02bc0724065817a3ca409080631d2201941218151242a1adc1d58f3727e23c920a8c0070022039609480e4824315442a780191e79039603280bd1e52090c0318e91242a3c84072854902423cf400c831108460032090c0631d22019405e8f291e42090c90a8e93084a07041d083ab08fe3cdc79c80f58a12452a072cf2100ca02f4794824300c63a4490a805b01ca3cf42a88425038221842f087fb0156001408c933c81cb3c8403280bd1e52018c74880190a9e0eb443088bf0fd200360068f38817b019c00892111e6a039405e8f3281cb019c0088702817b019c00880bd0dde3ce205ec06500c63a440038011017a0eb400c8f3d01ca091c19e841d010e48540318e9100b6001c0089233246203d43f383ef072103d6123921500c63a4402d91bd0d9e001c008854925ca3c9c68c8f2501ea507205ec41d010e019c032921500c63a4405e80191e7a091c0e986bd17fe152401a92e51e4d03960db8197280102f603280631d220044060842f1e7a152c12383d30fe10196795801100ca10ac5e6406582a2019479d8d071a0a3ccc05e80191e7a04841e78f31066e018c74883cf1e6200dc1ec8f37074210941c587870db20a8a05ecf3300ca054420d80bd1e76018c74880111a0e006471486f908523cf412f8f391e6a0b640728037006a3cc479383cf0a7a08dc08a85a681cb38a40728f29044a4d640f081e281cb0cf40318e9103220e443c191670ec6454c14181b701ca3c849e88f2481cb06dc07282a1049a3cba0c8c007002206420f1c33d0436341c0e18f9503c60e8429585a704563ff2151c7dd1e49054697b8f2900ca05420d8c5d315a9054600880191e7a1544192406580c63a44003801100ca15240a88f2903624b941638f27006a10ac799854b075a3cf4039843508761b3c79a8f390efa41340c8cf2d08fe501ca0d415180ca00442a6854f1e7a34c479940658322217c796819125ce018c74880671e5201940a88f210b02001c0088f2f1e7e065415193ae8323064479e8011071e3ca41f480c0871f018c74880111c9e106c3888f33085210b49fb8f351e7212f43ed8f2702a20e3a25ec0631d22021c1d681b702a21af21c7c0631d220eb401a841b000e00447ae80731e6a1b3c219877d1e720e3ca1a83efa812506a1f4c24b00c63a44008841b058e0c44192c7271e650c461d686b6858f018c6a242a3a83a3c920c8c011001d018e0c88f3d00c6004406c927a832306448d38e711e6e0a8c16388991e4d0b1e06c93ed07d10a8e97c85d103fa06442bc8f3b28564faa14ac2472465064621581fd1e764fac008941482b306440ac427587961594934839c83fb) (q (ReplayFast.packedGroup 6 0xaba388c1af09261c423f2d25b0d4505ae0b587e485330a64753906102763fca753c2991dad3a860b0921c9d2713cc27a896c9d234bf407d93829cf309bc18291af1b1e4e3a3d6c5d3268a1eb49c447bd8c8e1ef25cdc24f197118ae9bc834a8c4f189c3158b9a9cdb06748f084152531393e0ce817c91cb247447246f992be13d437c485190a245723b4c8510ed1258e428896284e72144139482990a220a23e7c8510f9d0b1e42882c68a4f2144293400590a20012726c85124213926428926e801f21440074bc590a22f12530c85114c138fe42892049c5f21448274dcf90a2373a6b9c8511ae5325e4288c969133214444c4bf190a22fc2590c851164125b6428896c888b21442224e2390a24c92709c85123691be642886f8818321440604df390a24492016c8510059247608381031239376e04d817e991b1e9c37680228e8f06b408087468c8714443218c8c9b1314c43eb4d678b9a45ba6acc8510c9e17dc8274c2385b642ea53dc5cd1ff908fe8cf8253047d29de53b84c914f5303616c8332980f168c66c4c05981a301c2648c04981b132c26a8c0c9837130c60d4c199846123460c4d538fae4e226a2c5f906312cde59b848d16691dbe18e876f271134fe2f3932e9a63171c3464d2b8526454a008c0cd00213466167815c97f308045fc4b5396a604a2402c5831009228e19b8f9490a34dcc451844310a1214e2c6930290a321444294d0d8d660b6c1994d07820a3eaa682c4dd12bd33fe09b8131199133a608091a299cb093c7a647bd8232099c3de4cdd9db63fdc09d906c999f174c9c44cc388ae11ca660c7b5265532fe32a82bc96ab099c5aa4cb985ba026c2e68240996b0b742e58fea90a313544284cb18d564ed2654c4b721d1327625b81b69917192c33749f39dee4dc477d452f8a22160c297414b89ca13840a589f2990f18a430f86250c564d0c2bd4c85a7660c6263bd1c91a163c3a632c36b26b531562e985fa989f147c0e285409893466c517480d9c6a202e405858d1019202e4058a8286eb0de41ba85c9277107be0f7831093fb065c23f916913f9292604180871ead15ae316856988660d32278c6391491065608981948363176c0d8436388de12b213ac46f00820d8a0f7d2e5234e07140f7855f0ad246820f7c1ef04ea15aa0f7c7db00924b940e284f103dd15ae97291a7038a15ac8d04aa5891a12745524c3f943a094c538410d9b1204342a246378c6e3d2a613c92b18ee1e6a278c599104110d621a8f7a88ef11dc2784c0b816e02fc2294bef990e32d25e8d119223e3fa25ccd2ef055d2e3e9f08a389267440c84790b0925b24b45c78933091a24ba5c7c48f094a2e62496c92d170612645c7479b8066032c09e806e8f1f1e6c3c74bcd8d5a0bec00a49fb899227ea5cdc34b0afd2db653a836b0b492d5631d91a2969b179c8a24b498b324ee2592c36b00491d8e8c0876293df04e4750490f85aa0b6418748f191e2243c4f78101169d26e6986876a92c7318c9c949298786463a48dc0c51c25238e97688e3123523be47789b9020604045a648ef92c623bc0838928964716343a24ad59f5a3d0c8024ac589ae267a555c1ad16d909ce31482732725238e55589cb020a238a555c107020224d2540c1d7249d29fe30f86170c4a18ac0914a498c7618d45cd47fb97ae32c236cc1870db11cae37687fa8d37160c39544a9830e1a6a0c8c4a9032127f6211943492fb0b6c64240bb8cf202ea011c52b0045087e295821e92df10749d0476781b61d9a4afc6b30a1d096e06d825a92af148495149538cee462a4a8c0c523c9253e018927e928f10a485c4943886a407209ac13520ed24f623a906a92570594820482b8caa20aa2fbc6ab0bed249e1ed853291f7170c6f948c7833646fa45ac6770cea186431085ef0af610e42f9489985ae24f2445c27316a902ee33f80ba910b03347ae485f826a2fba415c6351055217638989428ed3014c3b446d9818e4e02278c18f244507de02f86d909e207dc8ff46d98f0e1b64037482f859e02dc60e8c2701d22f42414c19d018120962de917a90230e949e747fb894e173485a47f18c964e2c9b747e98b364c6a3f3c51924fa15d23eac26d23251f3e35982db247604823dfc0fb27b91eee62982408f73176c38f47a78b9a47e23d1c59727311e860ee8ede8f3717542ed8cbe8f1f33042e98cc28f13408c77e4785a0f640c409b8f0a8ecf10bc229476384820b5410c473b98ae12944b8472b8a223e243dc8ec88e53175459147218bea170238fc7d50bf51c4e389849512ad1c4e3898499094a302a389c945091a251a388c11902891c3631786b126611c168288d848e07419480881371ddd1bbe29d85a28ddb171485a40258b860092372c6e5011d14c60ee87b5233e4dac29846e9a5c2485a36ec3d908951af60d2869f1b751ade0c481ba8d3b04fc6af469b827a41fa33dc101020a273a2fbc64f09e617b435045e586d630020eac6430f361eac0ea45b98d5a0cb22d6cfd31f7a3e347578fa9200e3eda280c50109022a2a2abc0551fe20de21a5c34b22d5149e013802b24da419c1bc4481890214041ab8a7e8a031e3c24044ff925613fc0818107124d13fe4af8101169113e6359933089e3108c23f8390895b108c282847507121e8425644ef81c240b2276c41f251512f60bf804d02f9) (ReplayFast.packedGroup 6 0x342c1964e3fa75a283a643cc871e6616245624c879e96321c7dd883c9913283c18e8a62990f163476d4bef8b1a25aa5b4d00317dd0b8e5b482e2989f185c6434c359886302661a84cb18b50fee1fd8b8893cf30244f341e383c6138464449e79e7e279a604c4d709aa27725f0c35d17c126f64de8b7d09b226fa4dec4d709aa26f2602c2b902412fe631a8694973318c42e4860c92cf13244b34b5b85da48da05dc413017615f2590c7430e9e45fa546cb8509962df2480cb5b145122d631d8267020a1294985482ba5fa2de40988f44895712ac250895c87f713245cf430989aa132c58142ab85ba4c1a139d3d727c644120e4c4f3018107161b4935a82a33cbc15583fb04e6054440c86310cea19440e4860708861aac98382dd1079054613981c905560544182830905fe0fec32886751e5e18c432a85190bee071445a8fbb105522d62c085190b9614fc31886e9053a2fc472241c58ca219d48d481e91642071415e931284e72a9479784b11e5e160413985cb0a3214fc0e482ab02a20fec32886750c6230243748369053a019c53080eb01ee0a144f14273954a0fec0e481e9038a3cbc60a8e3f23520aac328858109624ad20e4c2ab02a20fec1828f2f03ce0074108415187f60aac32886751e5e18c432a858102a220640e486070b96318c1398205054e45bc15e4607982a46a40f484630395084e3288b9922c5072640c82ab0ca2160400f80570092181c552850910b505461fd82ab0ca219d479786310caa14640a886ab0bee3c9c3518b530bce07241098bf10bda0af41528e53105725b441e45ed9ae60b641974213982a46a42318a6083930aac32881510d561a8c2f38f2f07f600740f3821282a33cbc28c83fb0556194433a86310caa160425a85ed02a222d429f882b057a072463189011faa39244a4c0f305512406797858104e630220e4c1e903920804153482b8b02146445a853f0ca219d431886ad1e56458c4158c6305b216e44808fa304e60a6c7db9314920318c4722828f0dd120ae60a81e9039220aa45ac6510d06172c3528c15235207a4590882b84022e620a8c5190ca219d431885811f764d6c3748369040229840f4802d01e605446b382bc8bdb3cbc28c82ab0ca219542c0801b00ae012429f935b0d061a2c35185ed08960f8496b8451065e4f2c05b89488fcf013c029818287f71f9c79788190b020fea3f3cf2f0c6214646028295055619d42c08c4106ce29849dc85c90d16118c8ad80f702fa20f2374c51926de0cfc95a45e58ca21f922bec6b322610aae79785810556206479a8f3312121294082882b0afa075c1fdc5e50b120eee54d84d515190aae1918f2f0fce0aac2e58c15235219f41dd84631fa90eee797826f0fce3d2c7dd81d71276295437487cc85570aac191c3231526126447f4323891a129448042ab8ca61f9c7978f4b262e015c318836716421604191865505560af445a83bf1f761e5433b8b7507f60eec03b829326dd22d698b836700ae14643298631182a07a46278bf926de22d42318e6085573d2c797931706ce1f9c02b85810ca60efc28c86310556388c7d484870d76298407580f3036e23fc24689009f53194c3f38f2f1e964c5c02b82ab1c4616041df8f2f262e3cbc1b38fa9079a2dd27d4cf2f0a32194c3188a6101d603cc7cac1ff1e5b23fc264890285574c5c1b380571642146432986310b02313c5fc82a7055622d47964f8d89ae265a7a5c59314ed1f9e7978653064616046028c41079a1f9a076c0ed15f520f641e8a8509b226523f3d3b90d06310453a850f07721f9a602cf2f0b024ee42e4859318090c8e1918aa49e3700ac78d49638b96258a79ac589146524262c489089e67162454d4f1b8052007c8d485cb1f452a962c48f4b157920662c988188d832a9479a43239e5e0c8c258cfbb18610c8e79785810a323ea42e5853f06460da460443238caa12c424d85811e5e3ea42e58f8d16ea146496181e718c6194c3188283005a298406e80eb01e603dc7ca82bd062a13dc799908520be3f8c8228f1b02ca1b0218fc31f06453ea67d48f2f0b9230262c98c089f533cbc2c093b90a3214fc02b865303d246a47d44fb7a5ae4b4496b83329f5b2a847d5c4d713493ea662792b48ec7318c2a38a750ec53e8e2c08e231c7e14fa7cac4f7036e25cc87e43bf877e07bc9b74f8d862231ec2a34f7b8ca20e147944f5798a2132463f4f278ca20c2427a86a492d73c9c4b58c509e97131c2678c5c9e7f136461a4c9b803602825f7cbef19353cf625e80a124392eee5dd89069337266c54b4f3b899213545434f39a2da28b211bc26f05ee129c80f8fb5046d3cde26092188ae70e4c23185729e6b2a4c2488a969e67456c5fd89729ca709bc7294d5b84de356c729c0bd1ca51cee39d8965891a12644b24f31834a0302797c58d1e453cb60d08b529e57458c21d8c2c9e531aac137830520320abc27a8d8f0252009c9b14f27893212344ae4f25a51a491495f4f23953213245584f2189ea37ca788c4c917953c369ea8aba9df7363c1574ef7840231a25e2c43b17893b862f680c09dbf0bf40604edb9532341626b899c99cb18d468282e119ca3afa76bc13123b13b4e16e8dda9a0f12946834ed182323f4275fc6b300291f3e3e7895e9a0b34149e145e98bd20302757c5e9269e10c48a24ea79f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x471c4e9495b9016233a49fcfe5154a3c72496cad5027a04dc7c8492387623a5a48fcf551d2e0e9c7a98001123e059c7cb491f9f4a0e9c7d344f192f213c21bcc02906f124368408f13026e40ea485cf431d9502a688480a917a9241664b8cae91fb363c152449b893643fa1bbc05706ed225e3588c8a87ab225c1ea48ed91da15342a790f891db42a42a590b291bb332c2ae8eb4906f421c78e8137208d1c7e26b8a0e8d7f03140658f5a8bc3431c86283a71de9176601980310001175e06581be89e3245c24b8b14896310b428744a58baa1c7a24ccda1256e40d224acd0b2392216a1eac3d521d111b65218119152511962cb931a88c3135c4fd43d59e0a0e9c879439786660cb43f1831286772bb42648aea863b26ec26b8b4e86132664264899485d7273c2668be485172e4426b89c885134a345b341fba6a63bba0f9c1d7248d038e26b80e283b72cdc2508495168106ae4808ad882b34d4c73f824082372cac2678b2c81fb0bac08d828881c713244e8403f8b924edc6004017802e2ef407e401781fa1954496863b052a19643f6919f01fa005c23692fd15f1005e47f801701fa0a5407184a509322c0431d86590fea1dc43f6919f007e2be207fc30915f9038e07e84a514c500fe97e813f0639005e0ac80fd052a06ac57c863b0cb21fb48cf8267248e4bf40eb801710f6172c75e8655106e23a45a4846500da23b200bc63b0cb21fb48cf92fd248e00fc3f5874f04ce43443e3851323d242f40ed80e309ae0e5c07f84d9099a0cec35f801708c21dec24a835e8357056407e82950932129431d8b4113c2099c674415981fa2be414a80fd035618ec32c87ed233e4bf40b18267204e1fac3a790d101c607cc318815905ba172c0fd41f388da2572071c03f0cb21fb43e3851323d242f40ed839701c60cec0f98d5e82b3056448f849d1245056631d86590fda467c32a92fd1d22056423684d112b507ee306911d09e106ae07e84a509322a4a07ec0fd149e03f40d5890a83b3014c0f641ab81fa28d414a863b0cae1fb48cf8fed153a03f607e8a430992291a07ec1ab01fa0a5431d86570fda237447a41ab81fa0a5431d86570fda467c73088f681fb03f414a81ab03b207ec14a863b0cae1fcc364911511e507ee2e582dd07aa18c431d86570fda467c486860d120a134447e8e9111e9076647c81ab927e12c40fd80fd052a18ec32b87f50ee21fac3a787f30d921fb43ac919f03560f545148a3916661aac9438b3c8357099c8138fed230621546448a0f03562ecc9c481d9199e0a2c2ec85d70bc124fe25883d503f603f431882950c76195c3f6919f05ba172c3068aa11fda28e2258c2950c76195c3f6919f162d07ee9d182950c76195c3f68759233e07ec7058e91186107ee14a863b0cae1fb48cf893f14c503f607e89b303f612c24d9c29501fa18ec32b87ed233e2c1447bc98b09ae28a207ec0fd11ee241a48ec3d90b4d23de07e81fb852a18ec32b87ed233e2a647f68a3081fb07ec14a863b0cae1fb43ac919f1ca603f462a821f11ed03f631d86570fda1f1c8f487b526564bec3f5874f233e24ec4d980fd12393c9e9a985330305394e48388f5136623fa705c4a711ed315631d86570fda1f1c8cf8e911ca628c207ece0b01f907ee14a863b0cae1fb43da87f30d921fac47c884f14d6289497d81df18aa07ea46ed19f1cc2237475ecf7311fd398697f8fed132923de47b8b331fda444c52b4b33a226288a47bcf9b11ed2c5e53188f91fda2892582c9b311fe4bfc4ca467b8cf623e20fdc5130e9e18ec1338b0521a207ec532493f899e2ccc7f6893e936744643f5863b04ce2c5a48ec04323d2144c31d826725fa076c58290d10676038c35f8461097e478a0a3c14709090e0e75e838291cb247447289b29ca7144c8af83531035382e88c87f30d9231520a3c14708e503f63f6919f0fd6409c07e92fc970f4bc45c3812c89d703142754d19833a3462643c6ab1e4d071628e81c4949302145244a7f859629fa60cc67f008a011c0c141f7884607da072c2b101c92f0e02d91fe95cb1abc57244eb807a382a0c9c19309d51fc62cb87f089030ffc2404527803a149a277c14109dd2d6e067940e8e7f033c39f4b4ba38a481a1fbc43307ed24de2e18b4a81fb00fc3a7826721a203f240dc81b13ed24d635589008e7717242a046938d26123425289368d2724d424c8bc28c4f187431344f189e2195439d892d177a2d6c3494b178a2642f423386c4954b04cc82349c3983212542508c569383242426b84c9138124265c284cd137d117e480865883f7117c0fd49018fea1dc43f986c904a64c149c448eb84a64afa3ead107099e2c5a392c4d713851ae617887d48a2f0c1c060445d981e03a490e429582a2162414a8a4d02a20a547a58f2f1f76248207ec0fd03f50a5614a858d11d507ee3a7811923260a2c0e1824903f61c9435c851708ba1b12475c655153248f445a89068963257426b88ea87ab17545e842959e960a542588aa5052b3d2c4848fbb0a32321c31d81510b02195415c8323052a196c3fa87711202075c62092c304ba2cf45148a0f275a23fc6448ecd219204f41ea8ef4967b135447e88b5144d24067518b3d120124267998f35116a242214acfbb05b6343472993b9052a49340c1921d01d20442729cc530fce08d611a92489c93) (ReplayFast.packedGroup 6 0x1df423f8423002621fa0e5d387039527265b489c893df4bc4096801b016e455242fcbfb1efe27bc42f813f1d6d27be7bf89ef1d49124e2478493152d24e649c8a52997728441298a6486f3006c1bc49e18c9a27824c3cf711d320e9c7b749719f8a3aa41d38fc2929b25344c3838712e11a866d092b70d4132ce217903498eb10bc2fa491798ea245a657d0a9084642ba27fc8f10bb613fa50bc5970cd923e61298a1691e723cc12988f898c3318465e4c9785c201da3ddc2dd0f7532462f8903498fb05441e9451f8b96147c0f2854498c331846594721885e1c825f7c62f17dd25264a4862c98c340346488cbb09c64c225f7c6750d5244ca0eac5d103a92f6632686af0cd9154e33b85c30af9145628a8552817b09bc05e82d0979b13344ca4b71a7be2dc2394c5130baa09aa03ac72900ea16aa5e2c2d90b712ece31e863f15512e9e51a81dd143525f64be88f28553009c13882a88a532d4c294812881cb09bc17b80e5203d2ca6341868b06652bbe16d82fd065927de1ad8b3a87e70fcc4fb47e5841a0c143f24ae7a47e14ba3fdc4f70ff525f60ee88f492ef19441828d5a929f321c5f847d58cee34c2139c35b06b22f620fbc02306121f54139852b17de09cc29581f6920b16449814273920a195401182bb04e614ac2c690ff0886169a482c65512ee09ce2c68023061209cc3eac49b013612e616e8c52893738a465c43c7a596253a139c27326064e8a162c57f078e15da011c58d004502ee20880ba80470c2459980230972173416d86ad058a359c30b87d501364e0c90e80e9183a126a3eac6ad05f631f499c8bc50d4512e61848023097232ba399c18301d22bea25cc4b900460bec180830916660b6c12f86c1812a4cd48c344b986120b6c32a8ba70045126e16281d30d490e0e2d08e34823700ac3b4402386122ccc08d80230caa14ac3608382887f3fc457d91fc87074e0c04d921d01d2173410d82db062a058c6298afb0222499489f82b9093625f44fb802f1c9a061421f83d9070641d221fd079138a36ac7ba42c58c323e0215ac2b5041e00b208dc11b0caa008c599852b0572126c22287e305f20ca208dc023058a046c3998d190fa90b169818272843f039c9e0402386122ccc10f802306621be428484b880470c2432a82c5004610fc27984f508ba025464b8c04858b1acc16d85c513a2183c25c84f309ea111c64b82c518c110fe35984471ab210fc48244b9888e10fc717421f86122ccc32a852b043e026c90e84b9033e2fc225cd3830d66257c22189270b4e12e45d99132843f2ccc184821f090e110c53b84a115ce4c0c6728b0e95cf121c6728b4e843f0c2435982db165219743f6919f0eb214c45e6821f15de4a343df8ae705e24f825e6c3091666195429586b305b6274422185a717670ae471a4b2986121acc16d86551652087c5784b299652195c3f986c917652bc615c839695df2bbc4538af095bf2b7c5a74bb386121acc59985c5230a0b6c2238443087e3d342fd824f0ba23afc2e0882923ea05fa37cc6f9176500ae0158f829767257c5e68e928f7f2dac3df82c295d32ba45d9816082df05bc9914d2f8fe61b2494d4d1998061fb43ac8f4e99d3240458c4af78d56321c32882c503921a824fdc20d15ed256e4808ada922b033c76b476382a227ea045c1dd01163d9a0fbc91512d64c0c57c4197832e07da1ebc5cb0ec50efe1eb83be84270bfc10948e382c6238a417c82f1a31053e0c3814e8147256c0514caf8caa0b6c3568cae999f117411d857c996f060c0748c1c995f0ae41994ba78d5a2e9a630c2db0d5a318435187e31c8e183c306931099573124653c4d303e1326e13382691475179e2f38cb09933135c5504a89899e2a2264ac4d51629322e31d8b90991346cc1974c6f984231ba630c2db05720caa62ad379069d300635591210d412f961378efb05a12f5e2ed85fa97ab0af487f4bbd946a3d1c51c4bb399361172574c2db1e790436075810c95bb2b7497782a488bb117475045b985fe16e2573cae718422ba244cc36f06ce22623e8c7d112352eae0cf80c096db08747be4b67a2823ad25a6cea726bd2cf65b98a62939f17244e74b378abe3e2a599cf3b162d2cb67a485a48bd70da401f42c58bd60302136c26d05892cae52b84c914b108d60278234962f2a1458ac4cb152927c633a812291bb166446e445988b2115c4f84b0596da009257ed063201e04dc77643098612133426b8a9495ef1aac2f38d3f1bca32c22e3d12f12ad15ae32786750b8e148469f856b1699273e527854480cb273c03242a98ca20aa497786a495ab3d4c9158000954b4724352415d82ba06740cf86a4949f0d1475548fd91fa0b424eec35706b62772164c0bf059126ae2ed93888e3f1c7c4d549fb8b122eaa4d5c9a9099226aa496c3690059242e496890b1d6527b60a08efc939f0d3c01649bb9dba273c83841e383c626ea230c46105d7318426689ec81c7038c17549f9a72e2bdc17382ed16c92786357866e93a319dc69749cf874e41ca4e4d2c7194d1ee631e87b8938b3c2483c8137205d078e0f18cab09be32524ddc1e3196d1fee88783d397ae0f4c3fd84df193126ce12085c70245126e2d3880b0935256e1ac835b15f912e62d3895a893712e424d481393ae26cc33a86770cf23afc4fc9279102526ce0c38189138a)) (q (ReplayFast.packedGroup 6 0x1fdc29f46458d9e036c851824701b23bbc02d80d51ed2020c83280c30c8a2d6c05590a50312404416788c68c8b02dc2128421215242ac8a08bf122e106a636b87410da2490c92c90a3048e3bbc02d908b00b2161c10e8fb302c6059c12b9055035203a47628d91084e42ba2dad1eb2152109406d90a3048e0364777805b01aa3da4018808320ca030c05b85b51d8a49645e1879b0e06180e6778fb28bd3020c777805b01561ce496d92430062428c8458d5b178516d68328187031241542d6cd8f202115ce6ab8d550d1901d628980748aa7075c53a45518b06354a290d1a9182a118a27cc64505da176c96c44898baa0b04244875f0c0613e2283c6b10b3a346a27cc809246d06067fa818087e71d141f984f889ff2eec5b044f99186141c39144c18cd2434a25dc51f18c6167493643f383ae2e6a1e9c13d1c650df60f5825d21250db632584b686d7192c335434f91ca25144ea810116690c9e4ca81e59452040447f41598342243a040c6210b96056429f836b082619fc0f2808123e107962048f3682b319dc33c815903ca08620acc67f0c4a188430c86230b96083c1b581590826090420484c085e719e468991948417082c9c182dd1bb603a404d85cb087d082e04d82dd0a360bcc28d8ee305ba4e0c6ed80e9064e0094105892c864f14f41f981e685e7314c96142c385ce026c179876b233e1d645b58fdf05850bce95f824f1bb632e40a48a80856f18c42a942b58196358a107c6310a8a19f431641e3820a0df20d7c53d06e5064e2af92e4832312bc68140bd8b4e2032054c339080613b45a2808e811710b47984065874248e2008c65502a2008c15b40078986064a002c0070b86146c00280e5166600445968a7480232ccc33b820f000a001c16985c30c621a3435684f909ee083480f80e525be07a402980570092004420c88fb1f6a21c42d283d910be06544b98fe309fe4432008c2d30179001e003815105a6001410682f701ca16840f58b330b8a00446ee89d109f21ab46f281510c66196427b87ed21421ed40f18d8513910046003820d1666171407280050b420544169820f040a407c17b86770022274427c86ad00ca0a94707808b02ae32aa045cc49194e16840458099032212d46ac80a8811731d415a40659b1e407a008c00702a2083c002820505ee0a0c7258dff049200443b092671ffd00460a882f71c960afc18a828305e6062c6de4007800a083407280070c6240842d081eb20563772003c2d3041e0014102820d203e0bdc07286770022382c6c7861b0ca2001c27c8e0f00ca13dc1e9808b017a29d42a288990b4902f63f381e8811740842d081eb20564282032c08b204216840f584f707a6422403290a08117022c0f48053009212d40ca88ef0b59022e53a8545096a0654477810f280616b2003c2f7000a0b4c10782051c16194410680e50d06170c2da85c5017a1684810832f000e07ac4d18ac9143a28dc0458a90817b0bdc07289e303d616848108c6109ee0f4c3fd90c1214212ec5c785510d3501960d7891680230bdc169826f11f9001610682f705a6001400886870d02451472985e901b60cba008c677041a194c290834f02a20014969820f04de407c17b82d3050618b407b857303d62ccc2e2800313a213e427b8be51b1e02f42af83270d32056c05b8185181601941b68419245246e44858973214241247f390d91e3e037c0084065805a0d1403246998006171407b81550d3217a401680951fe2060a34cd3e5013203b420c4573841a194c17b82d31d6a24dc2af8be4869f039400285210ca609bc80f8677069e1a0c34086b30c5a15cc076810f02e610648c84573869e1acc07289ff203e0014341914505a605542f480d503050d3e290865304de083480f82f705a6039433b8e53069e160449b880b1cc218b499880f70b6a1a642b985749cc30394106834f0b0224dc91e8e6110160e840f582d305ee407c72983151b923a44074810f227e044434c816319ae366c01782971eca3582748cd3711de005473fc007030539868c68ac8869f0b4c17b901f041a394c00285210ca609bc0728677069e3ed41f7911b055e18b434388ef228a157c6aa434f85ee08341a789e39cd23afa1a7c2d305ee083472980051862000c0078014800b083417b82d3000a097c197901f04de19dc29086530d0218b41a6c0f7069e118a002c5210ca6083c137901f05ee0b4c33b80b70172278c340862d069e0d3488d800522b6060a4f1d01f05ee278c06d801493c702e405b815b00520fd422389e29ca71f8c1974bcf8cee19e45e745eb8caa17ac599480785b618c433a86ad100d07460e88b6a942f192c50b47db8a32165c32587db2569382e1698de5a5f22f926d5c15114d1354e2988d5286eb194c28c81c526b60dc495a90cf06e91cee39d8b3291f323e45354c4f8bee321c06041e783ce0794016456f8566193415e41cf839e15bc2af828f189d35a60308087083a48ca29cc5391855356e067821d0b0e06b412b4d59830605fc074913e835f07c40d78c48877f0efc98b4d3f8b2e4b0a698c023002d324e7818f0709863b3a5b4c3d3004627264e48b691925346609c813b1dc92b9e5738f88963f182458f4ce58b923d2265ec6b3241118ae315916a97f70a5432c4a979ad249c2529c55d256d16561d68594859b0b3493b4013a406) (q (ReplayFast.packedGroup 6 0x6ec38d925902ea422c8008ef10756428c8568d171b2505d61178b38807b0b1482a817520ca06bc77780c5007a429c5b881630a0602a402c8de71bd20b2c85683cd0a12364c8578411031a47ac1b981bb215214ac29d871b089e42c414a878b085e23b42ca42cb818a058c28180a900b247ac85483ab12a21b5438e81bb207a062c85790a5085a20a2162d065035e3bbc01880c5007a429c5b881630a0602a436c871b0e3249649218951011e0e841ff8d4c835f00f40a6d1a7214d00f601e80c720c900f65b8814d215a06bc8088927007a0d4c0b185030152016477790650d6e1c6c38c92592486254469a808f263e42c41ff842b17a506be5b881630a0602a402c80e725de42bc3e08eef20ca06340dd871b24b20fbc4a8414d80b2053480881af058a41545b8850301520ec44a886d50e3a1b6483241af829a40440b18059033606bc85483a30596100c72690aa859700f4054805900f20b163e08eee835f41940a69011007a058c5b88503015206bc1ff808f0dc21c740dd818b1b2e42920d7d065007a058c5b88503015201640d7808f0dc21c740dd818d031642bc85284371051053601e816316e2140c054814d08f642a483286b70e32490c165808e829b00f40b182c50f061b840a6808f21520b2e1ff81af880606ba162c16316e2140c054871d0d6e41920a6c33707460e341c4904d0a9210948558871216501e64a880c51c0901762168037215201740548059019606247b28d3522521b3c47680790156502c85280c105ca067c0a69054855b099c59092fc854f160c2c48982853f08743e840a9815241920d4d1eb215102a602c80a91dde06a4808813119ee3eca0d4c0a91dde06a47d9813f03db42b41ed805900fd06a60548eef00b21f02054c1a900d6050c85681ed027a3ecc381829f055a043c0d08163017e415485780e701962bec853803725e20a9c3268ff11cea12d425b8f69088602a41fa90aa855b01ac165429f80d6363c38141a980d6050c85681ed215e04f47d9870301ce032c30f8629055a3da40188399053e09bc1388afb214e0b1465781a9006242bc0c680cb02ce02a485590a50062016c041821105ea086c859808d049a48d2162cd8f20aa059c05490ab225a332c17a82c487df039c57d90a7006201ac1d0931f199635d46c790ab0ffe41540b180a8873301ac09e8fb325261c0a156c06b027a3ecc1568702857f12a482a41eda0ca16dc77741afa28242aa0d4cd8f20a9024629e8d7880b3035406c8f691dde13ac48d84eb035242cc06c8eef20ca03547b480db2146030c05c86cf0da21dcc921805907420afc2f48fb307de42bc04891eb214e0ecc858855d073248b42f88335215616a4201841f07d902461d08eef00b600c404190a9263e32bc1d6805516b642c4852809121163aec2c383ff02c6059c8be92bb20a902460d7853d07fe07b410d809087df3bbc07c90ad006214241f790a9263e0eb402a90b10dba0ffc75d80912116086c29e81ec87df03e485683a11cba429c52983b3216103e61d883b50756429c85880f921510afe0c685b5215e42b41d883ab057e429a02cc1a92166419402c818d031642bc35e90a4857f410c85440598daa1c7436892430d9e01e4275906501aa3da406d90a301860fbc7d9816d00b236640dc908b04360c5c95881c7214a0afc929873520a90fbe3689243035242cc06c8eef01aa3da4018906501b6428c06180b709220fbc0468587043615a21f7c16302ce0fbc82a4569904a422a248c6d12486036477780d51ed2036c85190ab0ad242a424883b9214e100c89c928f1d76086c29581d9211512468558569092242a22b4c569215a1b3c3be81a921660364777805b01aa3da4041906501b6428c20e904d23ce2d6c23a8549214a361c8574491a15615a436a871d0da2490c27580d91dde419406a8f6901b6428c24885030bae094c89c91eb214d124685681a921664adc5298a790ada19c453e8491150515a627581a92166419406a8f69018616d42f48fb30ad20f0453b45e98daa1c74368924302da16fe6c0870e8b6b06340c590af281642922b4d0a90daa1c7427581a921660364777805b20ca03547b480db2146030c05b8569083a32bc8558509281607848529055062e38722b4c6cf01062d6c852940b215e004c677901089d703647779065016e0b2a0d4c0d91dde03547b4803120ca030c2da84eb215e06a498f856900e216de381813d25e63eca2b4c1a92152109427590af01b6428c12380d91dde016c06a8f690106419406186cf0c8a02ac0c39054835306a485684eb215e16d485380db2146091c06c8eef00b603547b4803120ca0f042b48ccb2156108420187f920aa191448d44eba0ca063406a8f6901b23bbc21380c301b6428c12381a9215a16d4853805b1d8a49648a390b107b202dc275931f0bd2276c66590ab226a086c8d4456981b202e405b8dbf0e0513ae777906512a20b2e381813d0c0506a62da90a701b6428c12380d91dde016c06a8f690062020c83280c307621f7436781a9215e109c0c680aa8353030c06d80d901aa3da483285b5214e3bbc01883b10fba06a436a871d0da2490c92c814300b6428c05c8de71bd2191482a8167030e13ac047808d037213bc76290ab07fe086c18b8fb3084a15a4958917b214a014c85482cb0b7e16dc0f683471252) (ReplayFast.packedGroup 6 0x42ac043803d1f66016403c8eef0066032c3ee82270da21b5412292430e3a428c4288039033e3da482a822902ca13bc59c90a680f3002485980f5214a017485690af009642ac01e8fb300b2379c6f4814f037201e412290a310a2049c0cf908b20aa03840b286eb234e42c4853852d06721a7413a877b0df506e602e90af00c242a4856803d1f66410c1e290a708de22720a7d0af00ba42b401e8fb30152031c0678f692146011400787011a2e067c8588265234e422c2a390a70a5a11bc4ae4079a15e0024859843b01ea429402e90ad007a3ecc02c807902ca02ae5d5905480f3062c02590ab010e4b6c92180ab0e2e00e47b492330ef202a46b182cb0a06428c3b3870107a242c40f090a68073062c01e8fb3015205b46cc82cb0372086c851831504b5002607a90a503160174856804b2156021c01e8fb3049a0024853814f1ed200e40638079035e089e02d82c480f30024853805d215a42bc1d082271dde0eac03c4227829e3da401e8fb3018e002485380f5214a09340c5805d215a42bc02590ab010e410c854806107524b6c8589243177e12446cc414f8012429c85780591bce37a411383a1085a2ce48c08413029d089e07a90a5049a062c02e90ad009642ac043803d1f66089c777805b0066032c162d1bb0fb9089e00490a7215e01646f38de9085a2ce48c0841307a2053e16e80690a161132004c0f5214a09340c5805d215a012c8558087007a3ecc054846f009a3bbc0a7800900c242a411a8f69044e0f1444e423588060b7a0a7c04b2156021c02e90ad01ea42940c5824d009a3bbc01e8fb3029e089c7b480c708064cfc96d422787424d4a0a7c04b2156021c02e90ad01ea42940c5824d009a3bbc01e8fb308de0d4c0a780c7019e3da485180450e02345c85881e10eea1df440890a9078a331c84585471821078602590ab067200f47d9846f008209d41af852d07fe08d4845414f809642ac043818b049a01347778339007a3ecc2378041015248cc8de87790e2e0d7c1ff84031ed20114331816305964b14851404d80b60ec406591bb009903d68578059011501e66c690a880bb42bc02e805901e901be06380cb03f63da202ec3cd0742012c855806f21521074043803d1f660164853842d07b60f6477790b10182067c0d190552022059402e406f80b210dc284873c8097012ca1d81e11ed2419401e8fb302da01bc8538041009602a41f783ff029e3bbc98f807883c310340f04187810a061c0b282b483c341941f7804a82c321fc23f87070f0e371a037c4050097012c1a3843103c23da420683f4809707847b4806f008a0164025840d013d012e11390af215a42a4037803d1f66058482a80e10152058c0bc804b214d01be11390af02c241540f08f69215a0f8c037840d0ad242a441e81630589089e0f08f69081a10cc80581e11ed2016404f816320ca42b40b082f520a9058602c81e11ed20584857840d085242b401e8fb301524d2c8a083f5214e42a419a906508de0e8c2564161881a067c3d482270052007c0b0820d01410786856803d1f66022401c9065018e05b417290af0732415489b90a708de0f248088ed70a0607821e4c3c920710e6683282e5215e00f47d9816d215a0bd617a81a307310b961f1856d007a3ecc85680a9018e06340b685050376012c38d90a7246224f4172456d9dde03140374569a15a00f47d9840d136e332c1dc83c3078a429c85888fb1dde11bc06690a3046a422c2968a9880df01bc85542bf807a3ecc0cd82bf20c901be8568eef00b210a40378451007a3ecc01980a907fe10342048f69214e0ec403c816d20c901be856803d1f663bbc054806f08861024853853b876211bc4a2406fa15a00f47d98eef006602a403786cf0efa44dc853893d228242a2275c03d1f6600cc0548429085642ac85483ab08ea131e6fc80708923086c845821d2146016412f441188224192202c40907de41921e4d3e9118d05d601e8fb31af61bfc92184050e1d053e1ff8409081a0f248538f690dbe1b84906871d029e41546688174829f00f47d980a901c21b64263814e82eb05d40cf93ee82eb42a401e8fb301520164857818d02ea2fdc808819b1c990fbe214805907de3bbc1ed844e87df00f47d980cb07de1b5438e849102c605b480a8f68892310a402c8451082302a428185090376063485743ef819600f47d98033085202a402c80710742113a1e4c03d1f660ffc206870f1ed10e6602c8e4c80970d0402583d110ad0bd601e8fb305ea3bbc06584ef226e429a17ac03d20223ecc07080a9234e429c6af86f324064a5c172ccd121510b2e0678e3a858b00f47d980e1015244dc8538179927a1dfc6af417588fe16b20b9c3c91b7d013601b87dc807b043c0ba90a7007a3da4832817320aa061c0bc8b7102c6140c05480591bce37a40268eef006e032c0dd871b24b201c41d083b1263e42b4215844f082a364a026c03d1ed2013402c8ded124e42b40ba90a7007a3da40b9905502f22dc46f38de921520e8c162840d08861054855850b215e11d460d42c582ea429c49390ad007a3da4832817320aa061c0bc804d02c62dc402c80a1258a140c0548de71bd2428c06781bb0e3648c449e90af0466142a0bac03d1ed241940b99055030e05e4026816316e247ac0ba81afa34e3bba0bad0a90a0602a46f38de90196)))) (q (q (ReplayFast.packedGroup 6 0x22d454c403d987e07ac815825d00730af4846401394c24d0a004c25f1651001e2ed85d51599000e8328009031a012c855803d1f6602a401c90a70082000c009800707420f6c1e08eef2152032c03892591ad1001e00980030072429c004818d009642ac01e8fb30152013400380591ed2031c201870f015a1b7c36d924309be483405380791af6016c85490111dde10ac0cd817280b3004c01c80592152017437b931e80b3013402c801280bb000c01e8fb30072429c0208009031a012c85580a900de35a4918925900b9001e02680070026000c02590ab0072429c19c803d1f660104004841f031a02a406f8f6900b242a40378d6900f248c492c878d07d60d5c02ec071209a0174777405980b2379c6f480aa81bf0ce4201870f168a0faa055cd75003e00a421580a51d2a1a140bb815f23f20272052c41500d2489a03cc003009642ac004841f031a021c030806f25b50136003804b215600e48538339001200f47d99055098624ac38a85dd09da100c1ab8f69095207ea003c03d1f6600e485380410012012c85580a9009a415407081650986001c084404d802600e48538009031a012c855803d1f6602a46f38de900f2140c0568f69014a032c0678eef2146011468b8d9304720132052c0a9007a3ecc02590ab0012063401c90a700f2140c0568f690026029480886f7015502b62018ed88157140c001804b2156002420f818d010e02a4777805b056a058c7da40a5802601e42868503000600f47d98039214e010402590ab0012107c0c68087015201646f380df1dae08d43c081631ed211fc8548d750052007c0af809f0f4e027203cc0130006012c8558039214e0ce401e8fb30082002420f818d010e0164225845307fe10ac854806100de48cc96d877924860d7c387931f0dee3da2026c1772451004e8568039214e012c855803d1f66002400990550156021c20f818d000601347778079014a3ed44638a79075e42c416b8701030502ae02590ab010e00e48538009083e0634001804d1dde00f47d9846f067202a41d083c5095a42a2052c19b1bce37a423a9265215210ac6ba839d06920704291401381c20594261869d000f1b9c49540038012016400380031dde004c02e922f21510176004847503d9004e1e283db215211d48564003800e029401e8fb30072429c020804b2156002420f80a900ba000c1d080710d9e02b4854912908ea004c856901107b203bc05590b12146003c47640ad874200f47d98059078210ac8568135202202ac060400380d600e4853804b00b2379c6f480ad07664c7c858842b073a15745e985612166000c1a5824d14fe4292056c03900d603d4052803d1f66429c02080a900e21b5438e84b30822058c1a740ab809642ac0cd9095057d001e052803d1f6600e48538041009642ac05480ab2022001c77780ad01f242a498f84c681f30164215839d14f20ecc70b90b1214a157412690b281eb3bbc853803d1f6602a429d90ac815b00f47d98039214e010402590ab0012107c05483a100e21b3c36a877d0f26371c85483c1215a14149414007809642ac01c90a70672002401e8fb30152001c1d083c507b642a41b190ac800f02ac808803d1f66001c06e80e126ba4152003c0ab202203bc8518039214e002402590ab007a3ecc05480072166093485281a10e4e42a407a8179215a1bdc7b480ad080642c43879165102103d601e8fb302c605b448c8f68800f012c8558009083e00f47d9800f0ece066c281905502ca001a077c059048a091c8528dc3216502ae02590ab0072429c01e8fb3001235ec02e8eef02ea3da49a9803d1f66037c02590ab083e02a41d083c502c242a202ed1670daa00f43cd8fb28073002401e8fb30072404402e8d7b22ce1b548d3879b1ddd017623f81a8807301741d08039009642ac004841f031a021c0548de7234e3bbc02d80cb015641540cd80f5216203e485691eb01de42a419e8fb5118e04bc15a8d690a06137c91883910a921694332872b089504be02c80c1085e42cc12682cf214903e6065800900b213ac06040efa3d642a48d380ab20aa03bc02590ab00ba469c77780cb00b60e8401c8009083e063404380a9056a4b6c281878d12de0ffc22540ef81de066c01e8059018210bc8598247049a428c8528e2925760b6c73f40f5875a06a2055ceef007a3ecc02590ab0012130c613405d8072017482a80ab033606bc02590ab0012107c0c6803d1f6602a402c805b0066032c03886cf0daa1df43b980a70e3a06ec060842f085642cc854833d209a479c26f85e307e102ae004803d1f6602a480891a71dde00cc06580710d9e004c0d4405d8012012c855803d1f66130c25481ae807300f47d9816302da46047b44009809642ac8578009083a42a401c9043214d00e6857805d009642ac004841d215210848598039215a00f47d980f51dde00cc3ee86d10eee106c02c846f06720d7c1f284a9015503d6857805d009642ac004841d215210848598039215a00f47d983c51b1a429c2378079034636846ba8a5319aa00a48588c1702a204ba03cc03d1f6642b4237804b215602a480880df26a608d47b44039a15a0e846c690a7075e01e2004c00921660174856803901f23bbc0a6800921660174856803907420e8c1d790a900f3294c8584039801242cc07a90a50316017485690af0096) (ReplayFast.packedGroup 6 0x212426b821b0d66143440782db238a3fac26a88230b8a482428ec8310a0e20b2286c4d70436020c0828223020a132427884d50a1620e4421883b0cf20b4c65e450ba38a232416d86b3241222a2283c08323d21cbc6fa4505919a132445c44f1a43e3a1a277c52b09db195401c41b393be2f7c0d98c4a89d7071c12044df93e20c1435144938d7646c403d40ad906e3464056448f864e0382241d2d1066511f66a08d430d1910de03282b88663362c21b8da50b361f82195c3d5021d047e08792a5182a30ac040913280cb019418440e9a392143a032cf2d0656019424b848f14ee124c2218b16815b3b2c0a1900480cb02b458a8064815b1354032c0651e5a0cac8ce8a2714822a1413386470232115c5ca879d090613744af8a8880cb18bc35880ad066244cc0328c23042a1ac43178c8d153101961958457066211f408f806501d1044608c80f481d3467423e82db022a0344796885f022203a420a921c823f1ac431780ad233a0cac16d80d11e5a32343958a311496257c5fa84dd0f79019635880650662006c16d862f023e4f0460e832e898f110c5b8447d85b60f560958d5886632dd460c9254815b0b6c35892090a0e02b2195ca9309922a8a145d301276102ae47080ab137e04144d6427795aa248c41941e58afa2dc206bc12b1a960902056cf2716e90196056919d144202b447a919d112e079426380ad00ca02b451484d5099e28bc2218a2680cb29dc5158119070e125c032903f25263f72057cc2b254902b6358914f015a02bc26381e50b024bf43a486c917ad02b6358914f233a035c2ce8a4b233a1ac426380af229e291405685db06a6160433786330a2214bc57387b30f6a44743d587d71e323b242fe82e108fa093c8ea832b05a6326a06bd19d03ca131c056889723562dc451f87cf021e4e6c52240af898e1ac48a780d70b3a33ec33781e5015e2b2c05683530b0218643178277278e287c89987cc84ef3cb44d28acb25fe4c0429740d796e207943e780d7021e3f2206bccfb04ed02be67d919d14a102b667d919d015e02b49ef8ba90f9e0a2a056c6b1229e035c2ce80ac81af02bc8ce8a4b015e131c0f286b1233a0cc440280d701e90cc616c80f50e09035e358866f0c32467453d8b710f9e26f2057c4c70d62453c33780af0b3a2dc43e78edb04ce035c3d08a0f066220f206bc4d7132e115c26a864313260cc40f840af8d6219bc30d861f0c3a453c3179149015b1ac4337861b112e0f540568cc701ae02bc12f40ad8d6233ec44b83d50cde186c8ce84df036a0ca4056833287ab29dc91c83d489bf2ca42a244c796e21f3c44b8ac50f9e225c4f484cd18b9079626384df03c9131e263899509bf2dc426f87cf09ae262a26fc1051e59040e08188f4898f1f3c5b844bd979e2fa2256c9f509ae315a254c99709ae2a4a248c58d0b121d8c08c8c8e88c731b463842a7854e26042c68ace889b07f442f443b8b7617c2219c55d1b1640d2218c90b1e5910861b98f2d0a024ea220fca35052a4bea208d0cd13e510360e2802a880b192c62c43f185ba1f521f7c1510cb10fae31d82bf8fde2fea025c5190b2e1e8c0258543057e149c101436b85621aea1a5c04b06d50c9e1938103020a262a085c0b51e59015602a87ff0216455c29b80ea8303254c4b681810abe0d2a1f2c4af27790f8e4cf84d715350d2630a8348877f0efc5a443c98b1a17ea1d7c2dd14290d0e359834287533c6c0154399800a40da0b0c0f102c10e462928ef686d7146469f42cd833a0b321b1c631139d0d3e4098d0c8697194479443498c46189a1a3c3a109e103f632380fc868702dc2f64237800a08da0bac59702e90bd61868677179e319a172c63b05da0b92025c5970fb6071402591a885cb0a5436342df82a2300a165c2b117890b1635486490fc901be334864b0b863abc03742bf8c96165c3748542856b1624148c6590fda1cc4888428f86ce4c5a13ac38517c90996127937a84b71f6c9dc424d8bb6162495c4239a7a629c211ac58b13b22802114c5410071089e67e81fb9cd60e9c72c41ed9e2a11ca0f0c67b136106ee32882d51cf106e6356937c835f165c1b541a9895e2dc20c0cc87206a3ab4279830512d905e6002802282eb17dc324909d19b218bc33a85191b3a05d41ba817918821ba48be828f149d05e660a91a908c645ac0e792b482ef14649dc814f0c0d05d66ce85f70c92427466c86ab0cd6321c31786750b96347c8cc86e9039e2fc41a141738d560c142f241658c9212da0b0c29125e1053e60f8540829b09bc5a641358a3a1512097cc33212d042617c937a81f323b449940f59442281c0ee8a4a81df2e3c56540e192fa241a03ac5d500e9037e6858aa481a34a4c5c340ad85a646ca055c10302022c9a052c17f097a035405240a981a23562053c655160a2cca03ccb25166501be28c853f23321fc2026c2dd01360602025c5cb1a3e46243f880570d6900f61de91aa807309740f5803d0096013402c806f260600e4038c253144901be02c804d009600f43a28a0480b3013479c8a0b00b2094c02ec4c9141d016602c804d007a012c51593031421016601e804b0c723d32026c25d11f2013415e9068809b013447c825d057a241c09f814302723ee477a8cf32035013647c804b04ba0af4865891d2191012e01e923d02a21634020ca4b120e)) (q (ReplayFast.packedGroup 6 0x5d60f18175156107560078dce82eb012c55c834302ea240c55982a907ea0e8455c849900960d0c2c58a671546125c1c381d504ba0bec16541d5945a1aa433a82ab058a266452c81010e8e2dac17087431e1e3ab426e81d48597130486a42a99572012c1a182a905c20c144818a2d1572299c54a8a5904d22e54165876b05f60c621a1cab90c924a44572859712062a8c1fa8487145a105c523404b945a240c02581e31561012e55c806507ea0e8402584850686291a242c3f5090e2a8c20bc2670c8e046454a8457172a1e74242838715650d0e15882ff0551078e0f18a9485973cec5f7830883c7078c165834315710b2e1fa8ab90b1e0b2c18a82fb07ea0d6c2c78ab90f6e3ce429a42cb9686105c58141e38596299c54a8f2d145a019424383f51e72078a165ca67152a2ae41658f2d148e0fd4267835b0b1e14ac5578ab900ca19241fa83a10cea125453d837318d6046455144218946078a20bc2530a62354c3b58c84830317dc643818087f3019494843f587ea2dc2144d02705110fd61f78a7687e719643f6919f251a1bd21f7c44316650e3e16b860c869b3eec61c42879c020a1a1a1c4d509ae2a1c5f78998835306a403242a98d52192435282a9040a2b7217dd3ab14250b6684e8b7084b30b5c7f541b598aa0fd20a3cb950e961c243ce8797028d05b69e0810e818f04f4063816d031a1e6c36886d524861c742df4189824e04ac16c939506222ca41204127898e2cca023c2d919b21ac498c931b00ca4e6430d8487008e0ccc196825905c20bec0da87c3024e4b0c7968f0d0b0606220dac1b525860e3a17dc2d90d624e6498c861900ca392417d84af14f63cb42108cb500c50bee16c86b12732392419682e1008e0194243931b19b20bec0c48f2c85f70824001854d1e5a0bec3c24189949a2b445548abd02323b44271860b0f3d011e16c86b127323924817821b062a0ccc83c825903120d0c09591551eea00bc0238fcd02623b0a1a1c2d90d624e6472489c51e590bee2f785f5041a492a17cc5d315a50b7e0eb80a685833394599417f885a2eaa0aac2db05f20554084817d02fe420c96641b985f61a9c00781b884db1904779422b990e30b417f91631e56001442883431ef5088e6a78cc9027634b20f2c0fb0099021e34584170e664a62041c22301061fb404383ef0c722162043c0830fda088c425863b17f502162fc8c028107020c042820d04d9020e42a850b010608ac0f24085810a021c45684d5116d021e1608223052a021a042c2c104460a540428087898a47a2042c22303ca0c5400b8085010e0b7c46d83f311a61aac27888cb0fda1d643d2850711820d3480c43f384460a541608a35260621e41f984d310890fce111829505820fcc0f242df8446079418a8017010a0b7c3f687a5010e0fe2160c2c110c513163e487ef09b10b06160822303ca0c5400b84f910cd0b06160886109e21fb43ac8223098a18dc28344c5898a18c4160886109e21fb4398822303ca020c8f7863710f221dc16a860d11a6134c2688845041622b2262c2c110c2088c31b88d4858313c43f682c10446079418a8017060a09b2160c4f10fda14343e392010ba232c45b841e5844607945fd822303ca0b04192c15109b10b06111863b0c72221a136c759098a0b04743826c85831d644478e87098909b6264889083cb213c282822300461fb43e38759010a021c0f285af268a480443085d10582222446b826d0d5a193c617889285831f1c90085d1268a218404385b10c1216bc59988670eb21ab4403864f0d460b8417d82c1064907960f2850d916e132446541e5810a29740f2450b899221d20f2c8490446008c3f687591d0e0794464889116660b4c65e8b7083cb13242668b330b8a22cc31881e5107d1416282884e8a0f28d474388948a0b1fb428288490fda1d64743884d000a218a282c7c709f248042e88c2d1176132446844f98446021c78b82de89e3088c14a84d986461972262c881099221f21a6c4dd23d9088e111834d099a135c45843f991961314460434d9082132441f43259072135c44742238a0a088c5b842f384a613e2167c6790c5a0d3416842338c9a3792115c73123dd088e179822312a60b7426c8feb0466254c26c86af09e21abc2878083010e0fe452482dd12a613647f5823104563db410d850302c60b3c7bb873f1ec50b3e317832524c60b3c32689b287f3254c26c862f0d5e44cc1fc44f1895e148a26cca0317da1b8a111d1c505e6088c16b885509b2132444044d989b2041426484f111211366041881f102e2074743875d0e1647ba111c6af0c5e212426c885509aa088c40b8823241227442834223820a13c4435888d2412088a283c51d0447020c082822309e2224a26ccfeb0d5e18bc42484d910de141c45284cb1161136626a84c91152482464688c885e72dc435988650c5e0194257850d09b20b6c79382f310de21a440b8105099213c443584d510da323428542f3810e254c2918679140629bc91082f28a47254c3178cb52266148c45088b7116622948f483590b1e3fea291c08709aa226c4558f59115913665b8886509b2149c286852f14f61354291452f89ae20d2293c8bd1405148e26b883a89b32dc4432850d10fa209c437883f020213c4447867909b229ec452450d8a1a2152283c5c5241222dc28388b28a1b) (q (ReplayFast.packedGroup 6 0x2ab20f3c48b221506d632881b503a701ec00b41b58c92028c0da81b989922d720dac649014619440da84c9174906d632480a3036a132464141b58c92193c56782f904ce19243278acf16be028c31984c907ea32b42c583870a29028e3248a9f166606d403d8b710146194453180170d56193c319861b0c1e053c32c87ed0e62467c0e986ed05be06e4946823883b7076c4bc8f9b15d5076e32c87f30d9244520e9c0a300f618cc30d864f029e06d453186590fe61b2488a871e8373444456c41b596e2028c35586510c9e19d415581b500f6005c053883d045a2e620dacb710cea1aac05182ab0c920baa051c649153e06d4604865100f618cc0dc865b0fda06d400b8b710d56193c3078309024e0fc453b8591014614c449d40a381462c220dcc65100f6005c5b886ab0c1e06e418483f1024e25e453b890503b506e661a81b58ca207dc54c414f8b0216242c98c651825053633a81b4823b1604632881881ef0b6c360407b80f62dc2054cbcb09922f1a04ac2db196e487203dc07b0612025437c85090caa02a435681b9266e026c59940a98602301204ac30916662fc435683010fc6005203dc3091e560bfc8b18b711d7e08ac6438d7316660b6c3f1825f1c26025496081d280cf19d462a83fc807f3fa469d842705da099c3b8874d0d960c6418d902722fe033c0c6811c805f167484e401380ce2ccc00983750ca601ec0f38655057a1954017803e80cf194c28c807b0c620b542e580a902a20834599820b16e218340f48fad00ce0b840a784a880cf0b5433c826f0c5a0b3c9af814d01ee4b7c033841883d3082c137820d0cf218c4316815106c603dc9b082e109523eb40a7c7fd0eaa13940a784d71331053e2ea8c5e8153004c389407b815201ec28c8653064a1fcc36487ed233e054459985c916564a340eb854516e207a40a78201222a299a147c105010508065b887f50ee213241008a63257e24d45a8414f81522ccc105805d029d07a68cf8b6b01f61d6416d8cbd181e103c64b87be829f02a4599820b142502a603d80a9029d02060408f98829f295c4ca84cd064a1fb48cf8b6b02022562054c4d709922662009c013029e146416085991f7601ec054867904de14847ea41e7800a0bdc169827481530c943f6919f03ae4a340f386930151079e9468bb709aa2ed2054c3250fda467c0eb8151182a09ec9528f2d0c0a42dc0eb928d1e5a0a0447189cb05b602a40be8d8f1215004e191859902a2194c2e583bf119e146414782d9002618c4530896322b60a6c0a888cf0caa0af4796893f1f3212d20a7c013062a32fa086c31118f6151203dcb711666079c0f482e1029e16640ed807b0a32194c0a88bbd11ba448c51c407b829e16640f4829300f61aec308849280f707a414981e7029e166432a85190ca601ec017912e80f70a4c15085c90c62195416c820b0f2a043414e81ef26a601ec40a8241016e243a14ecc9d11e9053e0f485190ca6054432a873b0606076c0a7840d256a0a4c25b90fe829f079c0f4830303b60b840a8814f146a3d1c492414f8a3218c432986770b8623ec0a786e9053a3912181c1e703d20b8428c865302a23eec00982930aee17443aa892483d324ec7dd81db03ce14643188653064a1fac88e815111ee082c1ba8adf03d228d446e830312220fa42e8912f1d6a09bc16b82ce860728b427284c9168107a68eb932d049e3afc17d84e51975079e19287f30d9205440f381e91961079e17f86ab0cea079c47b82ab14090b667718b328473409c14484c916c9080610d82fb09924eb20f4c5d10bf5079e0a8865116e21aac57c865d12022cbc0cbc4c916610436318810c8107020c6b1418f8106065a0bbc08316b50086041802082e3020c5e1416b81062ffa08ec0831da903ce0418ec681bb020c37840138b32194c16c801302a20d32009c5990a3205ac634801301ba4b0c1c240dd8b3205ac87b83a10a92047421780131f7603cc0b8933321f6479c3c1916706de0d9c28c8c6903de3c241c88e370c62194c71180dd14c105c628c91970a7e105c734868b19b2432c2dc8c3e802705ac2cc801314e905ae08e85991c6e14643188653072615c4445816b0b8629d40f3817682d716647dd901721f616647dd83a10a3214ac1e283b91e1231048cb90ed20964a3c7ba411d8b3214643298577104204741dc9197070904767dd8b6681e705c42e88323115d037671b828301ba03cc07b80eb205e41747e6818f02660472009c5990a3231a40f78f09072238dc1d086310ca6170c47d814f051e004c71180f301ee03ac817905d1f9a24dc96f8133043605ac7ba41718b3220841e0832321fd00fe329851904de19e43189312805f194c1cc826f26ca15942d3825d14ee00fc0178484807f169c11c8b33007e0dc42ac85eb0cf209bc3299365040200b44a4830316662fc45b8404f88123ad2017c52b0aca08049b28653073209bc33c8c15259e07bc03381e912e200bc027898702e21254479417181923bfc780833708e2101c0b886e506c9125609e89ba847329dc3298399187e097450e849505c2194c1cc8581047112562d38565070a38243298e070a3209bc4a48485149e0092242ce09182a07bc03385e0882f194c2f9857486b33ae466e43438a3e009410c42cb97fa2f845f542a986b227da0f1c68f03c5048e09193870431) (ReplayFast.packedGroup 6 0x4f4677847c801f003c07082951c690386070800f0c5e0ae40a88dbd024a18bc15e83211c960ae414186310d121a043438297025233bc6ff801b185615cc12491791bba33f406583d281c3003c02e862f049e18c434486810d0e4ab409c82b9064205441928e4b1b7a1fcc36480e1021e15cc43d88f1024a068c74486911f1d038631782b902a236f434480e12782066c092cd7d03763cb2070c62f057205446de8631166630ac0a981251da637746be81bb01c104e602e8e3502a20fbc0f140fd9b3618bc15c8689027a074c69b819b024a05b2007c00f01fa4ab479680db0d121a0412f813903120cb40d081b4827318c43178a9f1e5a48f40829021255a185c344868105720c840db931503720cac08781db02aa079c5b5874b0f2e04e46ae8cd3027608aa09cc62f1e5a04140f38b6b0e961e5c3188139199a050c115cac9155a14b466141398c5e3cb409c813719ea12d42218c38837318c43178a9f1e5a48f40828d331a5a04e467f8e711a9d06de31782b90d12066c09293c108c103f63178f2d0d121a043438dbd1c6a06ec15c8d7d033604949e0810f11de15ca007c62f1e5a036c318800f2056030413181b905723cac115902101fa06da115c395085e41f20dcc62f0c62184c30786890d0238d40c48da7065a408467181b5072a348c0dc400f81b61a24060800f253a314c184400f8c6218bc6ee9021072a003c83e422583a604f46778d3684031a24340868719fa36f409e81370ae64b8c6be41f582a20ae20f4c57b2041079e3178a5e83c71a24340832d034a078c71840fd817e02e43098687001e03f20f1c6310c5e2da206ec78701b9076e31881db199a334c66b917319fd076e31881d31aba366c09991731a65074e318813d026e34b40578d60836b06d46b541bb8d121a043438137026233f48bb857283731a243408687027a04dc23e87571ad506de31785ef0f1e3a320dacce3026e369a0d5c62f204103f672685c0819f40ac69b408385da099c13e919f0ed60c6c26b82ed0ea21dac400917f232603f418c8d3b1fd2092c06784e90105065e33c82588303094c63c41658bb6354a0a7c11927221d4c5bc412f825e42620a6cf61007d049e15b8b7081130b5c0c1808923dd04763e48be681ff0b74161406d8192087412b400b945201b466c8581095e2a640f1862f0d563cb407f8a9308b6002c1068a9d12ee144c52182670c8e47543d38500801733642fb862f0d56002c33a83092266254c0c08a85029a2a7463b846d205103fe2578c0680db2a6418a8a29141e07ac12e825303ba423202ecb7100ba0c2408e812700da002c07f84f3180103fe02e8309023a321c07f4127990e17dc07fc0ff12d90476005830900ba047435581d307e201ec4fd86750556195415d8382823b1aac0e983f100f627ec33a82ab0caa0aec15380df092235aa07fc07b0caa06ea053c2dd06f20dcc57d924080db0834643896115ed0176184807b0016017407f8225052a19643f6919f023a029c0a7806d02ca2c6481381f7024d059603d82250cb21aac429890117e5053e3558196814f01ec07f8295044a196435580a6823b1aac5b7890115c501b61fa84a103a601b403d82250cb204745768f9b15e90476355890114cd03fe08e805d03a6059426480ff0a3606ac2c085890b8e053c1dd41ab80ba01ec53186ab001619644808ae107de076a0b2c05d0c7218ec2648b82823b01740e9830900da132407fc05d03a61aac03d800b14c6047431c80ff17122c1c5a3825308be19542c0846312ae179c0fa82e1050d03fe02e81f70b1a196407f87ec823b2c045a0885318a101b631885c3071d0176005806d0d560c1435185d1064a1fcc364815100f617f408e805d05f504760b2830900da0b5c19281510d5601ec0058675260624045318bdb099248240d5406d823a06d40b283250fda467c0a8807b036e2dac13481b900da0fd458e8b03094211a46148013163501b603d8151064a04740b281b5036e06e413484c9161601b40098b0880db0c943f687c702a201b425f932683731aac00589011296298a0dbc6ab00160cec4808a6309922ee20dacb33088e2bda0d5c32502a201ec6748bf282cb0c940a886ab00f6002c0b284c9032f256c5984165801606ac531411d80f613b207fc93b186a14c407f40a78016298c4808b02814712dc5ea400b801624ec00580a3014e19240dc40a78016028c32880a703ee13245ab40a78c661924327807b16e21aac05181b5001619d458280a7055623da053c19703ae13245ac82b515b5002e0da80a316e21aac328864f0c9218cc307800b1666059405386ed023a06dc0eb8b04836f079c2c48aa9036e328a0f3c6570fda06de8cf84c9051104762218966814f002c03d80a70c660afc3ec82950e3e445407140a796e205940da8b330016028c355864f0c66186c33a82ab041a029c08e81d709920fca0b2cb33001619440fb8f570016194459981f707f6002c051848d0c1e19445b881b516661aac0fb8165036e1bb47cd8f10836f028c0058b330ca207dc682416580f613245f94127986a135426481dd15fd047e75a921b26920b24353400b8c9230e45b8844316e2002c0da86490d561944327861b0c1e3cb40b280e90b862c1408682b9023e06da005c1e90c92193c567812714ee002c8a180a3247212dc0f341e98c92))))) (q (q (q (ReplayFast.packedGroup 6 0xe842a4800f07c2062471e8e0d019a01cc36791f7268e37bc2af8e5b084a05dc6d64189866e062401a83a10a92003c0c586cf0efa47dc1c580c9084a378c2af8e2083170e8400787dd1b45062619b80350742152430786810c5e033403986cf0efa47dc49e838b071a109423d84791582112422a80c90312157c351896515ad062600786130c1e1a24340857f1bd637ec6b281a31dc20cbc6cf831714e5045e1d08549001e3a0c67a8e191cc60f3c01a80cd1caa01cc19b86cf0efa47dc1c584251d0a157c6fb80c983864d5201dc0c3002a18c43178a77022e00ec2d38e82807729dc00a800f0c62049466f8ce719da091403083a319d60dcc204841307fe33c4662841d0076032410e837f0277062c669412594ee003c31886890c5e1a1c1d883ab1ca238441b984130482347410e8346822f335c6e983ab1bad030e00a80c30c6218bc1e185a6818733f4741805701c2377401a800f1c3e03341d080730daa1c742218ddd006a003c70f8e4b0d121a0419781171b79015e2158a771ada06e2029c0530266392c02b8443247236f467e80151bba00d40924057802a1a040998cfd1bba00d4725800f1c3e1a2402b832f1b7a0c5c06181259cd6006409d40c394c618c489e83c11cb229dc1ab827317b9015e02b86810a1e014e340860f00ae1a9400a805308960e8463a81330311014e340860f00ae1a9400a800f0c621a2431786870186090406a8413128e014c0928a7708a6167c2158226824b1a0430780570d4a17bc00a86310c5e064a061c3ff0d02183c02b86a5002a18c431781250bea030c0c9c3a10b4206260078cfd1c3e37747258e891d1a033401a82450332109c0b540c380ae005400786310c5e114c2cf80c301aa33f470f8ddd1c963a246938e8d00b600d41228199043a3be20a0c3c71d7504fe6758ced19ae228c66d40c5801e03340628d14824b0ffc02b8015001e18c4317841b085610f453b859f024a33f470f8ddd1c963a2401880c9043a016c122819906fd015e00781331c3e33f400a80cd1c96015c02186310d121a043178dbd065e04ec09f86d70e821bf410d8038827f01cc1d08da080db003c70f8e4b062e091430b86890dfa01b410d8d27225e03540bf82d08277062c0078e1f048a0334735806b02d6109420e8e8d10e239ea099c6310c5e168208bc143019a18bc0c583170eca06fc53181630a06127426a81b28087066c675804319ad015e318862f227a015c1e7859e80af00546ee8e4b1cd6006667e8035001e387c12286310d121a043438dbd0316015c20e8e7b26520d042048d27267600642b9405799fa003c70f80cd040205c200ac0570029023673793c480a7184c34387210b8100de0d28df309f90056029808d006e160400786310c26183c340862f20420c242bd8db9002a0af2089c6310355039e2a49020806f045c046811300a6003c318862f078233d470c8e55019a451c36b8741006e353c8b992a503b237dc073821b048635dc12b831505760a0c3e98db6806f00dc1d086310c5e40841848549027635dc0998f2c8277003c70c8689284a03446fb828302a9045e79681170326332409f8cd2822f18c40578f2d028605046994011802225aa046c1130d121a04343808d07860f0467e8e83022e15cc95280e71afa04ec7964117822602341e183c11d0633f40a08f2c811b044c1d086890d021a1c0c481171cb200dc04685731b7a04f4796408d801e387c066863103b2043c10d81631fde1b44921808d045e349a08bc1130742014c00786310c26183c30b86890d0218bc1ec8c2b0b4215240db82b9057a4a94141811709060cbc2bf821305fa36ea08bc11712f606ec11189fd1aa106ee09989fd277e3a020dbc631015e18bc31880530b42152408983a1036e351c69680370572003c69e8283052e055469c41b78c5e18c40298c2b02260f6400786890d020af40db91cd065d06de6bb8d6f08de050447f4189822618c46768cfd07b230ac67a8189199a064c664937508ea4bbc67c41938c6202ba0c4c63108f64dd40578cc8822729dc9b281890c6210ac015916a80a7014c712805780ae003c31886890d0e07ac015914d06f6104c2754053801e18c4309860f0c5e00ac7038ce3022638d42d385a107860f641d085491c4e38b402980030afe22fc20e8e2b032a110c21a4053801e381c06686890d021a1c0c980531c7211f421281412251055612191db1fdd044e317863110162dc4221829515922a7c1ae8a90801f044c0aa800f0c6218bc9ca880b19f905560aa800f26ca47ac0db4155801e4d940078a770c5e055473583ab096e3a0a0aac00f14ee18bc1da83ad096e398a035c06b02aa07ea0dcc3b5076239620dbc00f14ee18bc42e84b71caa0ecc741419b806e00d46e84125824a2ce40c4c22702ab05541db8cec82ab0e941d68cea824b349c68e83ad1989044e007936481fb18c4317880a80a7014c10b40e18c5e0652007c68906120f54184812501c2003c66b8f2d1b3603f4112400f801e0c247968b33022605540c4819a822718bc2218112833718c4791418982da2794264916c82db28a42648a2c82ab0f649c18db719ea04e409b8d7681c3038479641258d124db462940e1824a038209cc6891b1e087a092cce31b4e1a243408687036a04f40cd847d01ce05b2070cda70d121a043438ce3036a) (ReplayFast.packedGroup 6 0xec028803100b2032c6d140318d12005401880190b0200b41dc80212642058c06a863100ae1b0c028803b074201ac01a8fef00c21b5438e8afb00da399c81e8dae80db05fc0be406b8772374c030803315f634da018c05700a200ec00a8019005a0ee4062805900d6374c687803100c101ae1d080351fde1b4492180611a3a161c0b1883c80c318c431780e71109016600a8019001e18c43178e111b8a00d40738f5c80af014401d8015003200b41dc83a1001e18c431783ff088610f42098445018a061402b8e111b8a00d47ae858309fd015e06280571ba6343c20e803102d6221424f8247048a152423a8ddf1b9a361c6ec4057806a3fbc36786d10ee6490c75d8d1d110a107419e85490a960fb47b58d2880a300ec01683a1002a003c02883ff0812104c6ea8e1502823482028c03b002a006401683b9074200842c0800f0c62015c06a9321265201440b18e5f1baa38541bd80351fde0cd436786d50efa1c740588e7d085e11440608503030a1e446d940578076005401683a1107a0314007816300a6375470a8d211cca4b2c2c340538c621a241a0933b030500ee3188689007633c41a0932908124cec0c1883c807700ec00c800f19be00b401083b900ae1604340805301aa4c8459c84510182058c10d850319a6143c39f81a519cd014e01d802d077233b400a8cd7001e337c1d080190c6218bc662883d02c6161c36f923101ce479a01dc02d077233b419e841d0042015c00a8cd7001e337c1d0801907fe104c6628ebb0dbe1b6c918877324d6479c1f68d010a923daa016c0fd0031008600c86310c5e202c00c8581002a003c30986890d0e18541e083cd0086008401d8053085e00dc2a4806b048203540e680c100da46944a1820d06a201640308443011a00b4463883d02720a12016c687001e1a241208309034e025c0a9802c811b003c3448687002a008412080d51b863cb40468293036902368a980208117335c2968cea80db183c34086a525ba145c8e0406b8782008401b912f00d6454c318862f046e00e2035c3c1004244bc00c8581002a003c30986810c5e1a1c6f98109045101863178c7d22a501660078cf91cce386c4428e7680a70f0400c85810c62184c307862f00a500ee1e080190b0218c4309860f0c5e00ec029c575204100ee28483c1004200642c08015001e18c430b86890d0218bc343940b065e00dc27b92dd0072090406a81cd02fe3b0201bc1130031008600c85810c62184c307862f03d1006601083a1006e0f6467e8015079a010c0078e1f1fde1b3c3be80190c5e00ec28484b480770f041ec8e6b079a396419b83a10c5e3a24211838908fe35f40d08df3096900de01b802108822dc201bc021002a18c431780371d06375c1e181170b4100de02980210032005402c806b00c20f3c021808d0742022c367877d23ee01b41d0800f006e38446f18e0d066e032201bc3a1268e00ec6f78337127a0e2c6fd8425006e380a046c01500420064029805900d601841e78043074207348fd808b0d9e1df46d380cb0286389c7129129127a109471880371c71022e3ee800f1fde368a036c3a11ba6374419b893d0716376421280371bbd01861d0800f1c3e3774066803500c101ae02c805300420e8400c8015001e0f0c1dc8e1f1bba010c066806180e61b3c368920323ee490c9a38dff1bba003c70f86890d0e073403080d51b7a090469392530b0e059c6ca40618116385c4148e891afa02b423b8d9480b3014c01083a10032005400786890d021a1c2a4805907860ee498e8e1f0086033403986d10eee44b41cf8e7b003e0cd47f8857308de0d7c1ff84031a4e035404f8e4f01810166010805907c2152400c80e108860ba4102808d0bea361c68140598a9204ca02bcced19ea184c3178687085210bc216843d19e2170467c832308ea0f9a029c02107de038467a4021802a18c431780210b4e33f46ee8e8300ae0492010ca770032005400786310d121a0431786870042016c2d38e1f1bba36f4066805300d6396424092b300b23bc43cd81370ae638d49758d7c80b31524215800f1c3e1b3c36891f724864d1c75d8dff1a4e15c406a91f51d1a030473d8247030a46f2029c00f1c3e18c41b9841304020ffc14f8d26804318c431785a719f9006600c802119fa0f649b240218032014c2a4800f0c26183c010805907420f041e683d90af639ac72c8e1f066e033473286cf0dae1df43a0838b08463a240368dbc80b34d9471a800f0d121a0431792e88077003c70893471be1008600c80150c6218bc48e8ddc8033014c2a48015001e18bc061803b074200646e28cd71bba374c6e68dd7019a016c1e782450086374419b80211bb20164367877d23ce220c1c58dd508f610946b08ddf0abe37040aa81950506110c2de83f680b3003c7f78dc48043066421180dd1279006600c803b19fa0f3c6758053018633b40078cdf022e0e842a480150c62184c30786890d0200842bf8cdb027e4d1c3968787127a220c67c847b08f22b0466684430892068c1978cd31dc2115448982ca804333b41e78ceb066e018467383a10a92157c6808425071648c40078cdf02760084669401980760e84061800f0c621a24340862f006a00647088e41019a01cc36b8741065e36bc6708058803300ec0bb83cf0032392a0bbc03500b6014c061803b022e)) (q (ReplayFast.packedGroup 6 0x105418f4059801e3afc3f18e4708ba12f404c8d171c1d015e16d8f270d624824105834f072e0c8472384bc807f0c24018804d007e0164358805701ca0ac45778b7105b61ac49048d0d08ba32d402f40579562003c1848031009a00fc02c82b10d622bbc07282db00ae0ccc6678b7080b30dac60c807c80af07ac02b803f00620ac418486b115de039402c8d0d08ba017e0698ae880b3013422540579e7200c401f82b11b96039418486b115de0b6c07b80090229014616e8f26809b00c45b884af00ca00fe533802f945a4f7c017403b8b1629da017c03116e21abc028802f00b2342453b803b00ae165c0d78a1700de00fa01dc05916e23cb4028802f009a00ec176805f047e3fb202fc0310d5e316c0d78a1704a626d40378c5e80b30144017804d0076016462e82f317090166028802f00b2291a01fc04d007e328202ccf2d020a00ec7f682ad0e86017c88e80831fd2176c6404051809a086c01d8f2d062a00c429581dd16e21abc030806d020a10841408a770e9212bc3d7805100b2193484e81eb05f609742c0909108d64e7a036c04d007631742ed855080c300c402681dd1e5a342453b842115290146028903280b314ac026803b016605945d04057805e2e7a026cb711426013402c8a77001e015c01780310d5e0c241f8803b06122ad4151858f0baa01d41358a8680b300c402680571a120c2416e803b00b20b84173823314b1016602680570062193484e85811a1200ec3dc8ab280af015c18482dd00620c5418480d1095e3cb415987c307ba02d202bc00f00621abc18482dd00761a3c18a805700b244cc64682ef061a3c9c46c4059801e015c01886af06120fc453b803b00b20bb45bf87291745016653b803b00b22e8c5c9858f0c7e129202cc03b1e5a01840a7805880c3313426a8c3c80af003c01886af06120fc401d8f2d194a2e7c0a78c7e809b003c01d868f062a00c4184852b005e2dc4357804d0556082c2e591f905e901365b885031e5a14ac017803b10e62b8c581810501062c4201fc3a1006224842e481c504b62e842c587ac807700fc55c402f805e284c184803b0416018201dcb71005e2c6401d8c3506120b7401886af058600dc5e5402f96e200c43578309007e2ae4558802f0b02165c559863d0bb626ac0c087d714b21f1c0cb92870bbe170c02c402f80621abc326802f04360c245518a950c7e3cec943837514b22acc2ed8180807f2dc4347803b82ea00c655b805d00622ad455b8031052a2ae402680171a5e0c92018c04d156e00c45238a670c7628b41f5880300760b947b08fe9007e17e4930403180ae2ac4018830900d7082c599403194262ccc55b804d00620134533403180720c943f687312222075c0184057809a14ac01c805703ae0134184849b00c32a1c26a8a9480af28b45918ab6809b2adc02b802300f62ae40268a131b5628b2026c00f156e015c03d8ab90612018455a8179113e296455b805700460c943f6875902a201ec55c8309145a4aac07d804d18610186011815100ea2cca02bc3091562049c02b405995e6317a02bcab700f62ae414a830905b62dc43598c211569014e16d8a35052a129c3598c2080a31d0c88e8c451a7501261ad8a7680871674326909c8077017455c4037801e1e9a01ac081107900c60098b04805b43ac78383a721e9008697d87b10239006613e80158e86467c88e876b1a8a1a52008cd7f0d9a1d7c2fc880917f1003e00a86890656003c01b80190022005431886890d0218bc34383dd078a41f48108e6b1afa4efc2b9400f802a00dc1ee80370032004400a800f0c621a24340862f0d0e0cac06c83c51a96035c83e8039204238d42b98ddd1bfa123c75f8d48803318c4317802d0b4e00b40108011002a18c4309860f0c5e0f7c1e585a10afe0064716402d8022003c0188035005a3a12018c62f096e18c43178042804318c43178021006200ec021c80b1d0500ee9b28031802a0f7401080111d0a003c016ce190bf23a0a010c021002a03642848e4280430054738802d002a03646bb8e8100420f1491740219d0600447428e6320fa0082016c01501b20f7403f8014804311fc2a58aa8802300540088049038e4532008c02d01f60044010862f11de0054317812b181e0af2016c0150d120cac343800f0d1200b412080110c6218bc067402d82560052008c05d0ba200b426e80110076244401888f08077008431781f48023004401bc1f90029004601a80210062043c6a78631002200c408780150d121a0434383dd0ae500d61ed80148063005434483d4805b2dc400a86811ce2143a010c0150c62184c307862f00420f741e28e3503d2005401083dd1c6a0f4471283db1c5a07bc01b8dc8804318c431780bc80330a5c15c4015802a00640108031005a33d40458034805b008400c8031002a003c0168e191b8a383401bc52d006b18c43178aa6805b00b4317803507de065201ac02d074200540188043019a006403986cf23ee008401a8e73006e00ec2fc88711d0900ee59b85f91d0900de00a80211bae0064318862f1bee40842a49346806b00540108dd7003200c472a852d005a0e8402180cd00e61b443bb833908020d82018c021006200dc01a8e72806f4ca42048053107900d60168021006233d40078e19002a375c01a83b91cc600644428549006d00c601683b9001e) (q (ReplayFast.packedGroup 6 0x3a72039cee907463baa034c06907620e9c5b6909e80d30d541d5909b043a3de202ac4cb141900b60fe8eb0801f3ac45df800b00ca07ac12e83e514ee14f48d486af035e0e6c2088c150c9219d468184f50252003c8ad80a8801f217c479400b8cea1abc02a807300aa1abc005822d0185002e02a800b1d62003c615808d206a3ab40d2802d005604a48b08069015a3c84615802f14ee12e405e40ad879e0dda034c00b011a40d402a8cfb1d62003c01580691d5a36e42e684430832168c93885251fad003e02a86750d5e003a046c0550cea1abc00780ad09ea002c7588055005a00bc3578c2b025202e453b85a31dc2111c54b808d017b056c08d408d85ba08c404640b980aa30ac01586490cea02e48ad80c48173015400580ad088613d46158129005a00bc42f84b9099a048a056c00b0d5e143a049c3271ae101a63578330805b01540058bbf1d61002e02a84af0622015433a86af0016003e11693068017015433a86af00e612e408784af0a1219240349035085e035c53b802f015a024c334800f089e036c606800b005a406463b81ff11ea048c0838970805b057448f89dd130e26ec4b88eff018e00b2007c509206a015433a86af00e612e432484af01ae02b4034842f001d02b633a837306f2033401b894f04f1024e2578a77012621ec2c7810f0c92142442d8cd924be10c2049c10f00aa12bc284806914ee024c7598fd9074e3f82049c6490a121abc02a84af00d240d4217867500e6024c007c037129e057400740938cea01cc0878a7723c230ac280815b024d01a681a849923d635d45298567232e00aa02ac05501b60154034806504c501a602a8069017e0752034c4af089e02b4131400f821e31dc2578a770c923a2c48f800f257a01a408b86691f2901a611a8a7680ab015405c9035085e024c3248055017240d442d8191018238bc18380691a221eec2278419234e037a05cc4f50391015606c8449026604946818eb119f6019405c80b7056602f4162896d0892049475880b7017233ec681813300ca0acc05e85a3058a192433a86af01d63ab492d843b004a02cc02a80fc81d7168c33a869f0686047c07b40bd8c921abc09b80bd02721a7c695834901d504e632486751d5a15542af80b3262904de138828d0382179c9b1413399720c22092c447024a12bc05c80b701261924284885b105e0ebc09b866907ae0dcc0994137821e40d401786490cea33645d881371922155409180b300c504de81a86490cea16ec0598f948267043c53b8cd926ee497c2188501024f163c56a899c824b12bc0fc400b8016298a091c4cb11cd046e087827710be13244744117821e10c2049c109095e4d4c0498117015a037e32486af129e037c1598114822f044c084411580c63cb2089c4af0a120354659844e812712bc32486af01262fbc0738509089e17dc60041099a0613d427980d5018103f642f8f2c80ab2fc402a406783ca2daa007c00f00cd03de007812281d7003c26f40e7801e0fc202ac00f00a9038600781ce81bb003c20540d7801e072a067c00f0c550336007929e8193003c29440c5801e046a061c00f0fa902f6007856a8177003c4e840b5801e15f2059c00f16a502c60078c8c815b003c6b340a9801e1da2053c00f0ab5027e007860c8133003c5a54097801e44ca04ac00f1b5102360078c248117003c0754089801e47e2043c00f1b25020e00787948103003c2c24073801e08f2037c00f068901b6007868c80c3003c316405f91c6272c08289ae809f08345114031809e00c41848b71001e005c59985c90afa188c30c86210c4a02ec107404f805e1324521806100620a5401784c900be1fac88e830916e22ccc01282b714c63fa42e8804e80c300c414a802f0992017c3f687590e622ccc184820b00ba2c3c5a78b9116aa2dc407d82b714c6444c0448bc880bf01746018c8b0cb1016602e8fac807f28f41488a06806300fc53b80310caa07dc1b9805f09420d6c02c405f94ee00fc2c8806d18061fb43ac87b503ee00c402f801700de01845be8f5f163e08345b2406f8caa29dc01f859100da300c3f5874f0fda467c0fb837300620aec02e805f16e2140c184816305da01bc15490db2012136c227406f85da18d481392fd03be2de43638915193d01b601f81f700ba29dc2c889c30cba1fb488b919f09aa2e044aa8fed167d018602e8b27172229a4570405f94ee00fc0188a6306b6128432a81f706e6016615d8ca8807f00c453b84ab007e00bc2648b46807f017402c87eb0e9e1fb48cf803f00c2017c5c4882b14c5018602c87f50fd64474498814d1281017e02e80590fda467c7f683fa807f017402f403194ee00fc011807b0062017e5d68985116a31ca018c023095601ec02c87ed233e00c401784c917123b3407d8b71001e008c5c482db00f601643f687590d6605f40a4928501524cc461a85c5052a31ba018c87b00624bf43924059a42e4f6202bc00f010e15f2026c4c9005d012e599800f113e1acc01b91331da62fb410c403f804628c2018cb4725fa2e22017c02f14ce2a5426a8b71150e003c01880650612121c02686b1007e29dc025868f00ae32349438b57173e316c63f8975172e099c80981050232051c97e405780ae0b6c79386b100c20e5c02f805880c3308c53d85cd0136029c5e791fc80bf003c1908095069e) (ReplayFast.packedGroup 6 0x647e1405f8d2a17fc1708264802746a40094005800a00ba00fc39f09f600a400f82c6808b3c2c877805921f100d6288822080333aa402c8fc4802f017c7964009812603ec3598c0f05b6012c0be80d5006a00248ca801b17e20282004c0fb008a012c35982db02fa00d460780d512be02d400484150256028400e801b003e005c03782b10cd204a42278d75040610c4217857900763cb454d81051465005e7968017020a0062022c0fb0a120b6c3598067065e303c16d817d033e1acc2588d25016a345c0228f2d1b1e217a033cc0f01aa1acc2588edf086e1f3a004c33300da034c11d800880bb12dc1b6866c80b70e0453b4059874e29da02ac3ab14ed014e1d88a76809f128c53b4041874629da01fc38714ed00e609e805b030d00d60ce8e528063163c53b402385da2912002c00500e100660028a36802f001454f40138b920da409a4005a7be0012008c069131500161848011000a19545b880131462005c01c8c3505ba0c943f986c90fda1d648cf8151000a019c2e68a5b013e2b2c106929b158d005e002801316e200440a8807b05b61acc5658b3300aa3084563401396e20044009802f056e1acc16d807b02a2132454e8c211541004e5998b710886004400986550b4a00440a887130145004600880170032008c5b882db00f619543598af08047004400b88f7004601ec64d8031006a20f2018ca770062164c0eb827b248e1d349508a50806b01ec7dd9357052a024c8d14023800a00fa00cc0110caa00645b88035004600f408782b90126350a00cc0730021005e00c804102c6005a020c01900222dc433c803d1079008e00289e680330044002801916e2008c01fc0411461008e1698679197a20f200cc01116e2001400c80410d664a1c599401980f600145188a39056e014a00bc01100f6005c025820d15860a544538abe802f004403d89a5041a0a5445389a08023004401f8023002201ac00b898b131a0fac401805d134a0b940a68fe90fea021200bc023002e017464c80191442083451d82951fb5006600c804f15f22f42027c0a5009d0066176826707d600643b6816e8047016401189c111ee017403c8e3f05ca2a8203cc26700f2287c4c482ed020e006203cc25305ca3eaa02cc0e300470044011803f944a28f4531803f14ee00c42c981f2807f005c03c81d704fe3a8a011c0110046281c129805d1486294431a824d149a016453b80310b26075c01f40599f762e72011c16d02c601745a883eb10061db413382ed05ca34ec7f4801926820c6c12a8e3f04a2109c0c68847051d004600b80050caa28c455d8a4b00720014535830901ce1aac565809905da00441068a5a800b013464a809b000a34c4011805d00b2298c5be8c3b0b1a300c3f68759041a444c5e0409b809a325402c809b17820c943f68759015235fc59d40a9800a325402c809b1782017461d82e714c601cc41e409b80ba30ec19287ef000a04741068c3680d32dac4c74059800a173402c809b00d24e0c1068ed302ae10fa034c1f7064a1fb4002805900d21d648cf8067165501660498059000a07dc19287ed233e01a40a88b6b0fe61b244e6820d005e1334264929b13d501a647b8069000a14ac24d80af270501a6054867700d20012054c1f702a20c943f687b5146a4cac1a987c7000a144c40d87f30d92017494d831c80ab0b6c05d400589de008c19287ed0f8e1ed40a8807b000a4bec5f38b8e800b015450d802f09de008c59985c50cee0544002805516e202d43a284cd134d00165d3805509de008c03d8b8f0c6a25f40028a09140a341c5074055815213bc5b8802302a20c943f685310f6a2ccc02a841f0cee171405a88f680ab14ac27780231666054419287ed0a622dc403d8b8f0baa28d433b85c5005e02d402a40a989de008c19287f30d920f22052c63b22261b343ad85f91b69006631a80192345026660187eb223a05343fa4095819605c2046c1211cda2fc2041c35714ed01ce0258b7080e3132454f406f895e0192034cb71007b1734041400f8ab2158c030400da1d6439c26190588017002c324800d1fe2456c04c800d001e3fc48ad810f0a1240d4217864910b612bc0058675060e0b5c0cb80a517e20b3403085b3192214642e7402d8d160292006cf2d0c92003c2849035085e0c24016885b095e00f4223800d26a6253c6e182b303fd00360068bf0807b19240078509206a10bc184885b095e044c227882f02f500b671780d5181d003e1fc800f1d6200b401e833f077a10ca016ccfb1d62003c64386490cea00b409480b302c2006c0148537012a110c1bd402d805a3ab467d8eb1001e500c00586490cea3cb442f80ed01c20abc138826f0421015626681f0805b3ac400783cf19f60a34758800f24be192464386751e5a01bca01885f01da018429b8bf122ad003e0078cfb00ca19243578443088e00b43508c4f056500b6032800b005a003c2238261088629dc208802f099238fa007c00f00ca002c3578055035e00949488173042901560328cfb1d62340c27982b3190e3cb402a83c313b636fc7f8844c80ab00bc005806500aa33ec12e82b3190e192433a86af00d229dc202844915ee0324005802d001e01940178f2d04ba01541ac829900e60774038407389962a2a034c02d001e0424208806900e63b9c10e8e9a80e701cc10e8e9f0746)))) (q (q (ReplayFast.packedGroup 6 0x600592b3000a002c0118001021e02ec7c3802d1d523f1400c850923023f2c0ff8fa10d7e11fc21188f5129a007c49780f3055900b6738800a800323c405582ed01ca000408180a28047002c738802d00163cb40028b510a121e247ce80530046007a016c0050136047c075800b01760304016400b80162dc405a80bd02020f74074810a80172dc409080bd001607f48e4810a8017002c734812500aa0104036803f00e32864129808a80db002c08e40418082432202ac00b1cd2049491c8055023a431a02ac125247243d402a805389ca00ba005c12100a6002c05f812c801701b402992650016049402a80cf23924bc494980f126be17d47968b631e8204244f6406d9a16014e085800b80160f74091400b824a002c5b880b5017a01c42d1861b0b960432005c0df024a48e40298b710d7602d409185a30556460429e86ef019e090416a809b0015014e029806c824b02a4077807080ab033c5a840418082015486291a71de9048e05e8b70813f09bc04f405382463c0402990e48247010402a8efe824304045b840ef816a2dc206bc0b50a1d01e607780d703e23d4407a400b821201e2000c00103c1001600580048087010c002411f832e001208ec0011975046e0008e3e822f12ec0024115800215ba089c00111f10446000837c8213000449c410797b20012080c9e1000903f650b800481ef000424d40ed80022cf2075c00120110396000867a81c731dc00240e1996a001206fc0011c51036e00082e281b300046d840d78002282a06ac00113f1034e8c4800481a3254c00240cf99f60012066d09d0009032600084da818f342400240c59fd60012060c00124c502f63398004817712bc00240b98cce001205ac6af000902ce3308004815f197c00240ad8c9a0012054c64b000902960008a6a8147000453140a18002264204fc001061d026e000830c811f165c002408d8b360012045c00114d901de2ce800480eb19a400240738cda0012038c66f000901be332800480d7001435780650b0242740184065807a017c3eb8531141e039c54e85d500ea01a4542405f800200f4300929b1c7e039c54e4057800200143578a63008e015c5708d892229015e48480e700ae2e32023c0050062160c02340578baa242403a806916f9012e00082b2808f34245c5403d8012265200fc00114c9005e0008a2480272bec2ab80050cbe14dc04540099452043c7968b71107a0004002810114c606b400586af15422aac52b803704ba38fc7cf400196e20014026800100ca19a4004806f0026005c1b9801f0096043c2808a9900623f6200fc05f002f3cb40028013009a0024000800b0562015c3588aa114862a4c32092fd0e921d0c41e86c9223a1d3c15b86b9153a007c52a4013800a01bc0048065000219a4005804d002e0ac402b84870d6200f490480130b920b4c0238f2d08da2a845218a9b14ae05142ed816904d900f60028065000219a400b803d00bf00140f5806f0012013402b8f2d141e2a640ee8031000a01bc03280010cd20ac47d892930a662bf2023c00500ca000433480170e1a02d400280010562015c4c7898d134a0bc40e8401f8baa017a000c06b000a01dc038810f00e6015c7968001011e01bc04680030136011c7e6809f0a9e15347e28fcf274a10e401483a925e23ebc00f81111f0d027e4cf8abd0e22293204dc005011e0f64032408f800a01dc038810f00e601949598fc5007e0f8a000c00501ca026c000408d80e6082203bca9300e23e32039c071273a001403987e9000101ce0028073011a4c6c2c084650fd201c402b810f011e012426b8fc3278e262403b8372811f00147968071021e039416980730d6239242368f86811b001423280711db501ce00480711336015a000c00500e201945b880090a12043c73880730506023400c80011d1e0452000c00500e2043c00480651ce23aa48c085d900023e8406585091f96063428183151f262ec418581bd1f0e1c64921808f07fe45f48f08128811b3f2c6658d751f8e00a40af88c5005d01ce002806516e239c4038810f0012350c0398019256610ac32580ce80e72dc4038810f0012350c041807306e647841898f99241d01ce0028b71001201c408780651ce2350c01e8bf10fc60ca40d0811480e301cc00282db0d6239a4199405780ae24ea033c03f1f89015e00280650d6223dc16d809b11ea12cc793808d0cd20ac400b80d12412015c03380711219023600282db013202347f5409b83520012009c09b000a17243d1918900261f6a04dc0050f460d2a041c00500162dc203bc005021e29ec0fc809a80e3001451482db0d6201240418a312412289a033c0311461005e00280650cf219d40178067095e13dc038810f00ee2ddc8f989c7002e052c4784077800a01941ed806680e319fc1ea80052732019c33f80d1005e19d403284af09ee2ddc4e9807113ae04c44e38ff1013e01dc93a87ca813f10a472b4067800a19fc33a86792732027c033810f0135027e00286b1272a322403f409b8126271a033c07323890036033800c81333c9c35d407180e22c344bf407189ca01c2042c4c9179901ee00381b115a101e677e90df00aa014c86e91ab21b5019e649805900cd01c6270896880db3c14874805921e501ae0048b7080d3144c2fd85ab0fae10046604067a1ea416c26190f08033) (ReplayFast.packedGroup 5 0x2d4200bc46908ce0a2c13e40138506001a000c0b90001003e0598000801b01d40004009801226a2005c0831541001e02580008007000408781150096024c0018f2d16e200f426b898b000e033406380430b02267c01a899c800f000410d8e6904a600f426b804f1f7a01d47df803b000e267c28c883d26b61724374837124e6034a003c04f0436135c4ce898b03e2012422c81ec8007028c26b80a08003020c0008b71020e160400580bb1e5a2d4400680030b461aec003809301c239a400981051536028c507811b0bb6003a009ca33002e28142ed8253001f2c4c3b7400780022dc400580bb16a2003400186bb020e168c796800f0032004c6c18ff10f8a00941cd85ef000e011200cce69001602ec7dc92b300e2019c08e400f8d762dc400580b50b960aac087850918ea021c7a0815900c500360058f2d017602d407e800d001e2a64518810500320b7404c8097188500660008107001602ec73481131c123ee429980131fe23bd486280591aea431a007c0b50002041c2c0804d00ca28a2006c03d1f1a002c0008093021e02ec08380191f5e00f405a848708ae3b6c02484d509ae11cc4c981f10f3200dc3a6801080070004056807f00fa02dc00e801b040a04a45f1809f0549000600093bb1a1604b497880bf004e00a40788be90046000c007820680070004071812d25e2342c011929324ca0034345802f005a002c00093bb017e03c40148be9005602bc030806f0036009c05b91c9003e000c29c8b51006604bc9af8ec10102146c03c403382122d4487190e11dfa415c7e0906f09c2139c1258038805b007c16e82d70fc6000c0848efd20ae430c7e086d320dd00ae05385f4801b000497880291a1604b405f8be90016008c03791c924ca007c015916b23c20374017920906f20032015c3d90015008e077800125e203c4014801b004e04b40c280bf016e342c94980e324ca007c03980a9040e17d41cf802b26be0b4416b809d004500ae00180f901b6438c77e8fc121ba41bc212824b006604f404a4023800204b405f92f1005201cc054839f01c617d40138207252649945d880f9133d007e4f7800196e200047964019862200ac0488d75003100060058023021e000401f8f87017602d407e8005005a007c48480411f8601245254041801602ec00280b506e635e47d780f5006e042200fc119003e0bb4256402d807e002c00080bb016a0174011810f000a3f0401680c926d100fe0118092805b008c03140018046024c0058e710016008c08780011f8200147d080bb01d60e747e28f8700323aa40ff80cb11ea253428491811f96176423f801f155224bc156805b031d)) (q (ReplayFast.packedGroup 4 0x1a5c31f8a10800b2d440028003000216040518a0f0e6e1f7c02f400596e200145a8800300021604003816d00122cac16a80370186002c5b8800516a2135454c801d1539002e5458021151d00265b8800516a200bc04284c90996028c07f8a84800f2dc40028b510006000404785cb000e022401e84d7131602844c7899f1766176c62340078006023c03b800101ce03842f7807b175e0c446f040039e5a0024041816d020a001c056800b16e2033400980030236007c05a8015250e2c5a00ac0a314ae2dcc13484891e4a154c54e4013801205b40828b17001205b408280fb270600f2005c00902da041400540038006237a004c16d001201340514009809a00640048013141e295c4dc88ea80272dc40098019003602b4012800916e2004c00c801b015a0334041803d1526295c076805105ba18fc5b580c5002a233a004cb710026006400d80ad0012009408f803c804b172c011c06b1531002605680cd0236007c004811f05ae170c13a82e106321dac8cf87c704fa18247c28a9c8013000c004401f82362a645bd80310221006e04189090036047c00f8b8d0b86015c5c4401f803e242408f80b50b52008c2e48a8c804724245c480b10b9d007e4848679016a00dc07080d116fa2e245c68047003b1754034401b81aa07445b240198106) (q (ReplayFast.packedGroup 3 0x23c02680a3007a283c54d92870c7a176c0c08a56800b000c002808300122ccc0058f2d1e462d44000800d0b0207745bd8049020a133c26b9225189207c440180d70162137406c8006801701dc007800b16f5003e54c800b899e110c624400981062d440018001001e0024005804d007a112c01180d10b96045c0448218801700140eb804d01ee00f2004c0830006023403b800900f6131c2c0804d150a2a640348a9c80130024001800101ce20f2004c00503ae08340018077011a020c5a88f2d0b0203dc01e80930012135c4cf898f002218f428882690e86005c3624009814a296c555899c800b020c0268004800f) (ReplayFast.packedGroup 0 0x5b4001800101062d440048b33000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34569 : (runProg 6 (evenMask 217) (s34569,get4 s34569 0) p34569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h80 h84 h85 h87 h90 h104 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s34569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z7198 u80 80),(R u1 Z4 1)⟩,⟨Z958,Z5042,Z958,Z958⟩,⟨(R u46 Z1929 46),Z5646,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z6444,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4283 u90 90) u109 109),(R Z7466 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5133 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z5791 u107 107) u109 109),Z2210,Z2210⟩,⟨(R u126 Z3200 126),Z6690,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z452,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7765 u28 28),Z452⟩,⟨Z1589,(R (R Z5268 u106 106) u107 107),Z1589,Z1589⟩,⟨(R (R Z2453 u107 107) u109 109),Z6026,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),(R Z4889 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1768,Z5463,Z1768,Z1768⟩,⟨Z2666,(R Z6236 u80 80),Z2666,Z2666⟩,⟨Z3645,Z7039,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),Z7244,(R u65 Z25 65)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5678 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6530,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4475 u106 106),Z7564,(R Z296 u69 69)⟩,⟨Z1384,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1384,Z1384⟩,⟨Z2256,(R Z5821 u109 109),Z2256,Z2256⟩,⟨Z3258,Z6731,Z3258,Z3258⟩⟩,⟨⟨Z518,(R (R (R Z4790 u76 76) u90 90) u107 107),Z518,Z518⟩,⟨Z1637,(R Z5291 u109 109),Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z6078,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4917 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5483 u109 109),Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6300 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3725,(R (R Z7072 u28 28) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4091 u109 109),Z7275,(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5091 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u104 Z2061 104),(R Z5725 u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3031 57),Z6574,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4607 u107 107),Z7630,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5176 u20 20) u84 84),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5868,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3325,Z6756,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4832 u76 76),Z561,Z561⟩,⟨(R u65 Z1692 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z6130 u28 28),Z2608,Z2608⟩,⟨Z3550,Z6904,Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z4958 u109 109),Z811,Z811⟩,⟨(R u104 Z1849 104),(R Z5532 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2766,Z6350,Z2766,Z2766⟩,⟨Z3789,(R Z7128 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4171 u20 20) u84 84),(R Z7407 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5114 u20 20) u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2105,(R (R Z5766 u106 106) u109 109),Z2105,Z2105⟩,⟨Z3106,Z6632,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R Z4736 u76 76),(R Z7738 u28 28),(R u1 Z392 1)⟩,⟨Z1553,(R Z5212 u106 106),Z1553,Z1553⟩,⟨Z2404,Z5988,Z2404,Z2404⟩,⟨Z3376,(R Z6786 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4864 u76 76) u106 106),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1735,(R Z5402 u90 90),Z1735,Z1735⟩,⟨Z2647,Z6178,Z2647,Z2647⟩,⟨Z3609,(R Z6939 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5012 u106 106) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1868,Z5607,Z1868,Z1868⟩,⟨Z2837,Z6400,Z2837,Z2837⟩,⟨Z3833,Z7156,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,Z7208,(R u1 Z9 1)⟩,⟨(R Z969 u87 87),(R (R Z5059 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1951 104),Z5656,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),(R Z6496 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4347,(R Z7486 u80 80),Z247⟩,⟨(R Z1364 u28 28),(R (R Z5141 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,(R Z5797 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3206 126),Z6702,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z462,(R (R (R Z4763 u20 20) u76 76) u84 84),Z7792,Z462⟩,⟨Z1598,(R Z5272 u106 106),Z1598,Z1598⟩,⟨(R u104 Z2485 104),Z6036,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3433,(R Z6846 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4904 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5467 u106 106),Z1787,Z1787⟩,⟨(R u56 Z2671 56),(R Z6256 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3656,Z7045,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4014 u76 76) u107 107),(R Z7251 u28 28),(R u65 Z32 65)⟩,⟨(R u85 Z1105 85),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5691,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),(R Z6544 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4523 u109 109),(R Z7590 u28 28),(R u7 Z308 7)⟩,⟨Z1390,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1390,Z1390⟩,⟨Z2261,(R Z5828 u109 109),Z2261,Z2261⟩,⟨(R u126 Z3291 126),(R Z6738 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4797 u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1653 u80 80),(R Z5326 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2556,Z6098,Z2556,Z2556⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨Z761,(R Z4927 u106 106),Z761,Z761⟩,⟨Z1826,Z5493,Z1826,Z1826⟩,⟨Z2719,(R (R Z6312 u28 28) u80 80),Z2719,Z2719⟩,⟨Z3752,(R Z7078 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7290,(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2074 104),(R Z5731 u109 109),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3045 121),Z6592,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4627 u109 109),(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨(R u85 Z1481 85),(R (R Z5181 u20 20) u84 84),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5958,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3335,Z6761,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4845 u76 76),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6142,Z2613,Z2613⟩,⟨Z3568,Z6913,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),Z4965,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1853,(R Z5550 u106 106),Z1853,Z1853⟩,⟨(R u126 Z2815 126),(R Z6362 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R Z7133 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4191 u90 90),(R (R Z7434 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2143 46),(R Z5772 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3117,Z6644,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4741 u76 76) u106 106),(R Z7744 u28 28),(R u65 Z418 65)⟩,⟨Z1558,Z5221,Z1558,Z1558⟩,⟨Z2418,Z5996,Z2418,Z2418⟩,⟨Z3384,Z6799,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4869 u76 76) u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1744,Z5426,Z1744,Z1744⟩,⟨Z2652,Z6192,Z2652,Z2652⟩,⟨Z3614,(R Z6961 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5016 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z5615 u106 106),Z1885,Z1885⟩,⟨Z2863,(R Z6412 u28 28),Z2863,Z2863⟩,⟨Z3854,(R Z7173 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R u104 Z1962 104),(R Z5666 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),Z6506,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R Z4391 u109 109),Z7518,Z270⟩,⟨Z1370,(R (R Z5146 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2248,(R Z5805 u107 107),Z2248,Z2248⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4772 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1604 u87 87),(R (R Z5277 u107 107) u109 109),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u57 Z2509 57),Z6048,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,Z6860,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4908 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z5472 u106 106),Z1791,Z1791⟩,⟨Z2680,Z6272,Z2680,Z2680⟩,⟨Z3670,Z7051,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4035 u76 76),(R Z7256 u28 28),(R u1 Z36 1)⟩,⟨(R u85 Z1109 85),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u71 Z2016 71),(R (R Z5709 u106 106) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4559 u106 106) u109 109),(R Z7595 u28 28),(R u7 Z316 7)⟩,⟨Z1427,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5837 u109 109),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3303 126),Z6745,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z547,(R Z4807 u76 76),Z547,Z547⟩,⟨(R Z1657 u80 80),(R (R Z5344 u90 90) u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6108,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3528,Z6893,Z3528,Z3528⟩⟩,⟨⟨Z773,(R Z4939 u90 90),Z773,Z773⟩,⟨Z1833,Z5502,Z1833,Z1833⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6324 u80 80),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨Z3763,Z7093,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4146 u20 20) u84 84),(R Z7300 u80 80),(R u65 Z68 65)⟩,⟨(R u56 Z1191 56),(R (R Z5101 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5755 u106 106) u107 107),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 Z3057 121),Z6602,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4647 u109 109),Z7709,(R u71 Z361 71)⟩,⟨Z1496,(R (R Z5186 u20 20) u84 84),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5968,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3352,Z6772,Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4852 u76 76),Z625,Z625⟩,⟨Z1706,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1706,Z1706⟩,⟨Z2632,Z6158,Z2632,Z2632⟩,⟨Z3574,Z6923,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z4983 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),Z5580,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,Z6370,Z2825,Z2825⟩,⟨Z3823,Z7138,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,(R Z4218 u107 107),(R (R Z7445 u28 28) u80 80),Z163⟩,⟨(R u121 Z1276 121),(R (R Z5125 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2154 46),(R Z5777 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3121,Z6652,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u76 76),(R Z7748 u28 28),(R u65 Z427 65)⟩,⟨Z1566,Z5234,Z1566,Z1566⟩,⟨Z2427,Z6006,Z2427,Z2427⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4875 u76 76) u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1757,Z5436,Z1757,Z1757⟩,⟨Z2658,Z6206,Z2658,Z2658⟩,⟨Z3619,(R Z6994 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5021 u107 107) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R Z5625 u109 109),Z1897,Z1897⟩,⟨(R (R Z2874 u87 87) u120 120),Z6422,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,⟨Z3861,Z7185,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u76 76) u90 90),Z7224,(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R Z5068 u20 20) u84 84),(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R Z1975 u110 110),(R Z5671 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z6518,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,Z4467,(R Z7530 u28 28),Z291⟩,⟨Z1376,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1376,Z1376⟩,⟨Z2252,(R Z5816 u107 107),Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6721 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4784 u76 76) u90 90),Z503,Z503⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5286 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6064 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,Z6867,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z5479 u107 107),Z1814,Z1814⟩,⟨Z2695,Z6292,Z2695,Z2695⟩,⟨Z3715,Z7061,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,Z7269,(R u1 Z40 1)⟩,⟨Z1116,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5715 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z6566 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4583 u106 106),Z7609,(R u71 Z322 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5171 u20 20) u84 84) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5852,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3319,Z6750,Z3319,Z3319⟩⟩,⟨⟨Z553,(R Z4825 u76 76),Z553,Z553⟩,⟨(R u1 Z1666 1),(R (R Z5355 u90 90) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z6118,Z2590,Z2590⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩,⟨⟨Z779,(R Z4950 u90 90),Z779,Z779⟩,⟨(R u104 Z1845 104),(R Z5513 u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2757,(R Z6336 u80 80),Z2757,Z2757⟩,⟨Z3780,(R Z7118 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7354 u28 28),Z88⟩,⟨Z1222,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R (R Z5761 u106 106) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6622,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4706,Z7730,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 Z1541 126),(R (R Z5198 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5976,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3359,(R Z6780 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u69 69),(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1724,(R (R Z5392 u90 90) u109 109),Z1724,Z1724⟩,⟨Z2643,Z6168,Z2643,Z2643⟩,⟨Z3591,Z6928,Z3591,Z3591⟩⟩,⟨⟨Z869,Z4997,Z869,Z869⟩,⟨(R u104 Z1861 104),(R Z5598 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u56 Z2829 56),Z6390,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3828,Z7150,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4239,(R (R Z7451 u28 28) u80 80),(R Z189 u76 76)⟩,⟨(R Z1282 u90 90),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2197,(R Z5785 u106 106),Z2197,Z2197⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6664,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7753 u28 28),Z436⟩,⟨Z1582,(R Z5249 u107 107),Z1582,Z1582⟩,⟨(R (R Z2449 u107 107) u109 109),Z6018,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3417,Z6832,Z3417,Z3417⟩⟩,⟨⟨Z695,(R (R Z4881 u76 76) u109 109),Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5444 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,Z6220,Z2662,Z2662⟩,⟨Z3635,Z7009,Z3635,Z3635⟩⟩,⟨⟨(R Z938 u20 20),(R Z5031 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5631 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u56 Z2885 56),Z6436,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3868,(R (R Z7192 u28 28) u80 80),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7199 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5050,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,Z5649,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6446,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),(R Z7470 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R Z5136 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2212,(R (R Z5794 u107 107) u109 109),Z2212,Z2212⟩,⟨(R u126 Z3201 126),Z6694,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z453,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z7768 u28 28),Z453⟩,⟨Z1591,(R (R Z5269 u106 106) u109 109),Z1591,Z1591⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3427,(R Z6842 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4892 u76 76),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1770,(R (R Z5464 u106 106) u107 107),Z1770,Z1770⟩,⟨(R u56 Z2667 56),Z6240,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3647,Z7040,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4007 u76 76),(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5679 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z6532,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u109 109),(R Z7578 u28 28),(R u7 Z304 7)⟩,⟨Z1385,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1385,Z1385⟩,⟨Z2257,(R Z5822 u109 109),Z2257,Z2257⟩,⟨Z3259,Z6732,Z3259,Z3259⟩⟩,⟨⟨Z519,(R (R Z4792 u76 76) u90 90),Z519,Z519⟩,⟨Z1639,Z5297,Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4919 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z5484 u109 109),Z1820,Z1820⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6306 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3729,(R Z7073 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,Z7276,(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2067 104),(R Z5726 u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3032 57),Z6576,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R Z4614 u107 107),(R Z7688 u28 28),Z334⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5177 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z5871,Z2310,Z2310⟩,⟨Z3326,Z6757,Z3326,Z3326⟩⟩,⟨⟨Z564,(R Z4836 u76 76),Z564,Z564⟩,⟨(R u65 Z1694 65),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6132 u28 28),Z2610,Z2610⟩,⟨Z3563,Z6906,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1850 104),(R (R Z5542 u106 106) u107 107),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u126 Z2803 126),Z6352,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3795,(R Z7129 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4175 u20 20) u84 84),(R Z7409 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z5767 u106 106) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3107,Z6638,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z396 1),(R Z4737 u76 76),(R Z7740 u28 28),(R u1 Z396 1)⟩,⟨Z1554,(R Z5214 u109 109),Z1554,Z1554⟩,⟨Z2407,(R Z5990 u28 28),Z2407,Z2407⟩,⟨Z3378,(R Z6789 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4866 u76 76) u106 106),Z652,Z652⟩,⟨Z1736,(R Z5410 u90 90),Z1736,Z1736⟩,⟨Z2648,Z6180,Z2648,Z2648⟩,⟨Z3610,(R Z6940 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5013 u106 106) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R (R Z5608 u106 106) u107 107),Z1871,Z1871⟩,⟨Z2838,Z6406,Z2838,Z2838⟩,⟨Z3835,Z7167,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3895 u76 76),Z7211,(R u1 Z12 1)⟩,⟨(R u85 Z1056 85),(R (R Z5060 u20 20) u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u104 Z1953 104),(R (R Z5663 u106 106) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,Z4371,(R Z7491 u28 28),Z267⟩,⟨(R Z1365 u28 28),(R (R Z5142 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R Z5800 u107 107),Z2244,Z2244⟩,⟨(R u126 Z3208 126),Z6708,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4764 u20 20) u76 76) u84 84),Z7828,(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1600 u87 87),(R Z5273 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u104 Z2488 104),Z6040,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3441,(R Z6847 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5468 u106 106),Z1788,Z1788⟩,⟨(R u56 Z2672 56),Z6260,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3661,Z7046,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u76 76),(R Z7253 u28 28),(R u65 Z33 65)⟩,⟨(R u85 Z1106 85),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5693,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),(R Z6546 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4531,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨Z1391,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1391,Z1391⟩,⟨Z2262,(R Z5831 u109 109),Z2262,Z2262⟩,⟨(R u126 Z3293 126),Z6740,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4798 u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1654,(R (R Z5330 u90 90) u106 106),Z1654,Z1654⟩,⟨Z2560,Z6100,Z2560,Z2560⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨Z764,(R Z4929 u109 109),Z764,Z764⟩,⟨Z1827,Z5494,Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6316 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,(R Z7079 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4131 u20 20) u84 84),(R (R Z7297 u28 28) u80 80),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5736,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u121 Z3046 121),Z6594,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4635 u109 109),(R Z7695 u28 28),(R u7 Z339 7)⟩,⟨(R u85 Z1484 85),(R (R Z5182 u20 20) u84 84),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5960,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3339,Z6762,Z3339,Z3339⟩⟩,⟨⟨Z609,(R Z4847 u76 76),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5378 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6144,Z2619,Z2619⟩,⟨Z3569,Z6914,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R Z4969 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,(R Z5560 u109 109),Z1854,Z1854⟩,⟨(R u126 Z2816 126),(R Z6364 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7134 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4199,(R Z7436 u80 80),Z141⟩,⟨(R u57 Z1245 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2147 46),(R Z5773 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3118,Z6646,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z421 65),(R Z4745 u76 76),(R Z7745 u28 28),(R u65 Z421 65)⟩,⟨Z1559,(R Z5225 u106 106),Z1559,Z1559⟩,⟨Z2423,Z5998,Z2423,Z2423⟩,⟨Z3385,Z6802,Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4870 u76 76) u107 107),Z657,Z657⟩,⟨Z1750,Z5427,Z1750,Z1750⟩,⟨Z2655,(R Z6194 u28 28),Z2655,Z2655⟩,⟨Z3615,Z6984,Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5017 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5616 u106 106),Z1893,Z1893⟩,⟨Z2865,Z6414,Z2865,Z2865⟩,⟨Z3858,(R Z7178 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7219,(R u1 Z16 1)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨(R u104 Z1963 104),(R Z5667 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,Z4399,Z7520,Z287⟩,⟨Z1372,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1372,Z1372⟩,⟨Z2249,(R Z5806 u107 107),Z2249,Z2249⟩,⟨(R (R Z3232 u61 61) u64 64),Z6714,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4774 u76 76) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1605 u87 87),(R Z5278 u107 107),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,Z6861,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4910 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R (R Z5473 u107 107) u109 109),Z1794,Z1794⟩,⟨(R u56 Z2683 56),Z6284,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3703,(R Z7058 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u76 76),Z7262,(R u1 Z37 1)⟩,⟨(R u85 Z1112 85),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u71 Z2018 71),(R Z5710 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6560 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4567 u106 106),(R Z7596 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5841,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z6746,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z548,(R Z4811 u76 76),Z548,Z548⟩,⟨(R Z1658 u80 80),(R Z5345 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6110 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3530,Z6894,Z3530,Z3530⟩⟩,⟨⟨Z774,(R Z4940 u90 90),Z774,Z774⟩,⟨Z1834,Z5505,Z1834,Z1834⟩,⟨Z2746,(R Z6326 u80 80),Z2746,Z2746⟩,⟨Z3775,(R Z7097 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7303 u80 80),(R u65 Z69 65)⟩,⟨(R u56 Z1197 56),(R (R Z5102 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z5757 u106 106) u107 107),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u121 Z3059 121),Z6604,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4659,Z7714,(R u71 Z363 71)⟩,⟨(R u126 Z1530 126),(R (R Z5188 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5970 u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3353,Z6773,Z3353,Z3353⟩⟩,⟨⟨Z626,(R Z4857 u76 76),Z626,Z626⟩,⟨Z1712,(R (R Z5383 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2634,Z6160,Z2634,Z2634⟩,⟨Z3575,Z6924,Z3575,Z3575⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z4990,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1858,Z5583,Z1858,Z1858⟩,⟨(R u56 Z2826 56),Z6374,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3824,Z7141,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4221 u109 109),(R (R Z7446 u28 28) u80 80),(R Z164 u20 20)⟩,⟨(R u121 Z1277 121),(R (R Z5126 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u58 58),(R Z5778 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3123,Z6658,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7750 u28 28),(R u65 Z428 65)⟩,⟨Z1574,(R Z5237 u106 106),Z1574,Z1574⟩,⟨Z2435,Z6008,Z2435,Z2435⟩,⟨Z3412,Z6814,Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R Z4876 u76 76) u109 109),Z683,Z683⟩,⟨(R Z1759 u106 106),Z5438,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2659,Z6208,Z2659,Z2659⟩,⟨Z3620,(R Z6997 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5022 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,(R Z5626 u109 109),Z1903,Z1903⟩,⟨(R (R Z2875 u87 87) u120 120),Z6424,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,⟨Z3862,(R Z7188 u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u76 76),(R Z7238 u28 28),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z5069 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1977,(R (R Z5672 u107 107) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6522,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,Z4471,Z7539,Z293⟩,⟨Z1377,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1377,Z1377⟩,⟨Z2253,(R Z5817 u109 109),Z2253,Z2253⟩,⟨Z3254,Z6723,Z3254,Z3254⟩⟩,⟨⟨Z512,(R (R Z4785 u76 76) u90 90),Z512,Z512⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5287 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6068,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,Z6878,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4914 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R Z5480 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,(R Z6294 u80 80),Z2700,Z2700⟩,⟨Z3716,Z7064,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,Z7270,(R u1 Z41 1)⟩,⟨Z1118,(R (R Z5088 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5716 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4587 u106 106),Z7614,(R u71 Z327 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5172 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u46 Z2297 46),Z5855,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3321,Z6751,Z3321,Z3321⟩⟩,⟨⟨Z555,(R (R Z4828 u76 76) u106 106),Z555,Z555⟩,⟨(R u1 Z1668 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2598,Z6120,Z2598,Z2598⟩,⟨Z3546,Z6899,Z3546,Z3546⟩⟩,⟨⟨Z780,(R Z4951 u90 90),Z780,Z780⟩,⟨Z1846,Z5516,Z1846,Z1846⟩,⟨(R u85 Z2758 85),(R Z6340 u80 80),(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3782,Z7121,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7355 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5109 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5762 u106 106) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6626,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4719,(R Z7733 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u126 Z1542 126),(R (R Z5200 u90 90) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2370 46),Z5978,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3372,(R Z6782 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4861 u76 76) u106 106),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1726,(R (R Z5393 u90 90) u109 109),Z1726,Z1726⟩,⟨Z2644,Z6172,Z2644,Z2644⟩,⟨Z3593,(R (R Z6936 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z873,(R Z5004 u109 109),Z873,Z873⟩,⟨(R u104 Z1862 104),(R Z5600 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u56 Z2830 56),Z6392,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3829,Z7152,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4274 u90 90) u106 106),(R (R Z7452 u28 28) u80 80),(R Z190 u84 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R Z5788 u106 106),Z2198,Z2198⟩,⟨(R u126 Z3195 126),Z6666,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z7757 u28 28),Z440⟩,⟨Z1583,(R Z5250 u109 109),Z1583,Z1583⟩,⟨(R (R Z2450 u107 107) u109 109),Z6020,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3420,Z6835,Z3420,Z3420⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4882 u76 76) u109 109),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1763 u106 106),(R Z5446 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z6224,Z2663,Z2663⟩,⟨Z3641,Z7012,Z3641,Z3641⟩⟩,⟨⟨(R Z940 u20 20),(R Z5034 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5637,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6438,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,⟨Z3875,(R Z7193 u80 80),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R Z7200 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u46 Z1933 46),(R Z5653 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2941 57),Z6448,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,(R Z7483 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1358,Z1358⟩,⟨Z2213,(R (R Z5795 u107 107) u109 109),Z2213,Z2213⟩,⟨(R u126 Z3203 126),Z6698,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z456,(R (R (R Z4761 u20 20) u76 76) u84 84),Z7773,Z456⟩,⟨Z1592,(R Z5270 u106 106),Z1592,Z1592⟩,⟨Z2461,Z6030,Z2461,Z2461⟩,⟨Z3428,(R Z6844 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z705,(R Z4893 u76 76),Z705,Z705⟩,⟨Z1771,(R (R Z5465 u106 106) u109 109),Z1771,Z1771⟩,⟨Z2668,Z6244,Z2668,Z2668⟩,⟨Z3649,Z7042,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u76 76) u106 106),(R Z7249 u28 28),(R u65 Z27 65)⟩,⟨(R u85 Z1103 85),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1996 7),(R Z5683 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z6538 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4515 u106 106),(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨Z1388,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1388,Z1388⟩,⟨Z2258,(R Z5824 u109 109),Z2258,Z2258⟩,⟨Z3260,(R Z6733 u80 80),Z3260,Z3260⟩⟩,⟨⟨Z531,(R (R Z4793 u76 76) u90 90),Z531,Z531⟩,⟨Z1643,Z5305,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6092,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,(R Z6886 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4920 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,(R Z5486 u109 109),Z1821,Z1821⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6308 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R Z7074 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4107,Z7287,(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),(R Z5728 u109 109),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3033 57),Z6580,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4618 u107 107),(R Z7689 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R Z5178 u20 20) u84 84),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5954,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3327,Z6758,Z3327,Z3327⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4839 u76 76) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6136,Z2611,Z2611⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1851 104),(R (R Z5543 u106 106) u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2806 126),Z6358,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3801,(R Z7130 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4183 u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2140,(R Z5768 u106 106),Z2140,Z2140⟩,⟨Z3114,Z6640,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z398 1),(R Z4739 u76 76),(R Z7741 u28 28),(R u1 Z398 1)⟩,⟨Z1555,Z5215,Z1555,Z1555⟩,⟨Z2413,(R Z5992 u28 28),Z2413,Z2413⟩,⟨Z3380,(R Z6791 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z653,(R (R Z4867 u76 76) u106 106),Z653,Z653⟩,⟨Z1737,(R Z5421 u106 106),Z1737,Z1737⟩,⟨Z2649,Z6182,Z2649,Z2649⟩,⟨Z3611,(R Z6942 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z897,(R Z5014 u106 106),Z897,Z897⟩,⟨Z1873,(R (R Z5609 u106 106) u109 109),Z1873,Z1873⟩,⟨Z2851,Z6408,Z2851,Z2851⟩,⟨Z3837,Z7168,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),Z7212,(R u1 Z13 1)⟩,⟨(R u85 Z1058 85),(R (R Z5062 u20 20) u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u104 Z1954 104),(R (R Z5664 u106 106) u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,Z4379,(R Z7512 u28 28),Z268⟩,⟨Z1368,(R (R Z5143 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2245,(R Z5801 u107 107),Z2245,Z2245⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6710,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4767 u20 20) u76 76) u84 84),Z7850,(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1601 u87 87),(R Z5275 u106 106),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u104 Z2497 104),(R Z6044 u80 80),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3443,Z6849,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4906 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z5469 u106 106),Z1789,Z1789⟩,⟨(R u56 Z2677 56),Z6264,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4027 u76 76),(R Z7254 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1107 85),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5696,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2964 121),(R Z6554 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4539,(R Z7593 u28 28),(R u7 Z314 7)⟩,⟨Z1392,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1392,Z1392⟩,⟨Z2264,(R Z5833 u109 109),Z2264,Z2264⟩,⟨(R u126 Z3294 126),Z6741,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4803 u76 76) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1655 u80 80),(R Z5333 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2576,Z6102,Z2576,Z2576⟩,⟨Z3506,(R Z6891 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z770,(R Z4937 u90 90),Z770,Z770⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z6318 u80 80),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨Z3756,(R Z7080 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4135 u20 20) u84 84),(R Z7298 u80 80),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2078 104),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3048 121),Z6596,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4643 u109 109),Z7705,(R u7 Z340 7)⟩,⟨Z1485,(R (R Z5183 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5962,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3341,(R Z6764 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z4848 u76 76),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6148,Z2620,Z2620⟩,⟨Z3570,Z6915,Z3570,Z3570⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z4971 u109 109),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u104 Z1855 104),(R Z5561 u109 109),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2818 126),Z6366,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7135 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z152,Z4211,(R Z7440 u80 80),Z152⟩,⟨(R u57 Z1248 57),(R (R Z5122 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),(R Z5774 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3119,Z6648,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),(R Z4746 u76 76),(R Z7746 u28 28),(R u65 Z422 65)⟩,⟨Z1560,(R Z5227 u109 109),Z1560,Z1560⟩,⟨Z2425,Z6002,Z2425,Z2425⟩,⟨Z3386,Z6804,Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z4872 u76 76) u107 107),Z663,Z663⟩,⟨Z1751,(R Z5433 u106 106),Z1751,Z1751⟩,⟨Z2656,Z6200,Z2656,Z2656⟩,⟨Z3616,Z6986,Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R Z5019 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5618 u107 107),Z1894,Z1894⟩,⟨Z2868,Z6416,Z2868,Z2868⟩,⟨Z3859,Z7180,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3982 u76 76),Z7220,(R u1 Z17 1)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R Z5066 u20 20) u84 84),(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨(R u104 Z1966 104),(R Z5668 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2952 121),Z6510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z288,Z4407,(R Z7522 u28 28),Z288⟩,⟨Z1373,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1373,Z1373⟩,⟨Z2250,(R Z5810 u107 107),Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),Z6715,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4775 u76 76) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R Z5283 u107 107),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6058,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3449,Z6865,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,(R Z5474 u107 107),Z1797,Z1797⟩,⟨(R Z2690 u20 20),Z6286,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3712,Z7059,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,Z7265,(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5711 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z6562 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4570 u106 106),Z7605,(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5168 u20 20) u84 84) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5842,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3317,Z6748,Z3317,Z3317⟩⟩,⟨⟨Z550,(R (R Z4816 u76 76) u106 106),Z550,Z550⟩,⟨Z1659,(R (R Z5353 u90 90) u106 106),Z1659,Z1659⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6112 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩,⟨⟨Z775,(R Z4946 u90 90),Z775,Z775⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨(R u85 Z2749 85),(R Z6328 u80 80),(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨Z3776,Z7100,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨(R u56 Z1202 56),(R (R Z5104 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5759 u106 106) u107 107),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4679,Z7716,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u126 Z1535 126),(R (R Z5189 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5972 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3355,Z6775,Z3355,Z3355⟩⟩,⟨⟨Z628,(R Z4858 u76 76),Z628,Z628⟩,⟨Z1715,(R (R Z5390 u90 90) u109 109),Z1715,Z1715⟩,⟨Z2640,Z6162,Z2640,Z2640⟩,⟨Z3579,Z6925,Z3579,Z3579⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z4992 u106 106),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1859,(R Z5588 u106 106),Z1859,Z1859⟩,⟨(R u56 Z2827 56),Z6378,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3826,Z7148,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4223 u109 109),(R (R Z7449 u28 28) u80 80),(R Z166 u20 20)⟩,⟨(R u121 Z1279 121),(R (R Z5127 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5781 u106 106),Z2194,Z2194⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6660,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7751 u28 28),(R u65 Z430 65)⟩,⟨Z1578,(R Z5239 u109 109),Z1578,Z1578⟩,⟨Z2437,Z6014,Z2437,Z2437⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z684,(R (R Z4877 u76 76) u109 109),Z684,Z684⟩,⟨(R Z1760 u106 106),Z5439,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,Z6212,Z2660,Z2660⟩,⟨Z3632,(R Z6999 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z917,(R Z5028 u107 107),Z917,Z917⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5628 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6428,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨Z3864,(R Z7189 u80 80),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3995 u76 76),Z7240,(R u65 Z22 65)⟩,⟨Z1088,(R (R Z5071 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5673 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4473 u106 106),Z7542,(R Z294 u69 69)⟩,⟨Z1378,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1378,Z1378⟩,⟨Z2254,(R Z5818 u109 109),Z2254,Z2254⟩,⟨Z3255,Z6724,Z3255,Z3255⟩⟩,⟨⟨Z514,(R (R Z4787 u76 76) u90 90),Z514,Z514⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5288 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z6879,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4915 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R Z5481 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2706,(R Z6296 u80 80),Z2706,Z2706⟩,⟨Z3718,Z7065,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4082 u106 106),Z7272,(R u1 Z42 1)⟩,⟨Z1119,(R (R Z5089 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u104 Z2057 104),(R (R Z5717 u107 107) u109 109),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3029 57),Z6570,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4590 u107 107) u109 109),Z7616,(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5173 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2299 46),Z5862,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩,⟨⟨Z557,(R (R Z4829 u76 76) u107 107),Z557,Z557⟩,⟨(R u1 Z1672 1),(R (R Z5365 u90 90) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z6126,Z2602,Z2602⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩,⟨⟨Z782,Z4955,Z782,Z782⟩,⟨Z1847,Z5517,Z1847,Z1847⟩,⟨(R u85 Z2761 85),(R Z6342 u80 80),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3783,Z7124,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4162 u20 20) u84 84),(R Z7360 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5111 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2097 57),(R (R Z5763 u106 106) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6628,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7734 u28 28),Z387⟩,⟨(R u126 Z1546 126),(R Z5201 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3373,(R (R Z6783 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z4862 u76 76) u106 106),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1729,(R (R Z5395 u90 90) u109 109),Z1729,Z1729⟩,⟨Z2645,(R Z6174 u80 80),Z2645,Z2645⟩,⟨Z3594,(R Z6937 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z882,Z5006,Z882,Z882⟩,⟨(R u104 Z1863 104),Z5602,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u56 Z2831 56),Z6394,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3830,Z7154,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4275 u90 90) u106 106),(R Z7461 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5131 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R (R Z5789 u107 107) u109 109),Z2200,Z2200⟩,⟨(R u126 Z3197 126),Z6670,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z443,(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z7763 u28 28),Z443⟩,⟨Z1585,(R Z5258 u106 106),Z1585,Z1585⟩,⟨(R Z2451 u109 109),Z6022,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3422,(R Z6839 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4887 u76 76),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1764 u106 106),(R Z5454 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2664,Z6226,Z2664,Z2664⟩,⟨Z3642,Z7018,Z3642,Z3642⟩⟩,⟨⟨(R Z942 u20 20),(R Z5035 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5642,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6440,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨Z3880,(R Z7194 u80 80),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,Z7207,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z5058 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z1942 46),(R Z5655 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2945 57),(R Z6494 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4335 u107 107),(R Z7484 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z5796 u107 107),Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z6700,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,(R (R (R Z4762 u20 20) u76 76) u84 84),Z7778,Z459⟩,⟨Z1595,(R Z5271 u106 106),Z1595,Z1595⟩,⟨(R u46 Z2467 46),Z6032,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3430,(R Z6845 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),(R Z4897 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z5466 u106 106),Z1773,Z1773⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3651,(R Z7043 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4011 u76 76) u106 106),(R Z7250 u28 28),(R u65 Z31 65)⟩,⟨(R u85 Z1104 85),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u7 Z1997 7),(R Z5686 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6542 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4518 u107 107),(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨Z1389,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨Z2259,(R Z5827 u109 109),Z2259,Z2259⟩,⟨Z3261,Z6735,Z3261,Z3261⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1650,(R (R Z5317 u90 90) u106 106),Z1650,Z1650⟩,⟨(R u121 Z2550 121),Z6094,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R Z4921 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1822,(R Z5487 u109 109),Z1822,Z1822⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6310 u28 28) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3742,(R Z7075 u80 80),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4121 u20 20) u84 84),Z7288,(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2071 104),(R Z5730 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3034 57),Z6588,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4619 u107 107),(R Z7690 u28 28),(R u7 Z336 7)⟩,⟨Z1476,(R (R Z5179 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5956,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3333,Z6760,Z3333,Z3333⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4840 u76 76) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2612,Z6138,Z2612,Z2612⟩,⟨Z3566,Z6911,Z3566,Z3566⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4962,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1852,(R Z5545 u106 106),Z1852,Z1852⟩,⟨(R u126 Z2807 126),Z6360,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3803,(R Z7131 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4187 u20 20) u84 84),(R Z7415 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2141 46),(R Z5770 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3115,Z6642,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z415 65),(R Z4740 u76 76),(R Z7742 u28 28),(R u65 Z415 65)⟩,⟨Z1557,Z5218,Z1557,Z1557⟩,⟨Z2415,Z5994,Z2415,Z2415⟩,⟨Z3382,Z6798,Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R (R Z4868 u76 76) u107 107) u109 109),Z654,Z654⟩,⟨Z1741,(R Z5423 u109 109),Z1741,Z1741⟩,⟨Z2651,Z6184,Z2651,Z2651⟩,⟨Z3613,Z6957,Z3613,Z3613⟩⟩,⟨⟨Z909,(R Z5015 u106 106),Z909,Z909⟩,⟨Z1879,(R Z5613 u106 106),Z1879,Z1879⟩,⟨Z2862,(R Z6410 u28 28),Z2862,Z2862⟩,⟨Z3839,Z7170,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3975 u76 76),Z7213,(R u1 Z14 1)⟩,⟨(R u85 Z1067 85),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1957,(R Z5665 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6504,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R Z4383 u106 106),Z7514,Z269⟩,⟨Z1369,(R (R Z5144 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2246,(R Z5802 u107 107),Z2246,Z2246⟩,⟨Z3211,Z6712,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4768 u76 76) u90 90),Z7852,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1603 u87 87),(R Z5276 u106 106),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6046,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3445,Z6852,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4907 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5471 u106 106),Z1790,Z1790⟩,⟨(R u56 Z2678 56),Z6268,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3666,Z7050,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),(R Z7255 u28 28),Z35⟩,⟨(R u85 Z1108 85),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5700,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4554 u106 106) u107 107),(R Z7594 u28 28),(R u7 Z315 7)⟩,⟨Z1393,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1393,Z1393⟩,⟨Z2285,(R Z5834 u109 109),Z2285,Z2285⟩,⟨(R u126 Z3302 126),Z6744,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4804 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1656 u80 80),(R (R Z5342 u90 90) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6104,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3527,Z6892,Z3527,Z3527⟩⟩,⟨⟨Z771,(R Z4938 u90 90),Z771,Z771⟩,⟨Z1832,Z5499,Z1832,Z1832⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z6322 u80 80),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨Z3757,(R Z7085 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4139 u20 20) u84 84),(R Z7299 u80 80),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5098 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R Z5754 u106 106) u107 107),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z3055 121),Z6600,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4646 u109 109),Z7708,(R u7 Z342 7)⟩,⟨(R u85 Z1487 85),(R (R Z5185 u20 20) u84 84),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5964,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R Z4849 u76 76) u106 106),Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z5381 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6154,Z2623,Z2623⟩,⟨Z3572,(R Z6922 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R Z4981 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1856 104),(R Z5565 u109 109),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2821 u120 120),Z6368,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3822,(R Z7136 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4215 u106 106),(R (R Z7444 u28 28) u80 80),(R Z162 u20 20)⟩,⟨(R u121 Z1274 121),(R (R Z5123 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z5775 u106 106),Z2151,Z2151⟩,⟨Z3120,Z6650,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u76 76),(R Z7747 u28 28),(R u65 Z424 65)⟩,⟨Z1564,Z5231,Z1564,Z1564⟩,⟨Z2426,Z6004,Z2426,Z2426⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4874 u76 76) u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1754,(R Z5435 u109 109),Z1754,Z1754⟩,⟨Z2657,Z6202,Z2657,Z2657⟩,⟨Z3617,(R Z6993 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5020 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5623 u107 107),Z1895,Z1895⟩,⟨(R (R Z2873 u87 87) u120 120),Z6418,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,⟨Z3860,Z7181,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3983 u76 76),Z7223,(R u1 Z18 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5067 u20 20) u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1969,(R Z5670 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R Z4434 u107 107),(R Z7528 u28 28),Z290⟩,⟨Z1375,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1375,Z1375⟩,⟨Z2251,(R Z5812 u107 107),Z2251,Z2251⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6716 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4782 u76 76),Z493,Z493⟩,⟨Z1614,(R Z5285 u109 109),Z1614,Z1614⟩,⟨(R u57 Z2524 57),Z6060,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3469,Z6866,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R Z5475 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2694,Z6288,Z2694,Z2694⟩,⟨Z3713,Z7060,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u90 90),Z7268,(R u1 Z39 1)⟩,⟨Z1115,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1115,Z1115⟩,⟨(R u71 Z2021 71),(R Z5713 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z6564 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u106 106),Z7608,(R u71 Z320 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5846,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3318,(R Z6749 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z551,(R (R Z4817 u76 76) u107 107),Z551,Z551⟩,⟨(R u1 Z1663 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z6114,Z2589,Z2589⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩,⟨⟨Z777,(R Z4947 u90 90),Z777,Z777⟩,⟨(R Z1843 u40 40),(R Z5511 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u85 Z2755 85),(R Z6334 u80 80),(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3778,Z7103,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7353 u28 28),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6620,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4691,Z7728,(R u71 Z366 71)⟩,⟨(R u126 Z1536 126),(R (R Z5192 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5974,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3357,(R Z6779 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z631,(R (R (R Z4859 u76 76) u106 106) u107 107),Z631,Z631⟩,⟨Z1723,(R (R Z5391 u90 90) u109 109),Z1723,Z1723⟩,⟨Z2642,Z6164,Z2642,Z2642⟩,⟨Z3589,Z6926,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4994 u109 109),Z864,Z864⟩,⟨Z1860,(R Z5590 u109 109),Z1860,Z1860⟩,⟨(R u56 Z2828 56),Z6386,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3827,Z7149,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4231,(R (R Z7450 u28 28) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5784 u106 106),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6662,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z7752 u28 28),(R u65 Z431 65)⟩,⟨Z1580,(R Z5248 u106 106),Z1580,Z1580⟩,⟨(R (R Z2448 u107 107) u109 109),Z6016,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩,⟨⟨Z686,(R (R Z4879 u76 76) u109 109),Z686,Z686⟩,⟨Z1761,Z5442,Z1761,Z1761⟩,⟨Z2661,Z6218,Z2661,Z2661⟩,⟨Z3633,Z7003,Z3633,Z3633⟩⟩,⟨⟨Z935,(R Z5029 u109 109),Z935,Z935⟩,⟨(R Z1920 u69 69),(R Z5630 u109 109),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2877 u87 87),Z6434,(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨Z3866,(R Z7191 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3999 u76 76),Z7241,(R u65 Z23 65)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5072 u20 20) u84 84),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5676 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6526,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4474 u106 106),Z7548,(R Z295 u69 69)⟩,⟨Z1379,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1379,Z1379⟩,⟨Z2255,(R Z5819 u109 109),Z2255,Z2255⟩,⟨Z3257,Z6727,Z3257,Z3257⟩⟩,⟨⟨Z515,(R (R (R Z4789 u76 76) u90 90) u106 106),Z515,Z515⟩,⟨Z1633,(R Z5290 u109 109),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z6076,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3488,Z6881,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4916 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5482 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2713 u120 120),(R Z6298 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3722,(R Z7071 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4083 u106 106),Z7274,(R u1 Z43 1)⟩,⟨Z1121,(R (R Z5090 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u104 Z2058 104),(R Z5723 u107 107),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3030 57),Z6572,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4598 u107 107),Z7628,(R u71 Z331 71)⟩,⟨Z1447,(R (R Z5174 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u46 Z2300 46),Z5864,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3323,(R Z6754 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z559,(R Z4831 u76 76),Z559,Z559⟩,⟨(R u65 Z1689 65),(R Z5372 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6128,Z2607,Z2607⟩,⟨Z3548,(R Z6902 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z783,(R Z4956 u106 106),Z783,Z783⟩,⟨Z1848,Z5520,Z1848,Z1848⟩,⟨(R u85 Z2764 85),(R Z6348 u80 80),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3784,Z7126,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4170 u20 20) u84 84),Z7392,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5113 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2099 57),(R (R Z5764 u106 106) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3105,Z6630,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),(R Z4734 u76 76),(R Z7737 u28 28),(R u1 Z389 1)⟩,⟨(R Z1547 u90 90),(R Z5207 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2402,Z5986,Z2402,Z2402⟩,⟨Z3375,(R Z6785 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4863 u76 76) u106 106),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1734,(R (R Z5396 u90 90) u109 109),Z1734,Z1734⟩,⟨Z2646,(R Z6176 u80 80),Z2646,Z2646⟩,⟨Z3596,(R Z6938 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z884,Z5010,Z884,Z884⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨Z2836,Z6398,Z2836,Z2836⟩,⟨Z3832,Z7155,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4278 u90 90) u107 107),(R Z7465 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5132 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,(R (R Z5790 u107 107) u109 109),Z2207,Z2207⟩,⟨(R u126 Z3199 126),Z6672,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z446,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R Z7764 u28 28),Z446⟩,⟨Z1586,(R Z5260 u109 109),Z1586,Z1586⟩,⟨(R Z2452 u107 107),Z6024,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3424,(R Z6840 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4888 u76 76),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1765,(R Z5456 u109 109),Z1765,Z1765⟩,⟨Z2665,Z6232,Z2665,Z2665⟩,⟨Z3644,(R Z7038 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z943,Z5040,Z943,Z943⟩,⟨Z1924,Z5643,Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z6442,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨Z3881,(R Z7195 u80 80),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34569 ok34569)
