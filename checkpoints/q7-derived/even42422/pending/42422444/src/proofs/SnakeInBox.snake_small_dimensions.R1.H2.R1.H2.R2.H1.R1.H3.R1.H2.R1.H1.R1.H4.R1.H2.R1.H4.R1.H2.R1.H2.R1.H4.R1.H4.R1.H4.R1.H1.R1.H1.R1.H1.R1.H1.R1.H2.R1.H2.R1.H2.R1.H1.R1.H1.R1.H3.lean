import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035913683047514123) (lf 6272568601973985820684) (lf 155653)) (node (lf 8486322024707295297670) (lf 112158642372632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 112155823800372) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 119855223881812) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 1026922976333217803) (lf 7969885235038023893014) (lf 112711552835717)) (node (lf 135802102669479) (lf 8264961085922410414108) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 981884780365381686) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 16442900502) (lf 3252619) (lf 3252619))) (node (node (lf 100065692762246) (lf 136348770959444) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557171361) (lf 9150611967044938924060) (lf 106115557171361) (lf 106115557171361)) (node (lf 1008928926708908190) (lf 918844288031883336) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 1130517867088445482) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 123156845821976) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 11543429204) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 1035937872303800392) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473785) (lf 114359947362336) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 11543863380) (lf 7305793435686459179020) (lf 1204363)) (node (lf 130303739125925) (lf 1026940568519524376) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 119852807929908) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1026940568519524438) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 125357211287563) (lf 999900283486847014) (lf 1695883)) (node (lf 16644571321) (lf 981890282352754716) (lf 16644571321) (lf 16644571321)) (node (lf 66526426767385) (lf 1026920779055136822) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 16443277380) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 11543756852) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 1117004870659801164) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178833) (lf 12349177868) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454623) (lf 126450682724376) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769540) (lf 119858311020634) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 1035937873914544200) (lf 136904835915977) (lf 136904835915977)) (node (lf 9060401163) (lf 118758396592166) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 13221601413) (lf 12885327883) (lf 6125039689778361270292) (lf 13221601413)) (node (lf 16040583343) (lf 819749700650844188) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1117018059967332404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 1008926170412744794) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422740499) (lf 109960491614280) (lf 127556637884486) (lf 3422740499)) (node (lf 9224227823600260169882) (lf 918820091528314908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 7527172404258653405242) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 1130496974353940492) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 126450951569419) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 981886984891613242) (lf 55531042021381) (lf 55531042021381)) (node (lf 1035953273856082082) (lf 1008926176184107098) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 108861583835156) (lf 3342687) (lf 3342687))) (node (node (lf 3422904355) (lf 981886979388424216) (lf 3422904355) (lf 3422904355)) (node (lf 981897982156300426) (lf 105565330522164) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307430383788) (lf 8265123241897275113548) (lf 130307430383788) (lf 130307430383788)) (node (lf 109960223064088) (lf 15973417070) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 614411) (lf 105565330522119) (lf 1044953870738587668) (lf 614411)) (node (lf 1387137825643986964) (lf 900805692213329948) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1116998272918945846) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 1035951068054077536) (lf 2007229) (lf 2007229))) (node (node (lf 46732801187861) (lf 5772050439) (lf 8191327250706466537534) (lf 46732801187861)) (node (lf 106115691405471) (lf 981870486714236956) (lf 106115691405471) (lf 106115691405471)) (node (lf 630813) (lf 1008908577555513402) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 1130494776270176282) (lf 3375413) (lf 3375413))) (node (node (lf 720662262378037388) (lf 85767544340504) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026932878649892996) (lf 109962706190408) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 918844280918343752) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539307) (lf 111060741341206) (lf 3539307) (lf 3539307))) (node (node (lf 125905692565637) (lf 12885934104) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 12885590068) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1035940072937799756) (lf 974947) (lf 974947)) (node (lf 85765396856843) (lf 15570878534) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 548883) (lf 85771236130844) (lf 6125012663782550487052) (lf 548883)) (node (lf 1342104577679573002) (lf 125351037141016) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 7449862223) (lf 1026932871938015284) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1117015860944044116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 109964048785480) (lf 8781623039076013375510) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 7379535384781250838556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1116992771199762486) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 16442982432) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 123154362794070) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445602264933595545760) (lf 1116978477548781596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510338129) (lf 1026930679088971848) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 1130525565012131902) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 136350985551896) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061188665412) (lf 126455380754516) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 127008828350631) (lf 8412697192288196706376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 91270471270436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 125355869110283) (lf 8781623033578455236620) (lf 1597587)) (node (lf 130303739076749) (lf 1026943867054456856) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 7114244148) (lf 6510223433) (lf 6510223433)) (node (lf 16577781943) (lf 1035951066443415638) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 136352327852152) (lf 8781587019075087368230) (lf 1433759)) (node (lf 1414164371814629418) (lf 105563586117660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644833497) (lf 100064014712886) (lf 16644833497) (lf 16644833497)) (node (lf 3195157) (lf 16443326538) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 1035951068658057312) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 100067101540406) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 123158187999316) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473749) (lf 114358605185036) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454609) (lf 837769590141796376) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044953874766045382) (lf 123156845903968) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129425608) (lf 981896874993287244) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 11542921227) (lf 107763548586026) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 882795696851353733) (lf 9060384820) (lf 7305649324896429572116) (lf 882795696851353733)) (node (lf 3959857203) (lf 918828892453175324) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8456585268) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 9150612001129799385178) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 112155823800331) (lf 999913478834339920) (lf 12013707411)) (node (lf 12953559213) (lf 8486421093999130017820) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 8265042167208377647162) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244321) (lf 1103486372243030036) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 136348502524010) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 109964049088584) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603336999258325028) (lf 1117012567241195610) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 122055723565076) (lf 3391845) (lf 3391845))) (node (node (lf 15235063971) (lf 1116994970222805016) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 981884780365135924) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 9150566957436944203852) (lf 7449960527) (lf 7449960527)) (node (lf 5637341195) (lf 122058542137406) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 1663115) (lf 900819990092513334) (lf 1044926383081701398) (lf 1663115)) (node (lf 34638307581975) (lf 981870486713958428) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 900819986804178998) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640414) (lf 9150621013826612281444) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10000416900) (lf 123154362794068) (lf 8781623065464292442182) (lf 10000416900)) (node (lf 105015911309471) (lf 85770363387932) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 102263037788218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 1130534358689366042) (lf 3506485) (lf 3506485))) (node (node (lf 846764701413179532) (lf 1035913683047514136) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630687899719) (lf 1026930677746794568) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 918844283602698312) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441009) (lf 15570485270) (lf 3441009) (lf 3441009))) (node (node (lf 125355399856260) (lf 1008916274136809496) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 126456722931764) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 119852807929940) (lf 679987) (lf 679987)) (node (lf 837755301926486044) (lf 15570911306) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 100067101294603) (lf 7305676342096147333132) (lf 1138821)) (node (lf 102815948431523) (lf 8456405016) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 5772050484) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 1117018059967332436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1216014782356865030) (lf 12886007892) (lf 8781623041275036631066) (lf 1216014782356865030)) (node (lf 9076653869361651826838) (lf 8043618171436002656284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 100062672371766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 16443031590) (lf 3178765) (lf 3178765))) (node (node (lf 1261056275853262868) (lf 126450683002891) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1597507) (lf 109962706092084) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 109964048711752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 134705745428568) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 12885327896) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 119858310889558) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394310) (lf 8412724213885960978504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408255) (lf 114360215797796) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 136350985674872) (lf 6124994653782087483412) (lf 1409392645)) (node (lf 1062952877763674252) (lf 1117018059967332376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085573321) (lf 1026940568519524404) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 125351439925334) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 918844280247222279) (lf 891817192172601406) (lf 10805715085)) (node (lf 105015911276715) (lf 900805693018800156) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 105565599203386) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 16443441240) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 1117015861950873696) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 1026920782142144566) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 136352327729236) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 84672327663636) (lf 3408215) (lf 3408215))) (node (node (lf 1008911880453079184) (lf 100061195714584) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979607107) (lf 1117018063457157220) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 112157300260940) (lf 58830516477995) (lf 58830516477995)) (node (lf 102258473893895) (lf 12752191550) (lf 102258473893895) (lf 102258473893895)))) (node (node (node (lf 581639) (lf 123154362794036) (lf 882806691967041556) (lf 581639)) (node (lf 12550856883) (lf 1026915283510263836) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8412553067204515938358) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1117012562409242714) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 1071975470918910040) (lf 14161207443)) (node (lf 69823216705591) (lf 85767679016988) (lf 69823216705591) (lf 69823216705591)) (node (lf 745557) (lf 900822188511789114) (lf 745557) (lf 745557)) (node (lf 3309863) (lf 1130488178931875862) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 136347898544139) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342661) (lf 119859653738586) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474425509) (lf 1117018064799334500) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359079) (lf 87970996813846) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 12885590040) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 105565598990388) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 1008918473831350348) (lf 69826438324303) (lf 69826438324303)) (node (lf 123154362794008) (lf 114362363281476) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1207006482449645572) (lf 100064618528822) (lf 936849887629803542) (lf 1207006482449645572)) (node (lf 11437512780695877238806) (lf 85769020932124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 9150485880549023481910) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 1117018060370149476) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238650343447) (lf 126450682986503) (lf 8781623070961850581072) (lf 30238650343447)) (node (lf 864796144299262110) (lf 9150566931048665137180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364418639) (lf 8412697184591615311930) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 1130517866685792292) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 11543150616) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 109962706534472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 1026930672914825288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 108861986488346) (lf 3391859) (lf 3391859))) (node (node (lf 6912663591) (lf 1117002666804314136) (lf 6912663591) (lf 6912663591)) (node (lf 1062963875027697804) (lf 109956800512052) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 7114244180) (lf 2007251) (lf 2007251)) (node (lf 918820090991050763) (lf 130855843250256) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1138823) (lf 112161729863756) (lf 882806691430170636) (lf 1138823)) (node (lf 837765199746654346) (lf 126450683002904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 126450682986548) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 126452293746772) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 119859653066759) (lf 7305658340891777351716) (lf 1433745)) (node (lf 136352328261814) (lf 900825489059938332) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 981884782781349942) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 2007224) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 8456421387) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 119858310889524) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 1008918479602712652) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244363) (lf 84671790792716) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164884652056) (lf 5771788312) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 119311039013061) (lf 11543593046) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 9150611991234194735176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539327) (lf 12349390886) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 102263641554996) (lf 8191029990041315360788) (lf 4630683653)) (node (lf 12819226795) (lf 126452293746712) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 123152416636980) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456473) (lf 1117019159478976598) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1204243) (lf 109956800512011) (lf 972885284000301124) (lf 1204243)) (node (lf 9224227824150620029098) (lf 8486403079600620503068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 1035933479894564922) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 2007272) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539944263818) (lf 1117018060974129252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 900822191598796858) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 126456722931798) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 93468420816916) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 900822184887795736) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 126455380951142) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 1008918473160179788) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 12885098503) (lf 13960151120) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 1138699) (lf 136348502523956) (lf 1071957876316946452) (lf 1138699)) (node (lf 12550824083) (lf 94568470003740) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 981890284097585206) (lf 5973385237) (lf 5973385237)) (node (lf 2056381) (lf 1026943867457142880) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 112157300195339) (lf 1044942878440718398) (lf 1220629)) (node (lf 1432213954964668446) (lf 1035913683047972892) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 794701) (lf 918836585679126586) (lf 794701) (lf 794701)) (node (lf 3195179) (lf 138001058545686) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 837755296490422296) (lf 88521223348365) (lf 88521223348365)) (node (lf 918844288368394372) (lf 12886311018) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 126456723128422) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359083) (lf 12349259798) (lf 3359083) (lf 3359083))) (node (node (lf 6778298403) (lf 125357211287576) (lf 6778298403) (lf 6778298403)) (node (lf 114912724082885) (lf 102261695397940) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 9150611993433217990732) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060728856) (lf 111063962566726) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 112710479126669) (lf 918836583665713163) (lf 7305766419586253045782) (lf 112710479126669)) (node (lf 105015777091751) (lf 7527091322972686172188) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8265060179407863906358) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 16442818572) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 7114227723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691421857) (lf 1008892085552283676) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 9150593969139103825978) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 1130517866820010022) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 112161729380376) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 1026932876770050124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643239) (lf 109959619182664) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375481) (lf 91270202834976) (lf 3375481) (lf 3375481))) (node (node (lf 819750800901554310) (lf 981896874993221656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 1026930672914726964) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1026940568519524436) (lf 2023635) (lf 2023635)) (node (lf 85770967367708) (lf 15571075166) (lf 85770967367708) (lf 85770967367708)))))) (node (node (node (node (node (lf 286725) (lf 85771235967004) (lf 7305586270103599759372) (lf 286725)) (node (lf 319525) (lf 5772050456) (lf 319525) (lf 319525)) (node (lf 7449731147) (lf 112155958018100) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1026943867054456916) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 102261695397899) (lf 8781541974282720559126) (lf 112711552966797)) (node (lf 135802102669463) (lf 8412535038512355262492) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1008906378532257846) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 16845553686) (lf 3285391) (lf 3285391))) (node (node (lf 100066162565254) (lf 9060728916) (lf 100066162565254) (lf 100066162565254)) (node (lf 141300197695649) (lf 1026906485403975708) (lf 141300197695649) (lf 141300197695649)) (node (lf 123160269275294) (lf 109964048367688) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 1130525563669954602) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 125355869110296) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 119858310889556) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288167) (lf 109958277021768) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506553) (lf 118757993938976) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 11543830614) (lf 7969885229540465754124) (lf 1335435)) (node (lf 103915460059277) (lf 119853881704472) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465225) (lf 123151745466420) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 1035947767908483158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 126456723202150) (lf 127555698212902) (lf 1302663)) (node (lf 1531963) (lf 1008911880117026844) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 9150620988537844842550) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 16845930564) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 119855223881739) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 105565331488822) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 112163071967308) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211601) (lf 107761535320076) (lf 3211601) (lf 3211601))) (node (node (lf 106113677893777) (lf 7113965592) (lf 106113677893777) (lf 106113677893777)) (node (lf 972891882211819716) (lf 1117012565899018330) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835899593) (lf 1117002666804592712) (lf 136904835899593) (lf 136904835899593)) (node (lf 85770966892568) (lf 122056931524646) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 11074183301) (lf 109955995041799) (lf 8781370836397368541204) (lf 11074183301)) (node (lf 1071961176664260774) (lf 837764099160358940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229187940496) (lf 126450951569460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956054201) (lf 9150593986731289870426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570224147) (lf 1008916276754251848) (lf 1071965575314260038) (lf 5570224147)) (node (lf 12953559227) (lf 8043699236229295472668) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 900822185693216826) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 1130514566540247052) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 1117019159478976523) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 1008908582655885370) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1026940574693621850) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 111060607123476) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 1026922976333217816) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 900819985864507444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 8412697194487219961932) (lf 1957999) (lf 1957999)) (node (lf 109955994812427) (lf 107764890763326) (lf 109955994812427) (lf 109955994812427)))) (node (node (node (lf 1155211) (lf 105565331185718) (lf 8781623037976501747732) (lf 1155211)) (node (lf 169328347742228) (lf 918820090991247388) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775720983) (lf 105565331111990) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 1117015860944126048) (lf 1941693) (lf 1941693))) (node (node (lf 83418980732527781374738436) (lf 9060401236) (lf 8191327254005001420868) (lf 83418980732527781374738436)) (node (lf 106115691372719) (lf 1026906483659030556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1026922976333430842) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1130496975293464602) (lf 3391797) (lf 3391797))) (node (node (lf 846764701413228692) (lf 85767678558232) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630279) (lf 109962706206792) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 8265060189303468556360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3285391) (lf 114359276273686) (lf 3285391) (lf 3285391))) (node (node (lf 94569074278532) (lf 918844280247222296) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886871693) (lf 12885606452) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 1117004865827848268) (lf 974899) (lf 974899)) (node (lf 85771235524636) (lf 130855172161606) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548899) (lf 11543150599) (lf 6272586616372495335436) (lf 548899)) (node (lf 1342130965958639626) (lf 126450682986520) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027448523) (lf 112157300195380) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 123153758814292) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980976582794) (lf 109964048818248) (lf 1044957169407737878) (lf 7527046286980976582794)) (node (lf 9076653869361651925158) (lf 7527109337371195686940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 100064014532662) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 16845635616) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233367) (lf 123151745466379) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620231151776) (lf 100067101294644) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 53332690018385) (lf 1035937878343729224) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 1130534361642156102) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 11543756824) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061658452038) (lf 11543593044) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 135805726941351) (lf 981894677043822664) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 12349374500) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 126455381024870) (lf 8781650055176219508748) (lf 1597603)) (node (lf 846771849111306380) (lf 1035951066443415576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 136347495612468) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136356019617974) (lf 1117015860944044118) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695903) (lf 136352327729163) (lf 1044953871946547238) (lf 1695903)) (node (lf 1414164371814629402) (lf 1116998271174115356) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644776136) (lf 1116992771602710582) (lf 16644776136) (lf 16644776136)) (node (lf 3227925) (lf 16845979722) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 1035951066443415563) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 100067101556790) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214162190496) (lf 125357211287636) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3490133) (lf 118756651761676) (lf 3490133) (lf 3490133))) (node (node (lf 864779649745649808) (lf 105565330522136) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044953874766045380) (lf 1117015864433901664) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136355080093896) (lf 1008918473160163404) (lf 136355080093896) (lf 136355080093896)) (node (lf 9060122648) (lf 108863060230186) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1105927) (lf 5637570571) (lf 7969732111551181389844) (lf 1105927)) (node (lf 3557187619) (lf 94568469659676) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 136347898544180) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812229816) (lf 1026940570264436826) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 112159246434380) (lf 1071971072872398928) (lf 14161191059)) (node (lf 12953559197) (lf 918820093004709916) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967331803290) (lf 8412616119798322495546) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277089) (lf 1103496267847827476) (lf 3277089) (lf 3277089))) (node (node (lf 2214830101) (lf 136347495776267) (lf 2214830101) (lf 2214830101)) (node (lf 125907571876035) (lf 112163072344140) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 119859653361754) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 15570468884) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 102263037575192) (lf 11476983971) (lf 11476983971)) (node (lf 5436448843) (lf 1026920777309929524) (lf 5436448843) (lf 5436448843)) (node (lf 8523735143) (lf 981896877409255500) (lf 8523735143) (lf 8523735143)) (node (lf 9328820248) (lf 15570812990) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 1155085) (lf 900819985864507403) (lf 855785094336987158) (lf 1155085)) (node (lf 65424633159703) (lf 1008892084880834588) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 8043681236124437119030) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 1035953267077333092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85771907383428) (lf 125351037140999) (lf 1044957172628963398) (lf 85771907383428)) (node (lf 7084410014100092207262) (lf 8265123215508996046876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451415) (lf 981886979388653626) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 1130496975696117792) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 85769020735512) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 1035937877001551944) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 109956934828104) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 87971265249306) (lf 3457393) (lf 3457393))) (node (node (lf 125355869642884) (lf 1026930672914726936) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 12885770292) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 123151745466452) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 105563585478667) (lf 118761215164496) (lf 105563585478667) (lf 105563585478667))))) (node (node (node (node (lf 1204357) (lf 102266125213754) (lf 7453250294686092181516) (lf 1204357)) (node (lf 102816082649251) (lf 119852807929880) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 119852807913524) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 125352782102612) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 12885590027) (lf 882806692772347936) (lf 1187979)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 1116992771199778870) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 16845684774) (lf 3195149) (lf 3195149))) (node (node (lf 1261056276323049492) (lf 7114244107) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4765294659) (lf 112161729380404) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490649) (lf 112163071623244) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457353) (lf 1130534363252768862) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 109955995041816) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147973) (lf 123156845822038) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 1008916274808094792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 118758262374436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 136350985551883) (lf 6272568606372032331796) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 125352782102552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 119853881704500) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161176) (lf 1117018059967332438) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 918844280247222283) (lf 972881985465417790) (lf 14026940557)) (node (lf 105015911276699) (lf 900805693153017884) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087627) (lf 105565599219770) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 16846094424) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 123154363039840) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 100067101720630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 12885934164) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 87970862596116) (lf 3424599) (lf 3424599))) (node (node (lf 1008911880453062800) (lf 100061329932312) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 125355869323364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 1117004865827668044) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 102263641554968) (lf 13154844740) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 1237127) (lf 126452897726516) (lf 891813891221798932) (lf 1237127)) (node (lf 12282388643) (lf 1035922482765021212) (lf 12282388643) (lf 12282388643)) (node (lf 119860928987282) (lf 900825490804768822) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056379) (lf 119855224012890) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 1026932871938015239) (lf 127558248497246) (lf 12013756563)) (node (lf 69823216705567) (lf 981870486714220572) (lf 69823216705567) (lf 69823216705567)) (node (lf 745549) (lf 918836584202731578) (lf 745549) (lf 745549)) (node (lf 3326247) (lf 1130491477466808342) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638235) (lf 94568469200920) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571875973) (lf 123158188621920) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 125357211500644) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408231) (lf 90170020102166) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 12885606424) (lf 15235113123) (lf 15235113123)) (node (lf 5436448837) (lf 900822184887795764) (lf 5436448837) (lf 5436448837)) (node (lf 16040902862) (lf 9150593979034708475980) (lf 16040902862) (lf 16040902862)) (node (lf 125353386082328) (lf 118760409858116) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1207006483456303114) (lf 1008906381149601846) (lf 972878684648833046) (lf 1207006483456303114)) (node (lf 105015777091763) (lf 1116978477548339228) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 900819989488533558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018049) (lf 1117019159479009382) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830836387863) (lf 126452897726548) (lf 8781650092559614853200) (lf 47830836387863)) (node (lf 864796144030826654) (lf 981870489130188828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418591) (lf 981886980462428218) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359035) (lf 1130534359360454692) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 102266124582936) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 112161729445964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 1035937872303784008) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424627) (lf 118757591285786) (lf 3424627) (lf 3424627))) (node (node (lf 10847144912192639614982) (lf 109959619084312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 109956934729780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 136347495612500) (lf 2007219) (lf 2007219)) (node (lf 85770967351324) (lf 122060286967896) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1204359) (lf 112161729380363) (lf 972878683977744396) (lf 1204359)) (node (lf 837764100167843978) (lf 7114244120) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 7114227764) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 136347495776340) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 123158188318816) (lf 7969741127546529169444) (lf 1695889)) (node (lf 136352328261814) (lf 918839887569453084) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 8412724203990356328502) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 2056376) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 123156845822004) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441489) (lf 1026932878112227404) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260747) (lf 87970325725196) (lf 3260747) (lf 3260747))) (node (node (lf 1297089471455674392) (lf 119852807651352) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 128107132035269) (lf 11543756886) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870067985174806694) (lf 1026930674659786824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9059893259) (lf 107763280150566) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 4630814725) (lf 102263909990452) (lf 1044917586854330388) (lf 4630814725)) (node (lf 16040452267) (lf 136347495776280) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 1117015860944044084) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 126452293746774) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 109956934729735) (lf 1071964475802632260) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 900805694495195164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 105565599383610) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 2056424) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 1117018059967332363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 918836590108311610) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 12885770326) (lf 15369789603) (lf 15369789603)) (node (lf 3244383) (lf 12349243412) (lf 3244383) (lf 3244383))) (node (node (lf 2886000675) (lf 918836583665713176) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 136350985551978) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676941) (lf 1035940071327055948) (lf 15906676941) (lf 15906676941)) (node (lf 12886007832) (lf 14497022040) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 106507) (lf 136347495333899) (lf 8191246162823429537812) (lf 106507)) (node (lf 837769598262853778) (lf 819740897712701468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 1026926280371372086) (lf 5704818709) (lf 5704818709)) (node (lf 2105581) (lf 9150612004428334268512) (lf 2105581) (lf 2105581))) (node (node (lf 29139004497941) (lf 1117004865827602443) (lf 7969885257028256448574) (lf 29139004497941)) (node (lf 11732696719070832541726) (lf 85769021194268) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 794653) (lf 918836587021303866) (lf 794653) (lf 794653)) (node (lf 3244331) (lf 1130514567211335702) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 105563585478680) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412634141899923931268) (lf 136352328155256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 136352327729258) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391851) (lf 104463671476246) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275619) (lf 126456722931736) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323595) (lf 102263037575220) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 1026932873683042380) (lf 131407076245678) (lf 131407076245678)) (node (lf 94568470077468) (lf 114362497499206) (lf 94568470077468) (lf 94568470077468)))) (node (node (node (lf 112711552868493) (lf 102263641767994) (lf 7969849206241004863510) (lf 112711552868493)) (node (lf 105015777091735) (lf 819740899725983772) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 918834386655871030) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 16845471756) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 9329000532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 9150593952646429409308) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 9150611983537613340730) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 1130534359494672422) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 11543412760) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 112161729626188) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726957799) (lf 981894675970048072) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408249) (lf 12349341728) (lf 3408249) (lf 3408249))) (node (node (lf 1035923583015338118) (lf 1008918473160097816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 109958276907060) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1035947767908483156) (lf 2023603) (lf 2023603)) (node (lf 85771235803164) (lf 15973810286) (lf 85771235803164) (lf 85771235803164)))))) (node (node (node (node (node (lf 548871) (lf 1116978477548142603) (lf 8781325796003048243212) (lf 548871)) (node (lf 19864535076) (lf 119852807913496) (lf 19864535076) (lf 19864535076)) (node (lf 6375989319) (lf 981896874993221684) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1035951066443415636) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 1116994970222805003) (lf 1044949472826228758) (lf 6346382602072256233604)) (node (lf 105015642841255) (lf 819740902544556060) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1026920777310175286) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 16442933274) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 8456405003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194305118368) (lf 9150620974244193681436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177917086) (lf 109964048384072) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227973) (lf 138004682702958) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 126455380754456) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 123156845822036) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 1117002666804428872) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539321) (lf 122056528871456) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597579) (lf 119858310889483) (lf 8191246158425383026700) (lf 1597579)) (node (lf 130303739125901) (lf 1117012562409111576) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 125351037157428) (lf 5436448841) (lf 5436448841)) (node (lf 16712130791) (lf 119855223881814) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 126456722931723) (lf 1071957877524906022) (lf 1433735)) (node (lf 34638576115755) (lf 1026926278626541596) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007624) (lf 1035927978309894198) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 16443293766) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 1026943869403299936) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 900819992575541302) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 12885606484) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342673) (lf 108861046964236) (lf 3342673) (lf 3342673))) (node (node (lf 123705863938193) (lf 136347495333912) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249747652) (lf 119858311184474) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093924) (lf 109959619362888) (lf 136355080093924) (lf 136355080093924)) (node (lf 85771235328024) (lf 15570616358) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221666949) (lf 109960223064116) (lf 6125057704176870785044) (lf 13221666949)) (node (lf 1466419) (lf 105564660269084) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1117019159478976564) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 1008926171754922074) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 1026930672914726923) (lf 1071967774337515594) (lf 10134659219)) (node (lf 12685107373) (lf 8265060165114212745244) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 900822185827434554) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 1130494775867523092) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 102266124976186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 1035947773948379226) (lf 195719848542276) (lf 195719848542276)) (node (lf 3514795) (lf 114359142055956) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1035930175722176536) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 100061195714612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 8486484170782192386124) (lf 7449960551) (lf 7449960551)) (node (lf 112159246352408) (lf 108864402407486) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1269899) (lf 105565330522123) (lf 1071984264596013076) (lf 1269899)) (node (lf 1499191) (lf 85767544537116) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7527172402059630149686) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058959936815292) (lf 1117015861346893920) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85771907383428) (lf 5772050443) (lf 1044957172494745668) (lf 85771907383428)) (node (lf 106115691372703) (lf 1035913683047989276) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 102261695610938) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 1130512368456482842) (lf 3424565) (lf 3424565))) (node (node (lf 846764701413228684) (lf 981870486713761816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56629748359235) (lf 981894681473007688) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041038983332) (lf 918844282260521032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375473) (lf 118757322850326) (lf 3375473) (lf 3375473))) (node (node (lf 125355869642914) (lf 109956800512024) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323589) (lf 119859653066804) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 112158642618444) (lf 811091) (lf 811091)) (node (lf 819740903148535836) (lf 114362765934666) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830580) (lf 8191102043237306908684) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 7114227736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448519) (lf 1117004865827602484) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 1035953265466703956) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 112163071557643) (lf 1071984264730230806) (lf 7527046286980775231620)) (node (lf 9076653869361651925142) (lf 837755298235498524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 1026920777310191670) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 16443015204) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 125353386082390) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620231119008) (lf 102266124582964) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332689952801) (lf 109964048547912) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 1130525565817438282) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 100059182432280) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061658452036) (lf 136350985551956) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 131407143297191) (lf 9150566955237920948296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 107763145932836) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 126455380754443) (lf 5682272796012252938260) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 1117015860944044056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858317001) (lf 8456421428) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 123153758814294) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 12886007934) (lf 1044957170481479718) (lf 1695919)) (node (lf 1414162721943142426) (lf 105563586281500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 900825491073204282) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 16443375696) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 123154362876000) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 981884785868357686) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 126456722931796) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 15570403340) (lf 3539285) (lf 3539285))) (node (node (lf 1008894837821505680) (lf 900819985864507416) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 123156846067808) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 1026932871938080844) (lf 136355080077512) (lf 136355080077512)) (node (lf 9328558104) (lf 111062083518506) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 188423) (lf 9328820276) (lf 1044925283435839508) (lf 188423)) (node (lf 3557187603) (lf 981879287236476956) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 7379535399074901999670) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 9150621008329054142554) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403111059) (lf 112155958018059) (lf 999917876880851032) (lf 10403111059)) (node (lf 12684992669) (lf 9150503880653881835548) (lf 12684992669) (lf 12684992669)) (node (lf 1126020317460381850) (lf 900822187169611834) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 1103503964429336596) (lf 3211559) (lf 3211559))) (node (node (lf 1946329101) (lf 8456585227) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311491) (lf 12886310996) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848296484) (lf 1035953271506518116) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457381) (lf 130851816718356) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 109964048269336) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 100062672109620) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 8412724216084984234060) (lf 8523735119) (lf 8523735119)) (node (lf 9060401176) (lf 108864805060676) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1206980094170578948) (lf 100064618512438) (lf 882806692101259286) (lf 1206980094170578948)) (node (lf 11437512784544503578662) (lf 1026906483658752028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 8412616117599299239990) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 1117018059967381604) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10470203524) (lf 125353386082388) (lf 1071984267951456326) (lf 10470203524)) (node (lf 864796144299327662) (lf 8412697168098940895260) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 1035930175722405946) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 1130507970812559392) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 1116978477548142616) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 109962706370632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 981894675970031688) (lf 65427854647335) (lf 65427854647335)) (node (lf 3482023) (lf 93468823470106) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1035937872303685656) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 12885934132) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023669) (lf 125351037157460) (lf 2023669) (lf 2023669)) (node (lf 900805692213133319) (lf 122059750096976) (lf 900805692213133319) (lf 900805692213133319))))) (node (node (node (node (lf 1335429) (lf 102266124582923) (lf 7674611223571009454092) (lf 1335429)) (node (lf 6862972516324592599178) (lf 123151745466392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 123151745450036) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 126450951569492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 12886007894) (lf 127555698163744) (lf 1187975)) (node (lf 136902151184567) (lf 8412553052910864777244) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 100064014549046) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 16443064362) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 136348502523990) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 11543412788) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 112163071639628) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490121) (lf 81373255860236) (lf 3490121) (lf 3490121))) (node (node (lf 1318945) (lf 112155286732824) (lf 1318945) (lf 1318945)) (node (lf 119311039013063) (lf 125355869110358) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 9150593976835685220424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473791) (lf 15570599972) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 11543863422) (lf 828744804740546580) (lf 4630618117)) (node (lf 1062952877763625100) (lf 126450951569432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 119855223881780) (lf 114912724066449) (lf 114912724066449)) (node (lf 25233924184) (lf 125352782102614) (lf 25233924184) (lf 25233924184))) (node (node (lf 14027071633) (lf 109956800512007) (lf 999903583229689918) (lf 14027071633)) (node (lf 105015911211163) (lf 8043681221830785957916) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 981890284366020666) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 16443490398) (lf 3326231) (lf 3326231))) (node (node (lf 6862900449933387776138) (lf 123153758814219) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 100067101884470) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 119859653066838) (lf 7181459491) (lf 7181459491)) (node (lf 3473751) (lf 90169885884436) (lf 3473751) (lf 3473751))) (node (node (lf 1335331) (lf 1026920777309929496) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 126455380787302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 112158642438220) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 102258473893899) (lf 13289062470) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1368199) (lf 9060565044) (lf 972878684514615316) (lf 1368199)) (node (lf 12282388627) (lf 94568469839900) (lf 12282388627) (lf 12282388627)) (node (lf 5704933445) (lf 105565330767926) (lf 5704933445) (lf 5704933445)) (node (lf 2105595) (lf 1117012562812010586) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 1026932871938015243) (lf 1071978769453793374) (lf 14161240211)) (node (lf 69823216672799) (lf 1008892084881096732) (lf 69823216672799) (lf 69823216672799)) (node (lf 745501) (lf 8265060181606887161914) (lf 745501) (lf 745501)) (node (lf 3408169) (lf 1130494776001740822) (lf 3408169) (lf 3408169))) (node (node (lf 86322065875085) (lf 85765396856856) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 125357211877476) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132933) (lf 126456722964582) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424615) (lf 91269531746326) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 119859653066776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 102260219002932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 1008918475173527628) (lf 16040902830) (lf 16040902830)) (node (lf 126452897726488) (lf 15570862148) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 86321394720901) (lf 1035927978913873974) (lf 999900282413105174) (lf 86321394720901)) (node (lf 101717107957927) (lf 85770363109404) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 918834385179476022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 1117019159881777254) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447000599) (lf 126450682986507) (lf 1071984269159415896) (lf 47832447000599)) (node (lf 860289795624386718) (lf 8412724189696705167388) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 981886981804605498) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 1130507971215212582) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 12886310936) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 112161729462348) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13208400242012120989734) (lf 109958277005384) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539315) (lf 15570518042) (lf 3539315) (lf 3539315))) (node (node (lf 127005875298467) (lf 112155823800344) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 981894675969933364) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 8456421460) (lf 2056439) (lf 2056439)) (node (lf 85767544340491) (lf 15571026008) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1335431) (lf 11543412743) (lf 1071957875780075532) (lf 1335431)) (node (lf 837765199679471754) (lf 136347495612440) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 136347495596084) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 8456585300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 125357211287559) (lf 1044942876695887908) (lf 1302667)) (node (lf 16644513974) (lf 105563585937436) (lf 16644513974) (lf 16644513974)) (node (lf 53332287234073) (lf 9150593966940080570422) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 16443228222) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1035947767908483083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 11543593012) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 1035940077366984780) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293515) (lf 90169349013516) (lf 3293515) (lf 3293515))) (node (node (lf 106113677910173) (lf 123151745187864) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107668906181) (lf 1008926174841929818) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835916005) (lf 1035937872572366920) (lf 136904835916005) (lf 136904835916005)) (node (lf 11543830539) (lf 108862791794726) (lf 11543830539) (lf 11543830539)))) (node (node (node (lf 10000375941) (lf 12885327879) (lf 8781343814799604269076) (lf 10000375941)) (node (lf 12819226791) (lf 8456585240) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 123153758814260) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775325369) (lf 8456585302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 109960223178824) (lf 972886383511928902) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 9150485866255372320796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287405265141786) (lf 1116998273187381306) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 16443621486) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 125353386295396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 102266124795962) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 136352327729238) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 104463537258516) (lf 3277151) (lf 3277151))) (node (node (lf 3422871587) (lf 102260219002904) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 11543756906) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 112157300277324) (lf 15906676909) (lf 15906676909)) (node (lf 12885098507) (lf 14899675230) (lf 12885098507) (lf 12885098507)))) (node (node (node (lf 221195) (lf 9060728884) (lf 1044949472692011028) (lf 221195)) (node (lf 169328347856932) (lf 837755296490618908) (lf 169328347856932) (lf 169328347856932)) (node (lf 12544182333624451366932) (lf 1035933479626129462) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105533) (lf 1026943868799320160) (lf 2105533) (lf 2105533))) (node (node (lf 46731190542357) (lf 112158642372615) (lf 8191246185913173721150) (lf 46731190542357)) (node (lf 106115691405495) (lf 1116978477548601372) (lf 106115691405495) (lf 106115691405495)) (node (lf 696397) (lf 102260353433658) (lf 696397) (lf 696397)) (node (lf 3260715) (lf 1130525562327777302) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 900805692213133336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026930679425286276) (lf 12886311038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 136352327778424) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3441003) (lf 107762206408726) (lf 3441003) (lf 3441003))) (node (node (lf 6778429477) (lf 12885770264) (lf 6778429477) (lf 6778429477)) (node (lf 114912724082829) (lf 109964048269364) (lf 114912724082829) (lf 114912724082829)) (node (lf 909393) (lf 1035940071595622476) (lf 909393) (lf 909393)) (node (lf 94568469200907) (lf 118760544075846) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 95118293049477) (lf 102260219002891) (lf 8191210135125922136086) (lf 95118293049477)) (node (lf 135802505339063) (lf 819740899860201500) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 918834387998048310) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 16442884116) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 136348502523988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197744825) (lf 1008892086894460956) (lf 141300197744825) (lf 141300197744825)) (node (lf 123160269373646) (lf 1035930175990972474) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309887) (lf 1130512369530224682) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 11543429144) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1117004869317623884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 1008916274136924232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424633) (lf 107762877497376) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981061849222) (lf 1026932871938015256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 1117002666804314164) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 119853881704532) (lf 2056419) (lf 2056419)) (node (lf 981870490002604060) (lf 8781316788803793485836) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286739) (lf 85770362912779) (lf 6051225687487578062860) (lf 286739)) (node (lf 1400875) (lf 123151745450008) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1008918473160097844) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 123152416637012) (lf 1728691) (lf 1728691))) (node (node (lf 7526974222789667537028) (lf 102263037575179) (lf 8781587010278994346006) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 864793393505976348) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 100062672355382) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 16845586458) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 119855827861590) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231151800) (lf 1035913684658733084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 981894682815184968) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 1130517868430622782) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 11543592984) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852101) (lf 125355869110356) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 109959619199048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3187075) (lf 15570567200) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 125355869397092) (lf 8781541968785162420236) (lf 1335443)) (node (lf 103915460010125) (lf 119855223881752) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 126450683002932) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 1026943867054456918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 12885770251) (lf 1044943976341749798) (lf 1695879)) (node (lf 34638576050203) (lf 1035933477881298972) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 1116992771199942710) (lf 15034163400) (lf 15034163400)) (node (lf 3326223) (lf 16845946950) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 1026943869671735392) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 918834391085056054) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909216) (lf 119859653066836) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391829) (lf 111060070252556) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454621) (lf 8456142872) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044953874296258756) (lf 1026943871886327904) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 1117002667207360584) (lf 128108541542600) (lf 128108541542600)) (node (lf 11543830552) (lf 130853024677926) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 13221798021) (lf 112155286732811) (lf 7010501419716539875348) (lf 13221798021)) (node (lf 3691421747) (lf 900814493943660572) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 136347495776308) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 1026940568922259546) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 972891881070067792) (lf 10403094675)) (node (lf 12685107357) (lf 8412634117704157593628) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 8043681238323460374586) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211553) (lf 134702523645972) (lf 3211553) (lf 3211553))) (node (node (lf 1946378261) (lf 126452293746699) (lf 1946378261) (lf 1946378261)) (node (lf 97926681115943859833552900) (lf 1116994973712973882) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 195719848542244) (lf 119859653197914) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375461) (lf 118757188632596) (lf 3375461) (lf 3375461))) (node (node (lf 12013838499) (lf 102261695397912) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 100061329932340) (lf 1679437) (lf 1679437)) (node (lf 8523735147) (lf 981896876067078220) (lf 8523735147) (lf 8523735147)) (node (lf 9060384792) (lf 118760007204926) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 1400971) (lf 900819985864507399) (lf 6125057705276382412822) (lf 1400971)) (node (lf 30239992635415) (lf 85767678754844) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 900819986669961270) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 1035953265735155812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10470203538) (lf 9328836692) (lf 1071984267817238596) (lf 10470203538)) (node (lf 105015911309487) (lf 85769021210652) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 1116994970223018042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 1130514567479771162) (lf 3473717) (lf 3473717))) (node (node (lf 846763051944411276) (lf 1026906483658555416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 1008916279237279816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 9150503904843137646664) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 122055857782806) (lf 3408241) (lf 3408241))) (node (node (lf 1026915284114751620) (lf 109956934729752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 125357211287604) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1117004866230616140) (lf 811059) (lf 811059)) (node (lf 819740903416971292) (lf 118760812511306) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1106053) (lf 11543150603) (lf 7231889365801174908940) (lf 1106053)) (node (lf 102816082665643) (lf 136347495596056) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 112158642372660) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 125351439925332) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 12885590023) (lf 972878684917268506) (lf 253963)) (node (lf 9076626847213796245654) (lf 837755298369716252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1035927976699150390) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 16845668388) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454868) (lf 126452897726550) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620096901280) (lf 12886310964) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 12986944728738332016672) (lf 1117002671636545608) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342663) (lf 1130534361910591562) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 102258474123288) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 11543756884) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 981894678385999944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 108862657576996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 11543592971) (lf 6051207677487115059220) (lf 1089541)) (node (lf 1062944631225090188) (lf 125351439925272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 1008926169741606964) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 1035953265466703958) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 12885934091) (lf 1071984265803972646) (lf 7600842271574581133446)) (node (lf 105016045559963) (lf 7527172387765978988572) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354476007624) (lf 918839889582719034) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211543) (lf 16846028880) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 123152416636939) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 1008906383632629814) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 12885770324) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 82473304375316) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079196) (lf 918834384642424856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979623499) (lf 125355869159524) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1035940071327039564) (lf 61030076604459) (lf 61030076604459)) (node (lf 100064618266648) (lf 118758665027626) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 319495) (lf 9060401204) (lf 7969741118750436147220) (lf 319495)) (node (lf 3959873587) (lf 1008900885000749084) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8043618185729653817398) (lf 14698569923) (lf 14698569923)) (node (lf 9445854496202495295672) (lf 1035947769519194202) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013723795) (lf 112159514869836) (lf 127557845844056) (lf 12013723795)) (node (lf 1564735) (lf 918820094346887196) (lf 1564735) (lf 1564735)) (node (lf 794715) (lf 9150485882748046737466) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 1103512760522489876) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 136348502573176) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 12886310998) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425541) (lf 125357211336804) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539301) (lf 84672461881366) (lf 3539301) (lf 3539301))) (node (node (lf 15235080355) (lf 112163071557656) (lf 15235080355) (lf 15235080355)) (node (lf 5167996997) (lf 100064014286900) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324327) (lf 8486511192379956658252) (lf 69826438324327) (lf 69826438324327)) (node (lf 119855827861528) (lf 111063828348996) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 9887797112474035109892) (lf 100064886947894) (lf 891813891356016662) (lf 9887797112474035109892)) (node (lf 11437512784544503578646) (lf 1035913683047710748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907479) (lf 900819988146356278) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884026638398) (lf 125352782151780) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237015) (lf 125351037141003) (lf 8781623067663315697738) (lf 1237015)) (node (lf 864796144299327646) (lf 981870487788011548) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451359) (lf 8265123232001670463546) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408183) (lf 1130525562998865952) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 85770362912792) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1117002670294368328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 1008916274136907848) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 12349292570) (lf 3359091) (lf 3359091))) (node (node (lf 6912532515) (lf 109958276907032) (lf 6912532515) (lf 6912532515)) (node (lf 936861435992506508) (lf 918844280247222324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 126450683002964) (lf 2007267) (lf 2007267)) (node (lf 900805696441352220) (lf 15570960464) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1597573) (lf 12886311051) (lf 8191120057635816423436) (lf 1597573)) (node (lf 783720904639398026) (lf 125351037157400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 125351037141044) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1117019159478976596) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 12885606411) (lf 7010510435711887654948) (lf 1302673)) (node (lf 12886417590) (lf 837755301054070812) (lf 12886417590) (lf 12886417590)) (node (lf 48933972287513) (lf 8412697182392592056374) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 16845717546) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 9060728918) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644342851) (lf 11543429172) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 981896881838440524) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 82472767504396) (lf 3195211) (lf 3195211))) (node (node (lf 1297054836638056472) (lf 5637570584) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 128107132035271) (lf 126455380754518) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1026930673317609544) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506559) (lf 130852890460196) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483200005) (lf 100064618266676) (lf 7969669061156398088212) (lf 2483200005)) (node (lf 11745452199) (lf 1117019159478976536) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1026943867054456884) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 126450951569494) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 114359947894924) (lf 109960223162440) (lf 1071961177267748926) (lf 114359947894924)) (node (lf 102816351084699) (lf 8412616103305648078876) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107521051) (lf 1026926280639807546) (lf 6107521051) (lf 6107521051)) (node (lf 3408153) (lf 16846143582) (lf 3408153) (lf 3408153))) (node (node (lf 8043492070650799079562) (lf 125351439925259) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 105565599924282) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 125357211287638) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 91269397528596) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 105565598990360) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 1117019162968784998) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 981896874993303628) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 102263909990424) (lf 13557497930) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1630343) (lf 9329000500) (lf 999900282278887444) (lf 1630343)) (node (lf 12550824099) (lf 1116987276057837596) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 105565330784310) (lf 5973385285) (lf 5973385285)) (node (lf 2056429) (lf 8486529217773582450784) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 130857454469230) (lf 7748434236364146507923)) (node (lf 1432179320012849182) (lf 1026906483659014172) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 794709) (lf 8412634134196832010298) (lf 794709) (lf 794709)) (node (lf 3457321) (lf 1130496975025029142) (lf 3457321) (lf 3457321))) (node (node (lf 103914386186381) (lf 819740897712504856) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878649893058) (lf 126456723505254) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307766132901) (lf 1117019164310962278) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457383) (lf 93468555034646) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 123158187999256) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 102260353220660) (lf 5167947789) (lf 5167947789)) (node (lf 16040706222) (lf 1026932872340865100) (lf 16040706222) (lf 16040706222)) (node (lf 136348502523928) (lf 130855037943876) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 95118293082253) (lf 1116992771199516683) (lf 1071957876451164182) (lf 95118293082253)) (node (lf 101717107957911) (lf 7379517370382741323804) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 8043699250522946633782) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303889002688) (lf 136347898544234) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84022336846697872777953286) (lf 7114227719) (lf 1071984269562069086) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 8486511165991677591580) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424395685918) (lf 8412724206189379584058) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 1130512369261789222) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 109962706092056) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1008918478260535372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 1117002666804412488) (lf 128108608643271) (lf 128108608643271)) (node (lf 3252619) (lf 90170691190816) (lf 3252619) (lf 3252619))) (node (node (lf 127005875364007) (lf 112155958018072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1008916274136809524) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1008926169741606996) (lf 2023651) (lf 2023651)) (node (lf 85771235786780) (lf 130856380121176) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1597575) (lf 11543412747) (lf 7305766414088694906892) (lf 1597575)) (node (lf 95119232770189) (lf 8456421400) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 8456405044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 136347898544212) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 125357211574372) (lf 972878685722574886) (lf 1433739)) (node (lf 136352328261814) (lf 105563585953820) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 1008906380545622070) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 16845881406) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 119853881704459) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644392003) (lf 136350985551924) (lf 6644392003) (lf 6644392003)) (node (lf 141302345441441) (lf 112163071803468) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342667) (lf 91268860657676) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954589) (lf 125351036878872) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668971721) (lf 1026940573351444570) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608659657) (lf 9150620998433449492552) (lf 128108608659657) (lf 128108608659657)) (node (lf 112159246352395) (lf 114360350015526) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 11074117765) (lf 12886007860) (lf 6051252713483388846100) (lf 11074117765)) (node (lf 16040452263) (lf 94568469397532) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 125351439925300) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185305) (lf 8412724223781565628506) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812127763) (lf 109956934729739) (lf 999907981276201030) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 900805695837372444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 105565599547450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 16846274670) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 125352782102539) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 102266124812346) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 12885934166) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 102260353220632) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 136350985601144) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 112158642454604) (lf 15906480301) (lf 15906480301)) (node (lf 109955994812423) (lf 1900728) (lf 109955994812423) (lf 109955994812423)))) (node (node (node (lf 352267) (lf 8456142859) (lf 8191327227616722354196) (lf 352267)) (node (lf 169328347856916) (lf 105563585675292) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106587159) (lf 105565330948150) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007277) (lf 9150621011627589025888) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 112158642372619) (lf 8781587032269226901566) (lf 46732801155093)) (node (lf 106115691405487) (lf 85770363371548) (lf 106115691405487) (lf 106115691405487)) (node (lf 696349) (lf 981886979388637242) (lf 696349) (lf 696349)) (node (lf 3309867) (lf 1130491477735243802) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 918820090991050776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 918844286689706056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 918844280784126024) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457387) (lf 108861718052886) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565667) (lf 136352327729176) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 112163071557684) (lf 130305886871749) (lf 130305886871749)) (node (lf 24696963152) (lf 9150621000632472748108) (lf 24696963152) (lf 24696963152)) (node (lf 85770967089180) (lf 122059079008326) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 112710479093893) (lf 102263910203450) (lf 7969876227838769135638) (lf 112710479093893)) (node (lf 101717107859607) (lf 8043600157037493141532) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 100061330178102) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 16845537300) (lf 3227907) (lf 3227907))) (node (node (lf 86871553228934) (lf 136347495596043) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197744801) (lf 1026906484061798428) (lf 141300197744801) (lf 141300197744801)) (node (lf 123160269373598) (lf 9150620990736868098106) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326271) (lf 1130514568553513002) (lf 3326271) (lf 3326271))) (node (node (lf 6375858207) (lf 119858310889496) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 112161729790028) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1026930672914841672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3449251) (lf 108862389141536) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652230) (lf 1117004865827602456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 109959619084340) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1117012562409111636) (lf 2056403) (lf 2056403)) (node (lf 1026906483658555399) (lf 6124994649384040972300) (lf 1026906483658555399) (lf 1026906483658555399)))))))
set_option maxRecDepth 524288 in
private def p31578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ef620e85d6811f023c5de808f23920904329811982320bd25dec2791d2525fe12085d684f7031c8c940b98386078a047c08f0482465432c80b90026464c27791d11d163a0c01f804302ca39ec73f8149020e254a05cc0b904f613be029818f231109ee05c9193011e09048ca8e8b1d063a1c13d810701d239fa13dc6590ca2194c4bf8973022e254c0748162823302ac2eb40b9804e3b4a047c67d011e05ac027918d0ca2194c13d8ba1168a2ef48e8811909de3a5c75d8e87037645d41058027002600a405c80c70db6079c8968e7f0eee1564755867f1d460c5401c800c84f719f40b5918704f63b448ba802700263b4e0f191d09da33b7c768816d1da509ee33e918702d61944329827b027a0bd40568e8702f205b42828eeea30f19f475f918d230e465404f80ad1d2e16bc0b586511d063aac0ba83c51d0e00a48ba4bb98326141233ecebf0cfa100c20391ca8cfb3afc8e4804f000a474c74b805f01221a7c33e86d923aa06ec02f86510bfa17d410585af1d56472c8a1856b0b362ee28eac1bb00be467410585af1d5644ac8d351d38ca6019c11c8219233a087c8e84efd8ca23bfc8a18efc8d9f1ddc36751d184063a3a8e7c18f04f647360298102a397194475591431d4d47260028e929df3177477c40fb809a02448d480faa38f02ac17a51c584ba470e8b486309dbf05bc0ba8ede8dc71b8c12e51c18f121a4a8dfd1010e8d463e2f5918f0e8d1b3636691bd8f121b628ddc1a7061d3b6e20c8eda97732ed42e38bb8a373024403791b78d3a1e1c348512b881644aa8dac6a1012146ce048836f0d421c2e3bb870a9def013c0288ef6a257018c328912a9db71944282413d80ca04f2002cebf000a3b6c74d51ad80d23b7620580ae9db746748c6823d00aa194c3288279232a0bd40fc809d015605ac0c9818b005606d41e28edb235a19640b286511d823b8c7758eff1e06050c25d8a4c9db7063c04e918d1db63b5a002c23d00aa00140e18edc8d671acc04851b18eee1ac28d4c6b10eee1a82359c6a30d6603da8d3c5dd1d5d1ab63c386ac800b001411e80551dbb3b740fc4ed9847a015413c81f8800b196432b823d00c6469c1168ebf0ca20054013802b232646a404b80ab02d6064c0448085078a0f1c09f8ed9031e001276cc1b51db246b602691aca35f1d8c36051ad9d56017c20185af2357082c8c186d8a35308f432982f51dbb09e474d4ed98cb2195c11e91a7045a194c76d82f504f20a1c76c4edb804e464c01586510156064c0c783c51da23b6c76e85af09762e82002ced71dc63c0c77f805d017e102425d8004a34f194c0e5821ca34b09e417651a382a2465a8d0c7890d79467632c86570ca608c411a8067047246728cfc235233b071410e471b830a194c328850509fa02b40d382f08d031054282467987f601440bc80910d3a1a8433c86810e421c2c21584e506d91a0e35e87890d3d001608e86bd0d8219f4341869f0e36024400283b2a3371b043b1871aa3331b140cc5185a30a1b128cbc6530ca204e60328138a32b194c0c282fb05e1464e0c59174a323031407e46a98f121aa28c7c78f0edd463632981eb80ce07aa895c3dd07811b46034912a8d0f1a1c368518b8f221d6e3c5875aa31309ec07e413d8ca6194409e41eb847208620f2c1e5002a07aa8c3c65304f60bec176413d819a04f28c2c7870d39460e33e91818d3e0242785c651080a100478591431e1d1dae02a823d038607e2345c68b0ed545fe2718528a2fb18448b2866aa2f7015c1908378a2f3005c01581e2a2ef13445d151758ca61944881c06502790bbe308910285db0bbc05482ec8de702ac178468f85561bcc34787790c6145768ae86f2a2e707340e78608a29b0b2c8a6468d8d1a1e0a8b8d15f22cb45943c6516f80f20fd28b6c6110cd945568aa86f2a2d7097c8b4c77b22cf1e2c37151658d1e1de431951638c3e0da423951618c4e182c33982950c95457e30e866c8ddb1e3c376515d8f1e1b825d3cba709ae2e1a8adc48306d243a28acc0f504dd1dce3b985ea8d731a3435c515789163d928aac78f0ef1454e0d3852a8d131a24378826e8e5f1e3c39751518ca60aec15e8257042d1b963bf86e48a83009c0148540a29f01e40d28164a29b068c03c8164a29708dc10b44438cd2177c3c6878f0ec910ee21d809b08854526009802906b1451e0e381c5227d451615d913f00ce071411c8216a28701a420983290789193e338864ea283039401381e8857f194c16282bea27f194c15f513d8592199289dc3851fc144e602b83748d671d8c359513780ae104c1bb91358aee160430451338142029c0165131838e0724304512f80ae104c1ba512d80d23adc895c415078944a602b86470c4a0df2893c645095d449620e80aea0b7032c2295039a0be40e4232905aa247189432641b3805203aa0d7c1b3012e06ba890c4a30c9d447e305864ea23b145c2078440a2371e1c39045218a42199288cceab09763ada27fc40d00ae0e3c190837689fb13fc05584fc8a03061c28b840f0a01445e1668664a22b17fc2f8911385961992888c23b0431443e3188547221b1dec3a4c78b0e91442e2df8664a213032c06a8162a20f10c421c80aea20b18442cd85c3220718c4335877922031e3c3c650ff8c2a123431950fd81aa04da87dc6170c6543e60e582370401) (ReplayFast.packedGroup 6 0x46a5dec3e708791cfe33b86648e3f0fa429041e7860619942dd81e68dfb16fc164822c8df725ac5ec46c18306473207ec053030603f235dc5bf04591ac633a82c922151a9e2df83ec8d4700f407246a182b200f4076469f830e14540d6437d80ae0df234ec1870a051a4e8f686c08b1b02d421e430d8e7e1bf2182c30d0cba0c120cbc7010e3d040e34887870d75024674d8103032e3aac74f80610302465c0a7813f234604f43288e831cf639fc026817b006201b434987890d3e48940488eaf0802140475b41979d3e3aac2c691e70caa1964185810300c204f47418e8b009a05ec3538e7f0176041c0cb818d1d6e1004048869d0d421e1c3bb86c50d62066c07b80f904ca13947854197827a3a0c02680610ca2465c09f81970d961d8c351809107ee100435ec5051d6d1a9e32c86510cae44b4063823122ea2d440c684b31d6d1636081813d0c0217d414986550cb20c2c14b42d98176041c07b427f83ba443a104c04d009e3b52081ce871d3e1bec15382090206479c328865305b209fc65a921d1da509fe08186590caa0c1c13f80150b190b663288ebf0d7a0b622c6d1e7197602c403180550cb2194432b8653047e09fc0e1822d010a2d040ce91251da509fe2c68ea7047e0154328865303f209fc5de8e831da61a9c75b4cbb9d56196432886570ca608c49158501168a2d041f891b68df7040c8f38e9684133a7c32a86590616040c8f386530df63bfc1538cbf1976082490e85c71e1d1bee32a865906161bec0814717812e026c28246fba3ce489c90e8f008db310042018f128b1b106c2c6411f80ce4442081ce871d3e047c77881031d7e194435ec501234d0b6674b8ed31e123ada081ceab023e1af47498ebf009e040c8fc91d08207100c0bb805d230602940548eb70cce024435187630df60b6413281030e2d1af635e8ef103061b6235ec11f0d7a3a5a778ceab1de248640c886010bea0a4c32a8659061612dc7854ef19d56047c7869219233e194477885051df6103c77c4ef18ca23bcc28280670ca602b42078219043e17741018ef09de7194428280670ca602b410c821f04063bca90cc6550cb20c2c08f86511d7e3b4c75b86671a95467e32892192307019c32c86570ca6467c10c4f0d8caa1964185811f1e03194c75f8e970b5e0a9c65d411f823e194c11d8067043a07148e88e92823f242c08f46d98db23a5a08fc11f1d5508263288653196a32fc7808f0c823f08249148e970ca214040bb805d1d263adc02784012306047a915c6510ca63b4c5a052298412104432885050caa196418592278ca2194c74b8ed3054e32d2912c3f9012146de1d78b3a841305dc02e8e931d5e3a5c02783f904111c5e3288e931d063afc7698eb704d21c5a76dc2691d0533f620780ae841b00341068694989f46dc03847178cce326236cc6010bea0a4c32886531d263a0c74f8ed3189d1af632885fd0bea194c7498e9f1d563afc15385af19e63b4c76d859b19fa3a9a08fc7170db21af425d811f1d3d488e8ce808ea437105c90d522180aa0e5c2c2837a9ddb05dc0b68eed0241313e1538269189d3c263288653054e199c67a4cef812246a434f4ceb8ca2194c67a8cef09d233aa090c17702f23c2208fc2a70242047c27083b2a3531e2438b43c180d20f02783c091235203e2776c6511e0e1404776521f8ca20f1603483c48b1b08fc2c6521382ee0174909521d883a486e11f85d6a43302b42825217881e141290ac41d0a09484e05f826901f533f62b58cfca4230f1400f80aea41f105c2eb520d8ca6019c11d821d0056194420b83c4a41708ec2eb52098a3a1102353c46d19d50ec63538090841b1ddc33f4121854e00240058121076208323c5c69d01210826048869f0f121b6415381bb04111dc63c587710bd53c2e328865318b2352c1688cb49e0313ac6594efd86420d62775c04301c9242e05580a90bad143632a805f00b601847758ec11dfe3bf4895846d0a523c04286890a8bb71a8c048458d8b1a176a204c4091e15481e3b186faa30b02448c2819a8dbf1cfc36f410180a60402902c053032203fa5eac0dd01b62f528ffc053018a47fa382c7770e09480e0e2823089df0314277520180a647fe0c180fe8e1f1c0438751fd8dfa1cfc36151fba3ba45a48e951b7a36e02428fcc03f043e07140f14683854e0244341811aa2370244215911b0d39469632991a4a3cf019c8f351f784f20c2a76cc1c31db147d68f08eb28173010c05c51f3854e08228f8c05f04111b8e3c586e2a3df45d40638168a3cf194c8f346f58f161bd28f6c7630db947ae124825f0dd61c0c3c291dc86eb015c206832106e947a602180e88d331b7c39f8698a3cf072c11b821ca3cb25ac4d18c1b01ba29c24b5c96b01b6037c56d496b941a03844b546858dbe003439f86848daf1db436b51e3859e0c2a8f0ce8302163a2a8efc053018a0402346c68d0e55477630886308e731e2c39c51db872e10f2511ca3d144613ac50d51d9821239fa3bec77f0ef91a9635280908e4f1e2c39351d78492097a8eac61b09d219b28e9c24904b946260328653231146360c582f4a313086c10c8027015245d28c3c181234504f60c4813ca25b01943288653018e055409d5119849e0b441554eef84823b7e20885d68f1b1e3c3c6916c8d1f0924347408f811e3a6a769d1191d0d)) (q (ReplayFast.packedGroup 6 0x1f8c3fe824f04be133426586e1088a1fec271872f0c4603d4240847484df008400880e5258a019c03287cb10fe2134127825f0dc21bb4473862301ea09bc81982a720594b2e3119158a5931bac39652c78022008c0f152c5813a008408252c38d16177a960c011004607a2344c6890f254afe22083f09077038441d52bd8eaa1e4a95dc237039607ea95cc041011107460e881d30c114ade02f86a4a56b4a0c1668086a567186433552b1830a02ba957c3df0cc946060c380ae8cf71474253436b88360dea05fc0bf02ea01348c091b501f619ec367836b03e51e363c68778a55b1534886d10d0c614aae298854aa553011c91252a7a4ca16d2952c68b0f014a8e14b864aa54312ec1d950038ad6400a34cc06d0d3247c21dac5af07694a7e0ba80bf02354a760338239015d4a6e11e81f8a533034c8814f07809a3c1a94bc04700594a5629e92938c521822948c189019a0412945c41325154a3e2da928d859e081c15c517185e20acc91645d185ba094415c44ed89da174433450a585a245c24a1c08302d124ae2978546923b172c85248a58ae220b63a0874681db19cc33240e781da004c07348018b8e19aa37bc801123a1bdc4a188a50c161944416892b0cc9235e11c82f2905b20b42df88d6925719c4495528b86520dda944c545250f1d143ae528584c20d862f3854a86af0d5c00b8360a50702cc044494780820f8419183589283191c2fb855e91eb0cf42a244bd89d612f237bc6f70ef61d6c4a048019002137c47a4941928e018402f8940a503020c0968166a4ff19d429152778c06157c2ae8047064a0d62488c4e322d91bde93b88f508fe2442372c6f70dca475a4a0c9410b6f171c2db527d834e0c2293dc12d099149e629d802ca4ef251c93ac6110c6549ce11c82f0a4e3183477852698a7614e4016492ba4d224aa937c06100be16da936c2c50cc949ae0d2819f015d235e93588d6914b0b2c452491d923a134447a526b89ba23d2934c4d711e90ab612482aca4cf018402f9262a4cb1df43ae52638a6216e28c6c239056a4632930c063016202ba92fc01303c5497619083912271496e020808685b70a9c16d525987820f1419183f4a4af010c0f44cfd830e02d467e46ad8062013492b82d90d5a1a4292bc14900d9495630681e8a4a71a9418682d6a4a30f44927c0350efd49360c480cd0269492e2df83f2a493130477d5247813602642eb522780da489c0cc40f782f609a407b5245818e06040a78134a48700d41ea8070a48304d409c80d5098d48fe056843ca47b00f4074523b8a3e1992148c39f05210a0e207850284ef09dc1419239865a0cac304468380be1a0a91bc32706b148d6029818f015d48ce0218f0f0ec548b617882f3058e48b2918c0a9035548be1538177023548b6128913ea4570b84057512583264492914c31306d9489e8e086c6a44b0c9c1ae522188320df2892c2412249486620c837aa3e7106489c51ed804e03a28dbc3d500dd468e13282eaa33f00ac0f45199881a44e28cbc0b1035546462668504844f08a41138664a2970bf43325145864244e28a0c645095544de3819198a25f09042ec512da28e078a894c32106f9448e00e81e2a2430c841bb511d86260dba117c40d06f908ae117866304554446390842aa21700fc058822721fb057404250f98ab20d72789c18f23993c3e01380ea989f0c841ae4327864e0c94304478f807e08a41f580888f170904179478984da1bb43704787818a03fa148c6450b550a2614485fb05211b7636e920705ad19e602e86788367005c0d9477f80b6313a347c6170d1d1dde19491368eeb017c8f9450d89c614323b9c60b22511dbe02191408edb194c8a242d982de0b623b1c04303c51d7e30591208237017408d407180b601c2105c05f0415047602e811c86df01441b7406d80b601b21dac06107690db6028836c86e701441b9437180a20dc20f9c04f03e503e602680f881ef013407b43b380c20eca037c05b00dd01ce02d80728eab1dfc3b9474b8efe1d52399c77f0e651bc63bf86f08e8b1dfc3a5400d8eee0032355c7770d551c0e3c3878a8df31c0c37c46eb8e061baa39bc7450e6d1cae3a2872a8e2b1d1438a47598eda1d7a3abc76d0ead1c4e3b687128e9b1db43a6467f8f1e19fa3a8c78f0eb11d063c787508e031c043a047258e021c92383c7010e0d1cf63b1873c8d971d8c365467b8f1219ea2f5c7750bd519fe3b785ea801b19fc006467b8cf6003265dc16d19753c3620692209e17019c8a5464f8c16193a784c60b22453c0605a911c877b01a41de408d80c60232044c0630111157e306855e83f301540fc43bf80d20efa1e1c0690785080602a820083fb01540fe41fb80aa07ea0ffc05503fd0876033821c842b019c10a421780ce085a10cc0670431086e033821a8577194c15d46478c16191a264c6510991132e32884ca899b194426644c78ca2131a1bbc05706ed04160298104810f018c043408580c60212045c063011503fe02980fe8abb18342ae45658c1a15922b0c60d0ac1158e30685628c93182c324464d8c161932325c60b0c950b0632982c0857b194c15e42b98ca60ae277dc06521f904de0328136826b019409a413b80ca04ea1bcc05706f10dee02b837a9df30ca48974ef380aa43e2778c5bb0cc93b560c18053232132ee02e80bd0282) (ReplayFast.packedGroup 6 0x4cb624d848312294c962df808307e943de0ee91d29ed73c6c7998f1502863cc278dd0f71e3605147b550f78292050478c50d3814602540d890b48f3f016c030879f1e420f847db4f078f423c1a3ddc42910e5143e87b87bb0a1e434c32290f70146025400d800f03624c4e07490b4a1a7014c7b480a321ee02540d88f8721a6006c007810701d23d2a972c0531ed14b3602b83691fc1458e1639324a1ef20dc869c7d109ae1f1a479c44722c523b61b490529093015c7a083811e7d20de86980530a1e20dc322863900aa0a3c12280a70146129c28185a30b42212400d800f01d223a442880df20ad212647684d7109123b626b88ed10a623ca869c83721a6143c25385a110e2135c7d150d38a1e20dc32280551f3120de875850f21a618f40298f69106e01547d24837801e007441b931303d2080c7ca48378036003c074890f106e03d443680df1e95434e87b90d2a1d7189c14a92e4a143015c7f04f89a59a07a2287c50f21ee3fca287d32d0a1e108402b8f8925ba0ea431d90ea9f134584339864725ba42847c4532d8a1e108402b800f003a4b7499883a9265e168c0f4932ca6631eac4288487109d4cbe21080570752168c49288ed08f62432996c1dd00ae014c7a98f8f08ca2252429c1dd265520de41b81f110a54cae4959327a38a097298fc2031f25426e3d58055001e00740f487d303ba426a98ac05500a63d5402a81091e6d3e2602b805500a6003c00e92dd0b4607a47c493150f561f4c0ee906708ca426298ac00f003a07a402a8053090e21cc428892501ea07748334f89801e00740f48055109e24340ee8f88a1431684850890ea5bb4b7498a8909093a22f298ac4870916230a96ec7d10f82120c3e6487191e607c4436450fa1ee143c43a8870a1433e142438fa390e607c44944f85a63e1eba43ac05700a63fcc7b384651fbd21c628790a11f463fcc44a80531ece0a543e68871021621d417d8f849f4701547d150a18a1e43dc029805700aa433485f90752142119496e86250c4e243e48781f110e14b768668057217e014c83a84650c9619cc44a50f7814e028c28150eb814e028c2818fbca1933eec0858f588a1f029c05185030a1d42d67bd8f3b00a6422e0838f589fdb006c00780e88a1f143c38c8fec9f93028c04a81b1059606b243ac0531ece09a47e4450f8a1e028c05385032192014c875908b264e42d443a92dd121d422e05180a70a064324029908b0146029c281850f0036003c87b8295262a03a407a8f49235f238c06f884ea1ef028c0538503012a006c00781b11f0a041c0748f48a1d7029c052805700aa159c2ec90ad21d615ac87b50c98c8a0e7c864450f814e0294051850f2656159c8d7839f0bb2140c3ec85cb21e546be28780a3014e140c32291aea1ab42fc2b590d4a657143c32280a7014602543ea85a10882140c86453299266240e26b8902a16b029c052805700aa18942eb85988a1f029c05280a30fa21f6428793270f5e1eec33992e50bf217ec28190b505ea133c26d87cf24f61e8a85ac7d10146025485a82d10f660b0c15d8309035a04b426787cea64f0294051805500a60a24313828f25ca0944178526d8ca649b23a1c5cb0cd1143e3ec864308f21f4430587ab0f760a543d782470c3a143c8af87910f26459c378825d040609b2287c247059e0b443d982c306160654287874322ce09740ee87a70fa616f489e4943859a250a992c12d02c54c8e8b3825ea6434c4c1ae531f83e21f5298ec2c306151fce3ef87f290f70774413483990f620e406f87b2a6371f543e083690f994c66484931789ae238a98ac87309ae21b2989c05700aa4c4629b8596a61f015c7da530d801e00740f451afa1921c66053809508811b0e00a81f88d33094434bc2c505750ef60c480fe86ef0c4c1c1836c86870fe41e483b306861c1438c411b88360dda036c3e106460ef2003c4c12205000e8b981f880030a9c001811b0002001c34c40038d8646bc36f86970eea000c036530b810a4c261638664a60f0cc43045305808a0d7a981c0610b5e06ec8d55301a4d614a297fc0ff0525174616185d0a5fb4bf497f896701be2b5a97fc0db01c2282297ec99f14da037460b47f38f461f1c07087aa8fbf4a143ef80df0fe54a1606e80db10914126824904b08ca40ba89ec65305861992396c6130c5d179633a913c845f0e9c11783aa8a970cf4396845d0bca17a42a591c504bd1cb6394872d0e9a1bac94252fb867a4be62988544a2d34be43a685470bc2179c318916904c14be6373878104c2178c31852f7830a4a7297acebf04821752971c53725c54bce2e392898a624a242d952f18a621d1c3a885b2a5df171429985b2a5db0b342df808304614bae1a5835300594ba6020808ca5cf1d143b452e58ce61922971c59f0ab94b8621285dea5bf01a403284caa5bb03d483a52db886614aa96cd1010cd54b5e06f92d584be4b4e37587850c654b4616492cf8c1a4b362de8664a58b151c8e2c74d0dcd40ce12380db04bd40b6123825e91cf018c03281668f5b0b2c03180650f5921be12391c48ffb0b4417747e78a62151a3d6c1a702c909be13782cb0f4b018c010801100ca1cbe074816684df1cbc13787e709be21ba397c72f0f4a1eb407087ca8f4b037406d884c8e5f1e943f180df0fed09be034806504de137c26887e90f4a))) (q (q (ReplayFast.packedGroup 6 0x3413383170cfd0e2602b80c300da141c7da80091efe0b6402b8ea51d4e0dfc25586450ce2057c175c46b0cc90b6602b80531ebe05bc05d80551f3a0294051804b0712066436486c72362468416c80f704ca3f1417b82eb05460abc65d8f708713015c0a48f250146025402b801b001e04fc0a08fa90109030e850800900ae014c7af806d07123dfc083838b01863f721c5c00900ae014c7af810708423ed423c864526ca0e2a1c4c05700a63d7c28b851d1fbe118c7ee406d80ae01b47da426b8c5e1c541c4406d80ae0dfc96e8fdd095a1914850400986fe029c04a8009088209ac02b806d0d233ed47d983811f7101b6135806d02bf015c075cfe100e33f541c08fee80db01b4004837f224d0026135806d0012015c029804b26de03ac0af80711f9a3dfc7af8f410a3a05f47ed86a107fa3c9401a83d50efd0dce10b8faa80e34cdc1bf8053120e0dcc79f8f5d1efa05f4236851d24764cfc7e886a111963f54791807100663e342ab85ac86e70dcc28e8fed1e650dce1898381080a029c052804b10924d8c7c0817d08da1a84794936b0e1e0dcc2b3856b0bb23fc20afc0eb04d601b402b8fb51f663dec1c0851d1f7103ae9b7826b00da00241bf805702e603ac74d8e991e763ed47d9840507020c4c7dc8f4526da3c8418e815f0d214db6025936b80b60ec27a2c0571f6a014c7ac846d080a029c052870f06e6159c2b585d91f8103ae02b80eb1fda3d0218ec51b0cca029c04a83e9087903ae00484e3032a01b41358f4501d60dfc0298fed1e5e11b47a588cb06393d16004890700da09ac07593370cca146c9b1846d1e894d8e0298f5d07023d8a7a2c26b00da4cdc004890701d64d8c332484990923d12483c4e3014e028c029801f00361944741921f22ea11b47698906a66f006c00780e91cf90c7632d831d0a51243695285de9197182c32286711faa3aec471833d0672243477888ca90470dfc0298e831d023d741c08f631ed2146c322936c81d7014c0758f2f1ed21a44322933681d711b441180eb0cc21964331800f003a19140f185e50541208e236866306fe4dac075cf4b01d6208a9b7c0551fda3cda9b6c31d0cc948ee99f923aa6d7191499c431d814e025418e53698a3a1c629b3c5370ab94d9638987d70f0218d29b0c46d0f9909ae00d800f01d209aa9afc05302e605f47a8426b9e9609ac2ac935d9e6a015492bc2031e6d09ae92b8f4b00da1914135535b8c8a4d661bf84aaa6af172c2b7468d8d1a18d29a1c0a30036440c1638136a65b132c25d8906a4af003c00d80e91e753f967da83831f6501b60048055003a01b49699343265a4d4c7f28feb1f420e047e99257263d3f96996935309c60dfc2308fe525b94cb602b84e300a63f6c7ee8f5f1fc2142c23189091fcb148c320891509421f32798d16b0c613c5605280a30cea0bca036c37f00ae014c9ab8f151d363ed47ac8fbb1d320e0c7d9856900da3f9400d800f265a148278ac06d0012138c1bf80a7012a015c0298f151fba3d94236843d26ba3ac475993589e2b0024271935706fe3c54798856d0ad242842308ebb26b34d5444a5195814e029400f921f232a024278ac4e326b20dfc053809500ae014c21e8f151d4e3a947af846326c64d7a78ac09506fe029c21e84e326b211841c1935b1e2a4d849b1c67511294d86751935f8cca4d762df8822a6b700742b4925707ce08d441153598cba4cfc29353578012138c1bf805700a639fc7a08f3b1cfa3cbc7a3846d07063cfc2b48895014e025422093558cea19941808526a687015c9a18f40a6a73fd41c28feea6a311b448440eb8036003c075534fa38a15322b4c0a7012a15a29a2c78d23b94cfe00d800f265b056c07252d380ae470e7da8fbb070a3ee27f2d3491ef53ea67b88f43858a04d2798c0571fc20e0c7ea4f1580ae3ac475283831d411a4600d800f01c903ae16680ea8d0f470c816456d803e003c306835c8ad30f9421e407187f6012c2b48fa900be1c0c34885ad014e025400f800f0b7616f404483bf1e463f3c1e680708ad3029400e82170b7a16b21e8cfe507a23ca22a4c12d04a20aea004cfed001111c696991d688d7007c007835d0b760d6218ec43d0b7616b218dc1dd10a109ae1bf85ac8013002402b8f40837f0dfc0dec01f001e0d62061c47d0f8d01b61bf871880133d24996837f0012143c96e84ad1e8d002602a8f3700a63cbc79d80a700964d14799816f26923d1c2888f4510923d2c1fd83810c8a00241b4846b08e206f4061805b00c2017478a8f431e62130c03640c382de176c35286cb0d0e030a0decf471e76191402a8f37036e06fc0608f350e8e1de42ac85490c5e24e2061c16f03e603d40cd40c1837e06f433f400980aa3cdc0298f2f00961e8448a826b267e09a48da80fb0e16002406080c306e615b42b4934c84d715ac8da870b06e6002418e831b01f609ac133934d8c5e4d2e33f8778a693042c9a3c4650f994d1628a851726873d1c1c28f44a67f0bbc48b532d8a0e143c996933ea6831b9c36b8204a67f143c214837f014e025422084ad1fd54cf629b855ea677080c7d247158e2a1e0a99cc5ad0b5614dc2b1533785960a8299ac52f0a89495e2ac92568b33459c13145958b3217dc2ca5333814602540d850f9803e003c87c530d8ab24c32998c5e90bc611ca997c6110cd1) (ReplayFast.packedGroup 6 0x29c035814b243e003c1ac8199078e016c1fd80a3012a012c7c3851f0a2a4abc7fc830102fa06ac09f91b883330dfc25786450c863e1c7e48664829710841bf801f001e0d6423583f081f305bc05d804b01f2052c0cc417583c6158a0afc51b0cc905768f886df256d03e636486c523621c0c1b380f881f7114c30440f7801203dc0368109268d03de03680f701f60d9c3e640fb81ee002407d879b1f0601547d0837f02ba09941348fc702be3fac21487d11e2a14aa0afc16f014e025402585db0d961104283819a82bb1e6c0b780bb00961aca07dc0f700da00241bf815d1fd60e041fd8fd302be05d40bd80fb1f8d05d605d804b0d66016c0308f2b1fce0f840de40fb86fe01b40ae8feb07023f4c10681751ee6099c07d415f80da05747f58039001202ec07b83fb02be01547d080a304ca09a47e3878b0bba3fda106c03900da05747f58009017603dc1fd815f0852226a0afc0551f42012c17d8fc704d205ec3cd86b282bb03dc036837f014e0254220851726c23fca07bc06d00120dfc0518095020e3e0c0ae8fd307023fac07b81b10a2e3fcc23691ae81ef03dc38c415d8012041c7c18eb11d6600e4051809502ba06c47e483030cca0dfc235415d86fe002401c81071f063ac4759815d06060c04175415d86fe01b40048039020e3e0c0af8feb014602540d5815d01f711ac0368feb07f64d4c75880551f423acc00480bb0072199432085191fe605f423687a1122a245c2ee80fb04d20bba0aec13f07f601547d080bb014a028c025801d02ba054c16682c71e563dcc10a805b006205d47d781bb0d0602fc8d18fc682bf3ac475980a3012a057c2b48fe70e32145c2908ff326aa11b40d58153265a3dca01cc009055e00e410681091f7508360298f588073014c7ac800901b20abc85a806d06fe028c04a820d007211b47de8515036220dc256420d8012036415790b500da0dfc7d9838126d23ee201cc039055e002474c80d9216a3a6c036837f014602549b48fb907f6083486981ab0a3e14547de817d037a0f1c3cf82eb027e012c0ae91b91e41083602a82af00123e641bf80d9216a4da47dc83171f1606dc01c801f001e0b64106835885b30abc00480d9216a069c3fc80db109d08361578009078e1e7c05d80d9216a01b40518095009606b409f82d907d60f7c7908fb700de0c64106431786fe43e47df42d980aa0abc0048f991d32036485a8e9b00a63f2416c86648073015415780091f323a6406c90b51d360dfc051809500a600c401c80371e423ecc7c5910b04461e3c3328fb90a3e06c416cc2ff05123ec413487ba855f01b400480531eb202ec1578fb907f60b640be846d00a63c1c7ac42d985b20abc7dc92d300aa014c7de85150852143c498831d10e60a241678316863b143c49880531eb201547cc8269062f4d1449942d9855e3ee403683fb00a63d640258f7b0f3605bc2149184855f0dfc053809508820abc036851d0a2e3eec7de84610f990abe0298f5900da3dec9a487cd1f7611b42888fbc8447029c04a8bbc82bf007c00783d906b1055e0518095001e06ac0d68085010e0fac2f240f7834e1fca079c0a3012a4ccc0d5851f01c7057433240c38146025400d800f02ae3d0c04240c1801e448a036c05700120dfc0298fb51ebe02ec06080c31fba038c7bf810702de03e48d886c900da03cc7ed850700ae014c7af816f020e3a94753819905b2052418e8f2481e7141c02b80531ebe05bc05d810701f246c436486b50e023a9475380a3012a006c007819905b204fc0a481411e4a3dc40438085026e16fc25886650a263f7c1fe84f481c7015c0618fdd00a63d7c05d837f01e6038c38c8fda81c74ccc02b80531ebe0bec7e2817b00aa3e7413480e3084603ec909805b1ee2054479240f380ae030c7ee851d00a63d7c28a8fdf02fa0c5c05d80e3034e0a82071c05500ae3e740298f5f0146025434f81ab035a3f7c17d851d02fa3f147ed826907fa1e8407d40c380ae014c7af81090f990306004805700a63d7c05d80551f3a3ed47528ea706fe028c04a801f0036003c03680c31fb603047ee81092276118c244847d070e3f7c7e680f30a56057c33182af1f8a03dc35786a906b6038c7b89343026a130c162930b07e20d62071c05700a63d7c05d80551f3a03dc35786a906b646f404a800f01c63c94885808504463e3c7d581b70ee9038e018814501c50d6e02b80531ebe02ec09f815d01c600c479242af8602015c05280a304ce3dc4178866300ae014c7af80bb1d4a3a9c04a800f05460b149858f250062051494f80e30d561afa133c0a30036054c157813482bf015c7528ea705d503ce32087d68183015c0618fdb00da00240298f5f1f6a3a94753837f003e003c06080f5020e03cc7bf851f0a2a3f7c18b82670cca0dcc2df85bd06b616b40af437387fa0e2c02a80571f3a0294025801d236a1b3c1c483728717029402b801d00be0dca1c4c1bb06fe07cc2b385ab25990c5e02b8fdb0a2a3f7c1fe851f1d4a3a9c1bf80a3012a012c00f800f0c8a057c23583590cca0f1c18081ab027e0574792805b006246e2060c47900ae030c7ed806d00a63d7c7da83890a2a3f7c0be846f08d20ff4060826b8c8a3f82060c0c10fad099e18082a081831e6c13580570012014c7af80bb00aa3e7402580390c5e1de406091b50d66)) (q (ReplayFast.packedGroup 6 0xd5410b81650e5e007497b530d8c0a1db2985c47f092a35f2983c0df12b91cbe03c872e87d706641f552e5a51a19aa96ec6130c614b4e123825c8ba70b1c2e952cd865e4c1a350c47f0922389a341c5330b9e16ca2b4c6830d4215a4163812d0e5d4b263758260a56f105c05752b58586094416e82ba8d07009c0148682958b2b1495a8ac109b22b5295ac4db09c236aa562c4dd09ae137c5625295807e021a943cadd09c236ca940cd1309c22a7281ec247207949262058522a47702cc04350438c2a34fa81ec1d704b93ff681e904302863ff2913c45102661322909c1dd1255483620583bea373194c1289294a3630ca420983bea35f18942cd4ee59dca18ca8d1c3c508160fd28d0c0ab05e5466e01483c4a32b0b2407651858eba1d1497c48c78012231a444c009111145ae99c8564a2cb009c014821d015a0f127d4c0a901563ea28adc18b05e1455e08a82aca28300a400b80e8a277133c6945127869e4c92891c435015d43f606f825ea14b007c85250f98c1619c433250d3824a0592852c0a7078942863cb86689fe310842ef40318a66184c0184fc986620c8c2ae4fab83a607142af4fa9843a00ac1e24f8d8e861fbe3f787929f030d3c9714f7f8312033409b4f7d816a11027b8c59d0a6e3c5a7b0c0e104c53d162ce93669e871d6c79fc7670bbd3cae3228f7a9e5310a42ef47438c321d0a792c53107bd3c7e4958f1d840615c278cc2e905193c5e31285909e2b172c6aa4f0b8b963852783c6e104b93ba607a91569dcf038406f896e8e2b124c38a4ee58b321dea6cec5311b3a4bea771c0e101be256a770c01703d13b3e2f686649d9b037c4e34ec9803a029410e40ed8c1603b26ced2870b7132ee2e28e188f1b1e343194c2b86d215ba05fc5c7017d2ef60e285629587166c2c985a12271241e21984a30a45232e1a78562918b171c8be48a5808e0fd2427c35107e921268b291d4908f11fc12380e122d643ea422c5b70b8e20de3ac87950cd5208e1aa81e10ac51fbe3be91dc8fbf3b3476486671d9d1eee2e592b28f430d541fa479f801221123cec611221d1e6e00487ee8f1f49942db478ba592098a3afc009116d0e561cf83948e33072c11b821c872b0e542ca448f891e124423d8d848e2b123c23d89e68e03088c50786cf890a280a365c5cf22b51b26248847b18551b1e329930a8d8b187485246bf8c324d5a1a1c315068512f622684bc8d7b0b1c9404367839a0d9a1dec0cd07791ad60c9878a8d5f02cc95a451b8ce21d7a09dc05d0ca2018477391431dca017c77191e71dc2483477485fd0bea146a09cc6510ca604ec014813901560f140c580908d57028c02b8ea70ca2029c48386bc800f063400346a9831a49222b4c56901121a8600a80170d07085c05683be8bab04b426545d3825a1324303913e8adb017402f82ac8ad3026404d821700560efa28dc56b0b361bda289c41924b912b641785bd126d11be0d3852888d7070c0fc44698946231419f88b887d7094414543df83ba151a1c5c38b108e1374425438b8b7e203a1c4c027002607a21b9c0b121f90d9e13a81fc86b7070c0fe431d8c0a165a18bc607051d022e059808a83e706ec0f942d989a20b62175c33f25550b6626f84dd15850abe30f86150c3639d2133ca0509aa2582111cf5902163dea10ac20d1b4217146d2420d8b96171c6ce41e78c5214dc2c841bf9fde44ec7fa41bd97f235c40708ab6800f035400341b78c120c9c0d6c53f005902fe30880be83370bd417982c3227d046e2be811a8333072c785417d947e077452841578ba602b42ea40f78b9619ac3c986f10e9609b42f3857081e714bc49585cb1149030e020808480db1204243848d1c1101ae0d685e5035500e601c88e9090a238a01cc49108fe2422018d34b0c610026004806b00da014c02a8f651eaa0e0c7ae8f69261a052a004c06b00720dfc004912725c9002607985110a3a014c0358e83007201b4004837f1d023d447b3935f01ee057c06180311e2d030e2028053012a003c11192b501863d741e383dd1e9e0c4c7b080bd028212ec1d9919b023900c6029806b1d0603cc740806d007203dc0af851d0a223d9c9af8f510a0e0024018814902ae0b343ef922682af01ac02980551eaa03040a5c2031ea503de1bf86630ad2208a079c06b00a64b94036936301e64c347a940f380a601ac02a807184063d52035c06b01ee002401c806d01e6041c038935881f30544043407186fe19140a5807081e703dc036837f01e603e425640f380d603dc01c806d01e61f5c32280710f9a14442368ff881e703dc1bf862d095501ae07b803926b601ac1bf80f701e63fbc0a5d3691f0d03e69b0850e81e7002408380f7007201b41bf801f001e03cc31e9321263503ce1bf84ab01ed02fe8b2866880d70024035810708521e6c036810701f101ae1bf80f7007201ac05f80f3224e3e1a079c01f001e4ccc7e4814b06b246542b68055001e007433283eb0b7e3c7c0f382031e3902fe035806d06fe15b407b8039001205f48ca851f037e02fc796815707d6069c07940bf8ada191498680bf0aaa16b205fc645232a0fec051809500aa199418081ab01e60b340a98f1f1e3a0a6c78c8037036e09943ce80be82fb0dfc8a08f8680d701b407b800900d600e20a5c303266501ae018837f22820dfc2b6846b003e) (q (ReplayFast.packedGroup 6 0x4b44a3817504a24d949b78451002a03a46fb53cd96ee135c69753cb804e00ac22953c986a615829e3c6070f9f11449b780150f9d4f168f48560a77f14cc9a58755075a4efa5bbc17516a619cc9c48b76a77f11142664dd59c1613746ea530da77e06c2730c5c51cc1451e2dd82c7261a0d3c1aa8217228d4f0e5c284d117394a3e3b387650eb64404334866f0bc24a3a9e0c7670eca1d6c88085b7251a4e0a9ddc4d727754efe04d8502a77713646004c07982a137460353b9a7764ee29dec5c70c3a19a2997c5c70fdf1fbc99753bb89ae4eea8a8c2f322a14eee26c8db2a773382426e8dd2a75b10541df417582ea4e965bb84d709b22dca5bbcb8509ba2dda9c0c12d2702132a36dc23f03f100360dc800d0db647c29cfc65b0ac94e2e29b85609bef0b1c9c54db988fe36e26e0cdc11bed4e2e9b780152617058c0b380b101114b562e385dea57f005401583589bef37dc26c84cf1b514a4e306853725254a9e6af84d91add451e16389470b7615742af834d228e4eb2913d2a70c611e862dd807f0f41390e30e866a9b2b16ec00b807f06aa468a07bc61d01ed1a36346845c84db091c30b826c928f181429d936e85fb135c17e47cf81d24e922c0c4d709a235020bac2c702ea04b42bd862b0b76140c05080a7076e106420e8581099a0d341a783550bf2180c3038451005a44fc0cc8fab0b3616aa315c09d2715160620783b707d915ee2dd92270ba9085e03180690126028495f41b780121f020bac175042e06da00cc06500324ec224dc5e925a90bf62688e42842f0d54163821705fa4dbc09480e885fb0964074421786aa47b20dbc5bb02ea0d341aa82c711ce06dc10b87cf2712126c17e82b90c0a095c0f1855e842f3eac10b41b7858e239c6ca87cf09fa05d41aa834f069a4e242a78559273e0c0c17e816302d24c2c0928079128e0f9c0db85fb0c5615ec2c082b9083e123c10b41b78a9e06dc2d5539f893605d20dbd39f275a006c22981b6a73f009c229939ea61701540cc8bbda74e0ae224dc34f04464ea2247c01d03aa084c05741b78c1a4e7c0db913300aa015c05285d70b35088e111848f0936283c0368df284472ef49858222a14b133c6ff4d958b761f3c0ba834f06aa0d341638251256a17443808125025206649ca8629042e16ac7d54217842e4eb25decdeb1c1212246b747cf8cee4e22380c06500464dba111cd9508fa38aa0bad3890b760b1c1118f810cee05d48d193b900c601fc5de85d10c561c049cf801b01d20a740f185630c0a4dbc0a890b50f9e13443e347018b76468c9dc806300fe4e7c9d64223844616ec0ba422384464e2433b85bb058e468c031807f00f22ef485285d1275a4e9c01382b902020bf417f93bb091e1c029ddc5bb2346018c03f8079214a2ef416393a7271219dc15c82fd275312947dd42238b7605d49c48677094a16ec16391a300c601fc03c8bbd0ba242949d693a7004e4eec15c810127520bf417f82231459429605390a508820fb29ddc67704ae0ae417e8fba977b2ef4052821327594ee616386030c0e114c2b181290ed905d601580170a7205d29dbc5330b8a16d29dac4150a0530862e3861d088513966108c3509ca30b2610c4e909ce308210bc0a5042d26769da899d091a308a9dac49f090a26629d9c2c726de058c0b38015034602229d2c2c7274a0aec0c28162a7630aec15e8067274d4ebe03280670579126e24f84850936279a9d6c2c7274e00b49d5c12926dd4ea69d4848d094235f29d4c9e9091228529d3c25704b200b24fbca1b075e27da9d2c16302ce02c40d851a3a3460fca9d1c3f3016611029d0c323077d4e7e306865304ae14ec304539d8b8e4cba486c90d24e94e6e29985cf251e4aca326c59d0c994e660d1830aa72f172c221539585ba094497f530d8aba4c342b253938b8e1dec3bc875b220216dc259932ea723172c2ef538f8b2e164c9c6c41b22714e2e054819322a13e062dd8f80a71318342dd93089bef37dc2698daa89db171c30e91dd05de1dec3bc82d50eb644042db85b309da4e1e29a815ca70b13ac33453838b8e16cc2f0866a95f32be426b84db15b52be670384df15f14e062e985690b76489a9bfd37f09ae133c6fe537fa6a6381a0dbc653005a095c0db43eb8ba20b741f5537d86460f0a9bdc6110c2e32a29bcd10f0ef6179c37153778bc64c9a9bad1c512554dce26c84cf1b854dc6314853f0c114dbe89f82bb0472085a9b6cdcd09a638fa821c61120854dae06c902ca58b4b141314dfb9bf6134c6d753698b9e1a0c8c592b2a6cf38042698db4a6cb182c32982510c4e1822365cb8f170a2d845c486cb17012ef65de8216a6c72e0c2678b84a6c311345c04ad5a6c2133c26a8ad4a6c337dc26d8ad2a21b443497c535f889a37ca9a5c68323164d2a575c4df15d54d6e26884dd18094d662fd81f90b354d5e06f8ee4977b14ec5de535389a2135c7204aeb89a2135c57553098ca64c226e5c4d109ba372a9a5c5cf0c3219a29a4c2472699370626884dd09ae3702722c4d109ae39129a3c47f1c594d0e06e89a6a67f081c2e8533784a2174416e8627052a0664145533385d24a72540c4d715014cb63a08778a6431d5c2b7531b848e188433f52798aca157c1aa9278a5ef47141315227858e489c1db812d0ba6132430186070eda0aec2b1823907c2) (ReplayFast.packedGroup 6 0x24425cec2c7025a1cfc15d8b1b85ce0ba4380492782ea069c163923c922319c425189018b42191a424c67109464b6a3aac2c7025a0aec16f82e10e030b1c3808175025a4dbc8a7801d015e0edc27c85d48e7f43f40ba82c7025a1b2c0cf923c8e5f1cbc26884d31b651cbe6ff84dd1b911a8619e8d668c670b1c0ba86530b8243e2276c44926c1123e224935e83a710dc21780ae82eb1a8427681750c661d5472d8e031cba18440e98245186e4b5c51441d389da18cc0ba8e0309a238fc09684dd1b9a39743aa8e5b058e43f43b6936f227e00540cc872f0e7e04b4163913f03a60aec1678611124e0ba4488848e8e7f13b431981751c06134471f8c3709ba37343aa8e5b1cba184472c8c9b1c4e1cfa350c4ed02ea18cc3aa8e5b0d42380a319c4ed02ea21245ce93e289db4d2431989011c0e2e749a940bf8a62383405f84b909d9240658d890126924efc9a34b1b96364d269a484d717154d269d986330c0e4ed4480853104a24d249f0914da29a2e3a9a6c44926994ece9d993bf973a18ca9bbd3770a8d06b629e81ac8c6721245d48849277e24043199347a3aa3912319c53112024efc42482c7025a0aec89f82cf040e18cc9a393e18c2209fa9a3d3471c1518ce5d686110c654efe58d8849899e21229d5c2070eb64faa3c6c6110f19475630891d48c6718cc3bd87790eb64404931916d075a138c2654849a80e4fbc48082c7025a0aec16784d7269218444248b80a69312142488b80a3ab14c413f473f8eaa0b1c329812d276a0aec89f86cb0be218ac0c284cb0ad205941f1873e922318cc1db87790baa4404488514d974a11245908e0d166924063aa8175266e1d545d584d712012e7630393b492031d547049349183a24046448b9d2569240670d8e1f214a14c4163812d12020aec15e8607040e49ec271918a920304b447e8901059e0b8416f84d91b66453405783b7099a37cc22294090f2647528c5c5c7277a462c2da53498eaa34c299bce5b09ae38428a3d18527d5395e0dd815c9c1b185c9a44b9d825a429250ac49908fe28523aacb9d0eaa05d47019147266e395c7065337973a1d540ba92d89caf1d540ba8b9d228e4cdc64d8e591cba30dc30e8e278b8e091c0ba82c7025a39748a68e59124a389c9f384470bf2180c30382bb227e0b3c1708199253a19ac1db87910baa1dc420c841d0a66166c72b52d989a238fa908d2d90ec93836339860b02ea170489e4b9d8eaa2ea47069147266e14c43aa8bad173a484458d52ab8a62111c33f87470dc24aac22d8260a4232e4c8408b2e9c8b391470551478eaa2d4a87ec2c7004e4eaa840c61b089a13ac9ff4e6181ea122c1b490809c5b01a49084e0d825a14c43aa860b02ea0b1c8a38673266e44f49da85c1088a180c303914d0e020aec89f936f059e0b8416f82070332007405783b70baa138c20e8419235e38349fb93eb193e38b461e94090eb938362e38e60982f091c87e475582ea1d549f1875527c24cdc339860b02ea0b1c09693b5227a180c30385c10e020aec3b6913f26de453416782e10332123c1db85d509c6107420c91af26c64fcc26b866d182e383c6428e0d0f26091c9df536389ae384a3aad363280e50049f093370ce6182c0ba82c7025a4ed489e84450c06181c38082bb0eda44fc9b782cf05c2066426b85c1281645346f88c87091e186c8ea8247076e1e4c3aa85d50a5e107420c91af1c29502e09682c7227e066410382bb05c20b3c9b7876d0e02182c339913d0b82453424783b70baa138ca025409848e188c3aa540789ae2e3aa00d3b327c250040ba82c7025a4ed430382bb227e4dbc00e820705c20b3c3058673227a04b42e0914d253a0edc2ea84e309ae306ca02c5c727ed500e08a8162a803135c60f53ff848e4ffa9fecb2903ba4ff29ffd2bd27794ff630e85c70cd24fee8df87e6a7f3077459053f7a7d6462c33753f5867a36d29f0d14727c14fce30d861d19194fc626793ef89ae2e0a9f6c5c7106f20dc9f5c5310b694fa62e385b4a38b07748e25147a28e4ed22b4c12d0ad2132a9dac12d058e49ec266862b27694f9e09682c7099a49ec1db862b0a054f961f18164a7c7135c2678df8a7c3135c9f051c5a5a647143f35327a64e1f9a9f0c4cf1a4d4f7e26b8c1aa7bb14cc31085c5224707c42b8442d885a448a995c1dd048e4caa9edc0f502214f6691c837ca6cb00540139364a47b058c91e8164a7af08fc00144878aba011c0f14483890635ac24389e4a7ab135c58d5381a70235f424089e8a7a7034408053cf882a0f029e6c40b07814f1e1d683eca78b0eb419a83ec8af715ec9d9c4d7099e304a9c0c47d092e2852241c483093a280a2bdcc1509a230ba0bac2c702ea15ec3399389279e04b49c093c526de4ecc8f6c01523d94f1609682c70c0e09642668415077e005c9b2c0e92615451e09682c7278d251e98587cf8082059a2bdc175058e15ec9e7812d2702251c271862b0a1e451c3e786cb0c0e09642668415077e005c19193c526151f3e09682c702ea251c12887cf26c937de975855c96ef133c26b8e008c7f066413c82b88af70b1c2bd863f025a4e046fb862b0d96181c46bd3b5099918fe6e0857ba79a05d45bb93cf0c7e15ea365d13f11ae0aea31fd3890c7e16740ab85a32432135c36553d18c3236029e7cb7726c7135c9b14df7858e))))) (q (q (q (ReplayFast.packedGroup 6 0x26404b82f0a51f094c9475155a2aa18d2947c255005932f611f81fa98c332f41688c60a457135c26c8db4a3c7080c7cc508f8c56423a8e0c4e30fdd46de67491d3183d46a604183f089071c54241518b808a03a28beccb105a231528bbc1270999454606480cb0c11453e14b864889db1844276514d813602ac0d85147830a0bc287ec07702c943be22884c8a1730b7c91549d3859a01dc11845d593a6175424b847d143d274e6fa8a11091635e2363d0b90d8e125c23e89d2a1733494681848b13a142466e59366a11f42e4698462b8c5611fc315849913a51b1e4e684811a0917566c3848113e50fde2e38442842701cc109817508f219d40d385270baa14ac2178437058e141409683f702ca17cc03f83e90d8d283616788008e7f10641d4421380e61cfc23c82130ad315a45a64701941a11fc24c8a1a842709440ba82c7025a084c8a7913f26de0aec217801d266518ae692848d13a1084e163812d227e4dbc31582130e0140a6848908ea03740a480d84970902361285ccd3d0902277a39fc73f186e01ca22bc61108ae4432840c4950942280a61bcc3708fe12644be4c37970212344bd4a0d9be212345064b9d9a061224692473f8e7e2d6a5c8c3db0cc918ae0ba82c70c56067c2924b2d888a1dc239fc0730e7e2e2c5cc8b9108fa2db239fc5310e7e2cb485c8b15171e2e04594908117052cb629881750ce20b1c61b8849120e17ec0cf84e30a0a02b417982b9040e2e7429884d1174a462c5964b9d971e462c594473f82ea1cfc2fd8c37217243ba5c8c175186e17ec5ce8b90a1e311f424b8998a1df2c548e28b28a123424450d847d13dd431e0928504a17342e44be847d12ed42e624b848116c5424624b84811b05423e6f88a0d091635d2814cdf3141e122c6bb501b93e211f450e4f3fa69e097272ccd6509a6362a2dcc2070b7138b609684cc9c4f431c2ee90d09c1b289426989fe9bc7186471c45b9875a16e26a4c099012e0bca391c5ad0b21123e19993a6820714c42d940bf882e38b2039c07302ea040c33a81a7058e194c5c580bf0c0e17cc33285c10e46352205fcb8b07ee3522039c65302ea040c33a82c71bc617cc3328251048a181c29881a700e60a8c2e08723017e453424786112699378e08183f702ea19d40d38073058e0a8c6e480bf09a2123a05fc5311706207458a8b29017e45326e4c1750eab19d40d382c70d430b7418543f7825a1d541fb448f974a478c462410380e61a8424784b70be6040a247cb4d0d4209441228073091e378c2688dc89bc713442988b2d0c2e383422a910c9b9314c45e4861721f644343bd84550ee1123e35085f300e6040e1638653020617042478664820718b4081492789a213746e346a1924e01cc16386a1177f13445a64927858e01cc09682bb059e2d644628b5c8d43352c6a385c722fa49d4167877b27560ae21f1c449088e34d214dc33f0d4101ce03983e30be60b1c329829b0b821994397848f82ea19d41288607058e04b493d84cd09f613e428c8069077e05948a880170132022214dc5f30c0e05d416386530536069c33a8665091e45dc391c2c7025a4f94266448f82ea069c6f98e1b1c3e249c6ff848f09d61c8a493c259058e18ce096923c85372e348bb810384a209642f9860702ea0b1c09f8653054604b493d84cd09f601a41dc810522a202949d3829b247a00bc03f85190a2a145c80d92af218e41cc84790b9236e040c94f43e38c6609641f18bbf124e04b425b4d4989a22e825dfc3e31a5e2efc5c8c4d11a8d0f8e0ba825104b209141f181a7124e21240968b91162a2e0c5c08b8f09d64ff21f1c175169a0f8c2b44c378ce2128c9514b9189a214c45c88b2d16ca111c311918f25f530ae2e28c2a977f05d41f1c671058e194c87c82510bf6181c096927b099a0f8c0b28515254519be3a48f3e8ad313445a843f7858e4d949b7407380e618cc39783f70ad213746f14569858e04b489f820705760b3c1fb856909c6501426e8de687ef1cbc70d8e1f1be6186c163812d057644fc167820727d901ce03983f68bab0b1c092862a87ef17543aa83f71c36134472843f78baa1d541fb866f091e2efc2688df2977f13ac26887238c3614c460e85c70cd21e443c9875b28124fac99f8c888cdf1d545d143f787ee387a2eacd5b171a17542688d488bab2efc0ba82c7025a0aec89f82cf040e08e438084fb05d217541d692630eb21e5440084ed8c36187464943f789a23952039d0fd02ea01cc3aa8927024a0fdc25bcba109a22e2a1fbc4b709da069c33882c70b8e0fdc2ef8421061e11bc29586450a0a10747fd44ed9706069c4248671058e171c5b2833d25f6451c3a38749040e44043b382b90bbe0b3c210866f09c611ba25bcba509a22e3a039cc3709a234bc2688175173a34cc29884d1058e171c03983f70bbe13b45c0861b09d619a43c887930e921dc439992f907024cc21fbc5c7251e12cc9e040738b8e13446818671078e141c09f84a30866241c42481870a0a105420e83f721de43c425b9091085605443919029238201ca61bcb9d174230dc5ce8d2702ea0b1c6e485c71a0e0cf497d91470e8e081c88082b9059e19ac30d8b909b93171c33889071092061c2828419083a10541fb843309460dfc1e3850721de43c4874831908560ecc8d48722986f2e745d249118c4a) (ReplayFast.packedGroup 6 0xfc419a83ad25e52ef6162946d04222ef2a36c02d02664ec2a35c6530ca233ca4c6c33f25f11b8e4c689b101c2255a1b0c3610dc551a60ee8e1090df185c437519f808e467c1ae546388b2518aa33c5e704b9518ea318c110c1a37b430585e11be55196306860b0b59518e3068ded03ba3042a30c60d1c06077460a545f825a4ad2a14c3dd016650a2a2ec1a70a4d463e8c78544a8b70f841af5455874e0ea4a2a945987ce496aa2bce05093e282a515c491093228aa539cadd01be29ca51bca3701be3112a2ac0b3075126664cc896301c2280aa29c62905254fee9fd8800a8a307748fd51238c42448a7e4cfc9077d489e29985c5244d513e3a086e0a89b0a2c147818f255e03faa25c211057d512611e82790005511e0ee85e0a88b16f42af5365831a4d9299dd33b1f29023e32c8657045a023aa21c04d00a23d7aa20c66302c950fe0158023003a00541638bbca87b00fc941543b9bc60c8c04842a985a2093c15454398c2e18c220ec41d12fd15962dd8564a86f172c30c844298bb356465c82d118b908ee11d821ca86b10341bd54338a4602d4293483b907621faa18cb3103ba2c2aa17cf9302163d4a140c1ff03f60a048b9542d85960592a15c4b1026d50a6205843ca84f04e47435425871e0dd2a11c31907fe0dbaa10c097015610f2a0fc40b274150761d684c68557093c155541b831a04d2805c19123991c1e02f805d20151a6e383869a891f123c15c54198ce214aaa0bc5370b3a157a0e5c1cb046e07e2a0ac1ff01524732a09c41306520df2a08c3232759503e11f81fea6f3037c991524989f249242635377858613242668415064642e49d845e1a6f217849bb5379a6f218c2a06c1f503c5502e30985cf0cd1502630184c9099a0cc49d652bda57a19b2a02d405130212444bd5405893e12645c253d98b8e19bc3f35253a4a616d29afc42506764b9e2ef92e70a894d4692982eea4df2004929c2cf060d1d660bf83fd24a51b7617283048b6b1eec8df892a8063171c308853323ba0bbc3f7877b0f0205fc3ad87570d1649bc97785b50ade15c49c8840100a20c640f883b10382065c01884b907960eca0e0c2a503821b748f841d98a621d343ac81d90a8d4ca62e3935f06153d0e7a185b2a633011c9a653178ce2128c32350c18ad64302344c61d0d12457a76ec18100ca02d476e510f82aa04da494d17303f9240e1b3837d27b200ac14081fc86ef10141bb487587fe0c641b642f985fe0be4332450fa13e09a4859404b81d24cfa01cc875007218b4254403980964c5c02580391252216201cc0390096240c287508384ca0a7243ac0a70146140c0259329263213a443a505f825a181c15d503ba16e15ac8584fa7825a3e8e16382ba9267002445e493181c240b2496c2490555240e27489029253143c274885c8073012c49480a70146140c48a803911fa006c00787d701d212a406f905e9253253c2748914924b1aac051801b227a199416581349213041c7c348e98c0a17dc14748c3849219fa44dcf990ad63ed2439c5cb21052146029903a86371d243ad892b03b34fac0eb82070459012e02580a7014a175a025c89b009624c428789330012230c0ec89290b96015c029831b124a168c846935121d90c6e49980091186076449486190b961f443dd82cf10a23e8c18d80f290a30154029829505111f4629787910f261d243a58f1e83b3015c02a85a10b29012e0ec89291266184c318877922021e043ab877b0eb6459c3a187bb02fe012c42887d123ae037c474404b809624b42e5861325de14cc2da84011cae15c20ecc0091186015c02a804b0b2a167c49289331f4e166c484862910e624b48ee877922021dec3ad87490c2214c42e38801273a1f9c2da87fd02fe13c40ec815c9f4f184400488c300aa015c2ca859f124a14b4887892d0b8e080c7d34039807223f423d893081e718640794aeb8106492a237c67508dd2b565758ad4904716fc41153e78b7a4f9a8fec65323f91ace02686b2a80314f489c53ff86d23f72643d149231531ee63d84dd190d4ff610782bca7ef01dc11a522d80c601a41f9409f80ca01a42664019858e0194033809d013e48b400c53aba756345c26e8d26855f1844157458b8b1618229f9c2cb034e05a2953c19305e1358e95384d709ba358a9f7c6290b2d4fb61e18090a7cf14ec0ef855ea7cb032c0b34fab9f5608729f0c18122054f060b48165277f031c8f453b5805a04a49d853b3830a1b2a6d5c49f1b552e765ce847f092a34129add35b1826134c60053ab89a2134c689508b9ef6422c79d536780ca019c89f522b8cba05a26ead22b1ba94d36034934ca6cb064c15d408f811e02425a9cb4d09ae2d4a877c12b21dd47be33291ef02c94d8628184caa6bf0b3c17744878c0a071c24353538316440a92fc02724bd09ee355816502d201948fe80c704f60114048934d864600b29a4c3c30a720c8c2b15347a25e09048e3533f9e8e3d94999c1071f0548be11c821ca3fb00ac01386512206464c0558de3a43e0242247c6070c0a123a157c2af1bc50b6e11e81fa824702f491791fd05b5035e09181630306035a998c3b907d9433685990cd0cce434296dc45102564b6c9d684cca5b7131c26483bf025644ca96bc5f9271d478e314928f0c1139168f18f8a96ef2ddc72252af851e4a8e0688608a53f)) (q (ReplayFast.packedGroup 6 0x1b462e587d10e85150612792ca81df045c0c894e301fe00a406780cd018a150406880ee8a83194432c86d102c61c6c04840ef985203bc30d8c4881df045c0c88c1b1852150407791cd14e2311c08b8191183630a433886272526268c07f86471886120401485a324424ffc5fd40ef888e03bc08b84e308f2402c23a92930e6e310c3cb87431891150608b8191239a30fc6148a71188e045c0c88c1b088e03bc30584e30c4e268c07f860909021504296847512221cc45fd874911e929c65388c4897b30364a014a71822e138c9a282cf17d619d4a7681a729c51f7e2e582ee822f045c33a8bea822f2fac58e82c917b2302c2df81170fbe069ca7947df94e230cc62389a318925384a77847924ea1e0434585df0b862fac42a88571836039c26e80dd18163b2c76387df29d60a7208bc2c90cca045c0d38083233a53b2a79c08329e34f0411a4c3397d630a460d8c4909ba302c58e85bf18664652a77cbeb28ba538aa76c30b05922c72a75c2e505c6074aa70d4e1183553a62df926ca9cf14bc89154e1a9c2108429494e5834e2faa619c6511d6e13ac61954e39836538626f8a7097b3137460d411794e2194c32881391d0e2f6408b8c32a143186c22384730e6e4282a6fc59d21d5536ea19843d0a45534e2e385cb1ce539de73a85c51ced4e062dd83b9069a0fca908c2c7025a4c2a840cdf50932287a337c5c70cde4be26b7d2110bbd281e2e592e693cf279c244908093cf279c24684991ad5279e4f2847f13cd120e24193811ade281c2458deaa357017c8d54b6b84b648e2138c1f101ea09c25b0d4d329b61b9c3ab874d16c22c945888b6d1e4a2da4a6f93dd16d5537ea0b938b0b76321aa69d4db0dce1d3458894df29a607743f38b6ca9bf536c373875716c22c945b593dd16d9537630586732279536e5888b6126d62c925b0cb6116910986124826096c3039c16582950ce646ec5b054d9858e04b49b754d7a5ee24aa5b0cb6709ae2d82962c1dd25895356146828f047a447295bc52f256d534e2ce85a116d11dc626d8a4a8d37093c3b8406f8d3601baa33d4670a8d5346282812d05e9533e06d80df15395336297861f0bd53cfe1248f3e9f9f15fca0743b588060ed21e6cfd1079a3f3a918c04522820d72787d2392271306600a8f0e94df02649184a0b97de0cfc5f849a194de282c06e80e11341282e50580db1831532e9de94c9a37e4be2a63c675227953162e393eaa5430b44688440188024a82a61c165007a058aa60c043007e059a91dc03d247552fe01e80868d6317b42fa86b0a8af3ddc1018f78a793109c2ef4f1984a23c6295bc33f0a89460629b859f27912ad61668162893f137c55a449389262b4c06d8c128927037406f8a6880db01b42498499093e37aa715c06900aa08fc95b4df388160f741e04a2b9456515a516c069082a460250ec65b0cc60c1a249c06d092638aa367c43307e9124e03684931be50c26161830888f71b3c5168a0f08f6287250acfbb1eb2042479d46cf8d9e285450346cf89221b3a4fdc9f513f612444ff54bd8bf2181c146457586d215d293ec675059649f2a5dcff31fee199c7e354b9a9363f72a5bc627077a0a32a5ac5bf087952ce20e8ebea5cf14bc97354a780aa529a864d0c91ef543fe2de85629fe3137466a46938b8e3fc208ec2a92232082c349811ca14b0cd41d68aea98f331e426e8c829c13091c9bc877b21fd2bee57d84df09b6382217ec2fd214a38228d4c5bf235152c630285f705151c0e1fe817f0e054ac612092b0a95f0f849be510f818e443aa56c9ab13c20b444db54ab85960c2aa54c3dd2506005c90643b5862a0ed2a53c1c3252d529621e86b1088148262a185a6a23b45cc0fd473d87f60e0488e458f816a1044904458981a603542c4458b896214122c4c5890b1e18222c3c5870b151c361cb919889ef16140fd437788c20ddc27b873d0e1948261cf9208a947063c08254a188064c0a951c0cf2545527e0b88702a52f0c9c94b541f87b2507aa4ec2cd00ee05a2a4dcfd307023faaa4cc499093e380a62dcc5b05a232da591cb23166e0b445ae4c6198c235727abc2c529313ce679c81091ead51a69a18a1091f723eca348a4b01be28faa34c0db01ba2c5247dc97b12a603844b84803900623ec07088569813037c604545b9d42516c7545461802a021a351c1590d450d7e023835ea8b70104306832328b5396ea3184858c16396ca30847b090a3072a30ce5b0c16526ca304e5b8c1a182ca34946108fe077472d54698c1a182c23d848528d1526e23f8c3aa9330afc0c582b894df25a456c80df14dd4d0e773934314e9525e0698134a92b258423e8962a9272d8426f8a46a7a3186c9e854918596039aa47c01500560d72a46c4df09c236ba3fdc38f0ab91fde3fb847f0ff54d86050809d00d201949b0548b80c6019c32d865d0465445e2df9116a91317ec3028590a90f075c11554858c1a520e2de85e4842f16ec10b834f24595206033806504a20afa18ec5fb063951fe050809d0a0551f60338065058a0af2a3dc2c3057949e62dd9278a6834d04130425b805600a412d54798b761572549d4791526135c546547989b6137c67054778052113ca3ac4cd2836131aa39cd2909b62a7257dcadd09ae2beaa38c4db09ae2b5aa37d46d09aa1344546546d9522137c66f52f387ea) (ReplayFast.packedGroup 6 0x1fcc79a410f901a21ec2dd84e1103103c684180530cda0c2422580f1021e2452225c01b001e145498940f188f243ec1bf805301e2043e07a8f5881e31e0c35c877b0e4e014c47187a301e2112c98740f181e241d40b9810e8f47146c02980d901ba422c0d387f88897141c7de840508950c2618487c70a361ecc0d384df0f451ece3e3851b0cea14a421984dd0f890c2633687d708f2146c33a84e30a2a1f649a286c5059e0c243d9466d91121524a1c87792202185c02b805500a61f344369073213e42f4134846d0cda1f62444c7d70a93146c0078053142a006c2a490c890e3128c8b0486d91461f3423f87c68d3f1d7c00488bd0a36025402b80530036003c074879f0072222450a80df034e1a7c454473b90e2238c436805500a603d47aa4549834e03920a5c14b1ea901c6a2b810b00e250ba0a4cf8702923cb227ac2c70a91112e26884f50e761c2c914836d08961172357c1630d5e058283ec5a5267541ee1ce8562a0af436c83e5035859a020c2df8234915b0b342de90f8915340d4829846d20ad143e28790729147126424688e29113014c84581b690e71894325483f894600e228dc88910e60154007801d107e22a428d85a310c707a4722451b8a3600e241fd07b114621cc02a805325ba39143bd877903ae459c880883f10c60a2416787bb115920fe969883ea0f741ec4398fbea0f7003c00e859f03d221cc44fc0551c8922462e285de90e722b401c887311220a8244ad0db20f5224644480a7014a015c02989110946228c2ec86190b962254874908908da227c87a48739112029c052805700a6225444888a91222423445185d908c2118c4394891912a11fc448508d912a222405380a51222228c2ec85cb0c36015c029889f21da1194846489f8b461b4444f50fd834643f23e7c0450f9d062692680cd252206249ca45978c0a17ec30086070b2e4f5ca44539f869e51e22e4c0d52615108e2e484230bbd15862d1939f0b46191c2fb8560985f51742ef4c2383fa050e29d81c30abd00060a1800089cb13946118c2ea43b001404850e186ba0d642dd933ca1bb0b1415c50138c2a487223dc05f00b60184809406d80da11ea86dd0dd08da118c86d50dda1ba119487051b380a2101c8d9444d889a349aa50c46120dd526e3288609292f1144227802ca90f16fc367547785b22b02a39c52b030e148aa34d4b301214b260ee92c92999489e3099226987b00fc0f4420b8376082a0f3c59f03cd0ace0c582b3292d308e61e84eb184551761e485b2a4cb0b0c15c472d8e5a49949db528789c2137455850c189c227d2851d0d72182428a566d28709be137456645a98b52433aa2cc2ed274e1b2aa01c4f9099539dea698e76a023017c02d9010a0f311842319078a7ff063420a91750052487a9fbc5fb0c0a164a061c3f101860fb29bac0830b7e468a87bc1dd26ea43da9efc4d115e14ed60ee8f3ea6873c3c2cd53238bc64c8a96bc59f26793cbe0858f2e9bef018c1154ce9a68651a456f80db183d2f6e293818327612f569f38df68ff70e5c3fd4317a97a08f418b4a9797b62a5c0708ce8931f2f5496b898ea76350cc0d5852694e74ec453980dd01b630729d8ca0f12da03844d24e0b95be136c7054a6b89ae29aa9ccd10125654dc630294d4a6670924984c1dd264d4b6e1249326954751cc26f84d7154536ae24c8daaa5af4b5c54680df12b14b5e07080db13794abe13982ec9607384c26f8b0298b7316c6a9521d8c2e184464a520b877251da894c2cb2731310e0138c42a10b0b2c9fb4c3f8c0630fa13dc65304f5084e2a1821280e7150c039400182ee0002838c67528b9406e20b920a8033009400c49078ce2241a383c05b0e0d3f362fa85fd02ae165c20d8651228625fc0484ecb81665162763c2c72769312612a92ae988f0b2411a4ac38c4a2b0a621c01325b5048e0bb8122987f113c96b427b8cb209ea350c2c90d4130e602794a098670424999401980220062614c9e72035306e129937086eb3be41ba83f098170b0c9d84bfb8162496a07cc0b101f10c5e2fc831697d72faca4d838507063f425f5d4b91f9a0e1c7ed4bcd8b7610cc58ec34f07d9268e11e81fe90af05d442ac5bf26111e5e2a185a48e6f071411d47318c4a3dc4988933d047e11aa38dc077016d11ce1d59129075103be07793df187108e629b9311243a164208bc1f503a903bea7194e514e2311c33881170e36310c48880ef081e11cc5f594ed163a064c39882f5013208e4976843c8e63312408b84e308e62f3430e8a71188e19c4a72871b188624445fd80ef0c4a1444323859d17d653b4167866d0f221d2458e82cb187e103c305885510ae531c85c85bf00ee302c0b2833b231a521c2a6447394e2311c08b80ef0a2245845f540ef94e2311ca7286712832268c61480ef08e61cc45e68beb05960a54187473181ea41c4322908488e731245388c471852186c4d180ef022e138c23987370f2e19b41678beb24fa23d43228bcd08eb03d47b4447394e2311c38d8c4312222fec2128c0b189230a430d8c1b088e268c23c811709c611cc23a838101ea2f34398866d059e2fac47ac29524f91cc66148c1b088e11e4a7287910e4e117406c894316391c6e62494e514e2311c08b84e30e861e4c399871b0842506423c84a3183630a44798bfa8e37045c27194371891))) (q (q (ReplayFast.packedGroup 6 0x1166a238bfe8557332426c8cc083b719d40d394aa817b02f46678c711b4e366449e8d76817b252405e82ab1af2319c5588bf105a21a3c08ec14723d502f64a4813f055635e46b88c6717e20b448ee868f0bc247ac3fe93450ef605e425a81db017a171c37a811c855725244c989e30556253c127869b08fe184422c8f3117e51a6e168861124ea1e343bd84e30dea446408a84c9088a1a6c298945101dd0aae4a4894f13c6093c30882ab09a211647988bf493c7264c4a4894f28a22f0a4c9c949129e2fe48f580df13d5253e6398bff0c2e093c79880df13e525266618c4d17a6334430e82471e62037c4dc493d85a218746c28da3088e2004298869b0f211ece3d98d708d8b35e426f8abe8a93330c26f8a8883b3171c0ec42ab9266152415582d1127a35e2155c6170c5e1dec37a82ab129235e46b684b50d89252630b862f0ef2440449e84d11002362a49ec4d11b1d249634f8d70820f041c9a2449f893e249455849398c62477430b8c729267319c2688c6a924b137c26a8d6c8437314c9508cac83a3074410d491d9efe0a4a3a8c7470ea24faa48bc099247d245604d80ab0355243ea178f7687a314bc962400f801e0f441e483d51e4d23f62ee8fc080a7014c0b348e3853a012a436cb67099e2d923cfcbf709b22fba119c2cd0465096e12d8f0e8967180c3039342868712cc1a1409d813a02a4055818b030a1e7c43683e92881231e3e39306917b02141f748b781ea41fa004c009293522a6004949691470024605489f80125162444c00917a921ee0048a2c90db002498041ad801206b2434c0092359218e004929690bb002498c485980124ac2428c009177920fe00491e290730024934448f8012123a418c00926ed20ae0048ec6904f00249a64819801242e20e9c00903a5204e004928e885b0024216480d80124e9a3fcc00924f11fce00492ea8fcb002494e47db801249823ecc00924d51f5e0048cfc8fab002489240af801202ba3e9c009220d00b6004802c8f9b1f9c0eb90348f8f038406e89928f8b0cfc4f147c1a9d2084a3d9c4df156d0f3626f83cc8f5f0d0c2ef47ab83ae1f9a3d3c4df15651e8e92084ca8f3f0024055942126011e6e004808312864c945758edd02cd1d7e26f8abc8e7712ac838472783ba14bc123931b1e0d1bbe37792ca8d5716fc8ca449f89a2127a1b9c04106e508ce2df808304651a7e2688d888a93330c28dc4d1198d11c6059843c879b1374557429b858e417c71641b7867e4b9a053cd7705363662052cbf308fe2fc202bc2110106015c192832f2495015e00482c71d8e00b415a93e480ab00242e9927b0422525a029d3e102d100e613c81ca803f009c10893e0803b18bc95292e080374a8c07f400f879a3c8a004c039003a007c28d805500a6029414a80090f561f340db89111f0a003c00d846520ce07743e985a320d1006e28d801f014a0a540048039036e24447c280a700aa426c2d190aa801f007400f805700aa42640ee87d30b46429a004c471014a002428d801f052a006c00780e90a924c5434f84810e76168445b469f8072007c45e8911121d1526007851b003603a40538039003a014c99f81a70fe64d72238c01d00aa4cea053c0a50012146c00f82950036003c41f86450f8222dc3cf893310d203a406f80f510a1029623880a50a9200e2052c01f0a3619cc3258625014a029c2ec916100aa1f643ea8f85123911c6004801f107e1a7c3e0401d8a36007c339801c889714cc6154309a0063ffa087d0bd213e15ac868404b8cea0b2c8dd401f803e231c087801f009509fe06f847080971d7c24c851b0956137c3cd804b034e00e2025c0530036003c025410f803e06da083c4e320e103c61018e90818307c407b401d801e007418481e2803f007c01c40a38b762c7204ad2571e69007e00f87a701e2030400f80950146216406f88fc814702543f980d900aa007400781e30a3619d416581a72956058ca2b880d059e0b7408a810d107245544964095803a003c0f1801b0fb603a440680550a36069ca2b82cb0cea025400793f31e6a058c051808910f616ec492401f81e2146c08786750d56015c02a80530612007c2f285f30bda17bc3068fed05260b3c17d94572676169405187d7220a1f62051c0531d02041c73e401f803e16fc05383bf0b7a146c33a80f106120b2405280a300ae015400d933b0b4a18a422581a729560b3c16e85d70b36180c296923d2206131c271827f10b224e44a789151292077430d93fa84ff4d1448b885d127a185413f444b8b7a015499d85a50c5216fc28d80a3012a006c007808704564e5476443098a360b24355800f003a49547c4410f81e2146c33a86ab00aa003c00e810f06120b2433285bd10c50c2602a800f003a078c722410f80aa014c2f985ed051d03c607880c10fca146c0d3829d0f5e3fb485a40c186120a74060844b021e1f4c3eb94470f55043e060810f08964a14007851b003604fc07286ab012a1c9c04385bf1cfa1792393c51b003604fc051805500a61c9c09a825105ba514c83e47278a36029400e92b50cdb0874115444b8a361aaca424309913e043e060801d001e495428d86ab290607a2060c0c110622034a23882681830304087851b0cea183496b913d1062203441588130c2609243d380db1e61043e09f801b001e00740f180e5021e) (ReplayFast.packedGroup 6 0x42542cf89cd003a273c87ed0350ab24c9284ad0cf0a3e425286dce0913ae135c4e84e099c122c3c30b862f0ef6459c60b8b4c9c1342e470486170c5e1de488087810eae1dec8b38be117da4f74462939d17d20b44271853717a2436c26e805510462f7a704c62d21720a7c3168e091dbb12ac7dd4e098c2e18bc3c0875727ba38242de877b22ce3b72704cd2d1c1234e285cd0fd2171444e4aa84df132d43f630b862f0ef61d243f390fd03ba444a319cc430c6543f685c86170c5e1dec3a492f9066a1f9c0eb85310eb643f42dc81dd21d9453e669842719c142e685c8d2a9dc73b8ca6789d0a2974c9441391a8a24b265c4cac4dd1329444e52f910789be2f8287ecb550fce43ee0ee8b0ea1db2f7c26e8be09c0f36c426c8e06a1d313542698acea1b713445f28c1713a942e630b862f0ef6459c4ec8c1717cd224697783cb112142d66d884d31bf9231e19e845c8f8f1f1c4638a608fb729bc3ed50ab83ae0cd42dc495f89be257a06bc101239a033c06b4055a5be0152853c2c921f91b4630c86d08ff314e43fc4cc98cea454a621c029188514e629c8cc8a13f196432b823490630a54a5b409f813e20c284dc671229d123e9d7848e8e6316743984377880a0dda428d47d10a1112e30f844a8b7308cc2dc8aeaa13316ec2af508da11a11fc24c89bea11b26f42468cdca11317e42595083802e020402291a2a1034dcc9b645958476165283fd1dd03b21e0283ec33d067627d283ac531221a115433f50739c26135c72e506995a213546f44a7fa0d2137c2688a7ea0d3320426a8a7a990b321426b8c9a9c074f8c7014a83990a137c54150678f2249ba54fcd2509be2a7a82fcb2909be2902226c44d1a4940f681e8aef09a62b2a81ec4d509c2371a801c1a727e6031ca1645c98cae18248a885c89fff0b445eb40c9825a458c91e802701924dba7f6c2d11001259e50484df12cd2fde26e8bf69f13196c32e822c9e5b08440ea495f89ba257a702c2d914ef29dc27084d51b512bde70284d709be2bda702ce0509b62b62564cf2d291a2b227c2cf8514ca13745314f8589be13846004f7f9efe2b6c26e8aca9eff137c2708db094ef0b6453b94769dbb40f496b4e6b8b8e39aa6e6c6070bf6000c9fb4abf825200b22cbc5f30b2d2af676e8abe85ab0b5455e8dcc9eef46c4a0f83a69e63386424c8a38957f2afc56b4f2da91a2b62583cb0709be3862514d4991451301e9dd8c0698fb31f426e8c8a98f3376c26e8e1298eb31e426c84d718e9124664f849119153c8e7838adf09ba2b3a783c4df09c236d2641d28109be137454d4a819502320c26d8a7a9dbb137c26e8ac69d930b445204a79802e02121d5c3ab18ea138453d43ab89be137453c40bda8e202f4701408b81160eaa58ecb1d04593b1e058823080e718b40394b6596be134c5b24dcf97de134c5fa4db9853a49f26d7c4df14c136b61f3827b19812bf626f84d715f92a0626f8a809b270ce46ed4d89834e05d26b6c9150a4935a616692ce9abf031ca204cfda7e24f0a664c34d28f1331e95d822c851b03441464043807e010c0b44c158a6e4c44190938e927324e453284db1829330633a911295eb2bd46e784dd1c091a0e34184e328390e861a78433179a450c1d043998ca24b3a1c7d38b071e0e645de4c6b8196462a5ded33d0cb64e2c2958c6b0a510e3e99e865b271614ac293838f047122262de8888831f02b41be40c58bee18142fe86030c1a535406280ff0152063c5de4c6f8132496a635c51304710bde17b914a985707dc2eb4c0ba44602425fbc4911b712f5604d8472977b14ec0fd94b096cf02640434b1da52a08c2147c605051d121e3028486851f17dc1474487890e157a147c28f051a050c16d43aba5d20eaa564c4dd15912bd626b84d91b5d28a6514849114112afe2708dac957b13747014abb85ce0ba40574aaf8b2a164c20c9400951308b461e823094ef134c5694a718a0a14a2535d08108fe1234508493d881a3c3a49cc4df14d51d6626f84d115d911661de8292868707d49f742d589b2135c6d641bd85ca02ba05ed47109be2bd2039c2d5037a116449e80bd12721dec3c087490eb61a2c0398a4709be0d0c5b6407382ea01cc23c875891632fc42688bf48f9b291c2708b5e879b0f349438d5e8eb3253c08342d58f9a116449c877922021e04345877b0eb61d240de80bd127a0b0c151875905aa16fc0ec88679576137c6ba42d585aa35942708aba85ab18442e3932f221a1f9ca6288010206177c1fe81b905aa0f24458815c8f9b116449c877b0e9206f405e893d10ce1f321a1c6110b8e4cbc88687e70bbe040c01d834290d7364c26c8d648f9b358c3e68d9309ae35d2433c2c3034e19d4994944714e11ff62e393c88eb30a8c433886b0ffa0bbc3f787590bbd06f622c893d17f224e463682470c223cc40de877922021e0434586111b2e171c40093bd0bbe0b3c2848a2d83b6364222cc4591b35253e16781da927b24f44a786c523ba1dec8b38a9917ba24c4681494f9a12253c5ee91d51a19278e3a48f249327511c077494f927a02f449c877b22ce35e45ff902d09ba13445b880d91ad21af46c7493d927a252653b84df18cd24f66368c67164a2f0c2f084dd03ae40d463247fd8b8e31ba34dd45117e51a3e16686898106059213fc49904fd12d607a84eb0d11)) (q (ReplayFast.packedGroup 6 0x624a294c7d8e3251149f3922f296131ee16e922e851f0a3c2af4ba98c5a16ac2558ff496f723ec8304b738c5a12ac59dc8fb1e8d2926454812b11ad015602a8c7500aa292400e82cb0cea069c63e932918f51a1e1a9834b1055066e26e8c0e813f0e6c1ce852280ab066c30b8a490c1a2cec2de8055003a4d2404f863084db33048388cc9081e10f41cd8eba813f1de4376809f1982370204fc091059e474413640558336292459d82cd07322dcc2de801d0c5a015404f86170c621dec37a868701b22ad408a8b7b223237525bdc6310ef244043c0868b1ba237549ce85c70bbe453c2848ff0813f0b34116871916f501562de9085059a0e64a45812d00aa45ac95f87cf1152027a5bdc3031c892dce32885bd0c1a179400e4b3ba74a29245b9819b0c2e18c43bd91670dea00740d382cb205a03640b1811516762dec26e92a3171d2dce524801d02ea2dcc1658ba909a22e3c9518b8a97532e849518ba496e705d40d382cb0c6529de5c584d71751066e5248617003a2dcc53b8c0680ab310c9b0812d281243fc1a9834b0fe60154428880d0422064c16f819a94ef16f407782cb0c1a19d40d38cc1250a4d2453b80910c620b3c3bc8eab22020ebc4008c0e96e7301c524801d034e19d407782cb162613749948c1e94ef4ca461a4a4987560074562867514924a942708a770ca24b445b952a59492007456286750c1a292c16485bd24d229da524cac50c2e18c43bd91671f0a0074498860d09ba0b64328948314914a8e33a862d0b8e454e14e93509bf7454c26f8dfaa543167c9c5529d8b7a1834a6352978a12177a913cc5704360da462e517f873a1292798c42122fd107e292841f0fb1247648e869698df311c637821c89333cc424c92969e633cc49138a3ca52f3cc49138e1c96772c9c5bf911916754a3e24c8a3ca50b19d4934528189c22a3293ccac91e4600c47bf40fb8b7603ea93ac01b077a481405583bf0995075641c81d5001148ee21683f49f3b20e40044df780ce37da366c6cd0415382e1018f9c9bf7292c26e8a488ea31d443f34dd9869a1592649d4c12615187e6ec8c930c3e328a6ecc6210c4638e2584c1d307e11cfe70d84df161103ee07d856288e71cfc23940a79bb2029a4b2c65d0a520e7c2934327a97e48ec04d896481f70c9c07d4dc59bf6134426e8dc495fb14bc2b84adf95fa382a15ccadf09be0ae2891c5df170710848914a4d949a137c26a8b82889b11341f64a4d949613445264cf789ae33da670c4dd19c1364e6c98d9a8b2b1c642ca42b989a22bca0c5c2b905e60ae40c5913ea4df02b4100490992123d2a3e2c9e50f8a27aa0d5d473035614aa8d0c82707e12b8626884df15c1449e0298089012e440a4d7c9b109ba26ba7c3c0ad23413c2e297856f105a151a65dccbb0b8e3c2a62bcd3f18ae0b446594cbb997638726ecd26f1bb2384256ecf871bfe135456e49e193c2449a8bed17d1a65376619c833d1bb149be19d833d1b6549ae338864aa4d31944332496586fa0e8a133c26709be13444b24e6b8b8a39aa46bc8d7099149362d6924ca3c7194432b80912876478a930c5ad1d754936257924c85eb025c17a4f9f9f3e3e827f4c1a71d1605bc32981db023219f20b7c16d02de3a1c09e8e8292df0b444b74fdb89763fa20a4c1491e9525a60f88968880b10141fe8fdaa4b73fd47ea83871fdd495e014835c813b064c04e40c58a6e0312484c9091ed1493611190ce90e719cc4394fe59fca3eea7cdcf9d07063e6a7cfcf9f070e3e6a914d29b0615482e98f8fa0a3c70fd41e051d5a47244cc7874119848204628e3d2f10fcd3f9e7d78ff70b5e3f9a8ddc40f0a4d46b67578ea307023a9a6b7c5c71add465e21d8beaa31f171c2e28e3a9f0f137c9ef4f83815a471a795cf871e563e0a8aad32d0c612b7e56f84d51c01454e52584e116e544dea39919699af04b41638e2d280622a43ec94c2952b335c2708a94982700a409a4b419682134459e4a65982629a42688a649827137c26a8c1294eb29d426f8c1ea24f2a7426a8d26955b2ab426f8d32a2471d243ad92f9278a040a883c7591bf2135456b50db9bda137c57150b584a2482c409485d825600b2191d03525da4c948d481c500ce011c191885d105643bc8b24e078866449a542cc8b09be2a120ecc5bf03b12cbe59484d7165d249e49390b496f72dec26e8b8a9ba3381c26e8dd0a173295426f8b8a9ba3135c6e850ab83ae21ba4f0c4df13c14256298910d21561f9a704c5330b9e448a694cd191a2613646944d1989ae137468c4e039c064f8c96c400da4ce003493140a5814a12542448c1098bf4f5458a4b7989b2334a396c2070e5929e626e8b7893c3134455049d18b8e4b824d5ca7907dd1136a0983a287c70f8c22648658a62463a2b2c5bb26721592430c2d111890076315801d18be00744ee801d0c2e18bc3bd916701de305c697429f83ba4b4a00ec01d053e26aa3dcc0db02250a7e00e86350ef244043c0868b10ca21845e08c630c2223142e3939d02fe177c1fe86a5061a0b5c13f8c54803b0a7c00e895b09be274214fc01d0c2e18bc3bd9167053e40cc883429f953a305c52f401d9c1225d470486170c5e1e043ab93dd13b61ef43dc813f217218343bc91010d1618b414f85bd21b6141c4f088c50b8e4e74a56817f0bbe49b421083fd226e) (q (ReplayFast.packedGroup 6 0x16d44d04b7b80ce018c1184b73a45e1c64145435d8b8e448a008c011004a0d749164b3385e252f23e2c7530f221f12597c7911627459c37a892c914b0d4400e407f80fe2292248c083059a250c2488164909f01fc4274af581062a2e16693c094f304a489f49fba276349a21ac43522dd263e2e388011ade2e0c3c8495fa336440a30bc3e51b59166689c9199083211ba248c0c723150d460dc82cb13f6257c4c7862d0a860a7492684910ef61e94041854325da40d410381d7071225840e291e9005a059c1a8811526ea1af42cc4491a3ba18d43188617092116663a486f50fce03bc2cc82ad1d9a3392515d1412316468a4afc98f037205d451594051412257c4308b2e945706e40ba80ef26f6261c5c5827f16892826a038bac93fb17d476749fb86b2075c4c789fb0bc226724fdc6350ef6459c1ac81d713f61d24a3349fb980e263e0dc862d11c525860158ee0928f18b46d589fa925b475c5ec892c820b4a4408282591f45202e11393c0864b07941ac41b983720072105c6df04150766040835c8373511c53a91dd132606e4164878103b20c920dcc94723ba1de488087810d161dec3ad87490c222584151898f0a621f9c2e3932f10024fa42ef817f03720ff40ae8f251015263e8ee877b22ce03bc14f8b3292c347743bc91010c22137c5c5895f1fda417a4afd1dd0ef61d247928b0c928f47743bd87490a8605f43f38a54924f24ac9cc8746915310849ec400d875a00323f9c95f218225823e2c74308c21afa3d7c9fd14120ce44f5479ba0fa1f123c3c2cd0f35045e29f81168e77194428080912446461c76944fd8caa194427e852b08664f3404884311771027632d809c80af019c02b46f3827e263a343cc13241912be0b480c726a5116639d8f84883f137470e43598de60d6402a8c7886b312bca23835900aa0b521acc4af288e1a1c0d3867506b20b2402a845909ba107a39dc055288e2af2343c6870de7511c257468780aa2af2315d18d288112be257839c85eb026417a45c9a6ca140a17ac2f5061512ce3d78102895f301c1ac8f85034e19d4164932901dd12662e38c2e88b34ca46eb441fa652383a1cec19b183d0e662e592e087230cfc19d8d7886b301541ac9447071f2c5426e8b1286b329e45c34325a88e3e1210cc2410615075600a81fc80d70b2c934405583aa14dc1ac90ff0b7a4b5c03580550c1a08641668c82843308d4020821904590a3e66984df151507ae166839883ab0754035828f059a18b40f5867706490a3e0f5806b1a322d32136c25108b20aea0f5c1eb00d618aa0f5c1d500d60154316828f06b216f4166826d21fe14ec66382a103d652c2136c1d506b20b34147806b0c5a09b402a838f0b7a0a8463e822c871f0e741508fba86b301ac1a9cb4d09ba2d2a147c1d500d60154306862d00320d642de926d051e43fc15080c5071e147c7dd428f83aa0154128806b003209b41ac83910b7a4d24306926d058e055c1a980270d0e0ba417387d3051e147c28c841f07263fd2147c1d500aa01ac00c826d06b20b1c1a980270d0e04a4174862d156a1e1c2de82a1051e0e747dd43538b7a09441a987f31072331c7964359858e09441ac8c4329b20054074921084db01ac5ce806b0c5a12ac1364391859a04b4a0482bf21fe08440e887cf11510e3e1638ab502d204a403e883886b3424431a877922021dec3ad8dc52736249a172d1bb0a5509b62d582538542433a0f5d22f0459079e05686f283ab01ac64140b79c163e3a035c055033201ac16580b70a6e4a842cf918125ae18a4a2281d502ea079c0f581170f4a0d2c30688130b921fca0f3c657069618a429b82cb0c1a1e9441f881318d617244a391270fe649d40fa829283ab18a42cf81a7071d02de03580b700aa0e4416e82e3059e16f484282cb033218341168253040e4aec7d5839d04da482c51581e705de126205bc39106b2015416e81eb05ca0b8c167806b033218340d387ad0fa6012c237827904e609f427193452122310c27c81d5015e01d405b439180d6076c1accdd11baa00c457a432587323702129c5bd05920c9411642398c0617f49b841e79976172c2e2928e80d72b1493c806b0a6e06642cf9445186d06262cf927880d7066402a860d04a606242de82c9253a08b4942934900d60b8c9178fab0a7641ea035c2c90cea0c2c04881a1035201aa0c4c19904a6015493c85372542167c314818907220e3c0f3823927de06840d48e2b0f463812129c67504a60b2475992ce864b43fc29d922e84a7066407392790b3e2dea0ccc62d185206620e8c4cd282213220ccc0550c1a2ea429b8199059607442de822d046a43fc03e82198c524afc1ac8325064246e438c823b0b3507460cc862d00aa2ea40e8916b043210ec9c584af241616145f58d628433195c165804b034e076c13982dd05ca4a4c884923d2206130439d41d19752066402a86290c1a18b40e893a90332183402a8ba90c5207443169149059614dc257918b1d6608640b483031b8249a42aa8ff4843318a495c8041248e0d6491b832104ea166a0e8d1490596012c0d381db247a09cc8c5919302d2010491b419980aa2ea429b860d16e616f4164822d046a43fc02092bf06b231bc19291b8822f094c08b411f8c52066410c811f03a202b42594b7381ce2dca0c4c62904a20b742e892b50332) (ReplayFast.packedGroup 6 0x152e06f854a8f4f202c0f245a98ab20d5a2c7cf2f241511ce82b88948523128c483843308e507e611184a50b51048602181e281fb2ec40ee8b1e80033a6c07e80170ca600a4015812103f2055c7e681190476242c2be8e9f01223a5c8ba8ea7104e3a1c75191ad070650a47598e7b0b1e000474541f982423a4c75f804f01fa194c01581f901223aac176922f05f6100c74b8e8b037616bc0b791aa83f319442fe85f5002e00a401583ad2286209c8e5859b235a3a8c1c18ebb05223aca090c0fd002e1944014802b253607e474f8091015202b411f83ad2286209c8ba83c11d7e472c8d68ea31d0e0f1c0288407285205dc9278e7a81fb196432886550ca60c44014802b1d7603f48f381fd1f9e4a6c0fc85851d2e159c75f8e9f01523a9c02f85dd043645d475791b324523a1c280812081fb196432a8653005200ac74987a7023208ec4858e9f1d2e45d410d8e8706160a9c07e8edb18991e9e7498e9b0ca217f42fa8653005200ac75f82150b360d8c19491cb01220bb4917935305f6528c74b8ed118711e163168dd900a91c260c987e48c9b189432646db841e08446ca81d322951a6e0eb85648abb069c6649071081e508490b90c1103204b4059942c877313a403943718c4a3b3a0f7c5370b3a18949c7846b015a08fc89c8f7080e701cc5f9419983ae0d62039cb6303de1e9c0398d811b0e172c0cc8d7f06e2399445643719a0a07bc33981991afe1e9c0f58d7b099e35f20f7c7a71b0e36140398d8123ba1de488087810d16172c17782cf1a0a0ee40ed8d7c833306642ae8cc483330a8c0398d8727a236042978d830b9e07742a38751238e3c2c3a388750e821c242b891bd03de47c2039c69b198a34145f983711afe01cc0ee86730c162d8c6c381990b8653a46c18d61238e0f2c9ec469b97e60dc46bf855d83ba09249938d8280e701cc1b8c55d0b3a36141b887690efa1a6a1b8c1990b861b6c2ae859d1b0a2fcc3c28f330afe18a413285370ace22fc45d85df1b0e44143f7817f07fa1a948da830d0e160b5c1b88e0b23a51e1637587850d3747746c3455d97e61b6c31485370c1a23046c38b630b7a51149f3855d03ae07845598d611ade35ac004869a95671b6c1e38ab31b0a537c6824ab38db618a430691fb1d7633141289236926318a429b853928f20d549c7940d21c11b6e5b18c690db616746c294390ef6459c49881d725a62fca498cc690db616746c294390ef6459c02a8bf31ad624c481a8ab28db716f46348537033251142ae93e703ae2fcc4378d850c4a1b6c60a469b89a235ea284d09900a906666828d8317e62d8c2848c69033247146bf419998d21a6c6c28bf32156066481a87a78f4e35aa34dc5bd0a6e19cc3128f710b3a42947a286470b2611ac056925c8a1334145f98d870b8e1a6c6bf860d29be16f46c291dd0fde1e0434585df1d7e14242f28d7c8d37077479287510e9e081c37585d123a63312039cd871b0a35fc039826523ba1e04345869b0b8e360a34dc8bf11760bbc3f785df02fe0ff4352830d0d360b5a7afcf931f220e147c74f41870a3d040848f5e99a3122c7c9479797fe474c668470583c2077c0164695852e189c15042c1901a0b022cbcfdd08c63d7a2c3c0b125290a0611f82810b0e15fc13a8596868b0e041a245518aa20e221a2c6950e0a1c2c189873d068a159c3cb46efa6f21bba86cd0fb16a9430633994aaa14b1674a22507980c601a41f844bb9f6e3ef425d8f6e993b439486c866721cd2e765ce87429913327426b8c88919716ec4654f538cea49c212dc25b22713d469ee944f205915ce29785729e6715f41b54f2f9e5e080c70584651ea93cbe7c784651ea530ce99f8f2f186604347a84f2f9e5e3cca82bd07920ad01c6038920a9d9b3c3c49e8ecca10b4b34906496992d2255a6b6d21906f650d46b64f5b9f8e3cf40848f5aa0fb3d2c7fa81091ed141ee0e5822aa0bf4ecc34b4ff18026495a7f6d14d1ef93e16313926a9e5b01447da4c29830630a2609c5f9182516d62da92fc9dc333a42e589a09cc7013c7314ed38cce3ada767c59d0c913b3620c85289d8f084408b4e6f859e0242732c1571d7d398e0dd91aa949f0b34a784261a2ba098236ed3e7005a07843fc430585921b741828c3b05c6293a29dc5bd0a76077c2b14b1d9d8e2c72599c6510d550c5e18b8b328887138c221428d851a1822715c4e9272d1c5e248932481871c5c0614e1b8c4e19c43244e11a432504c1bc832b098d375ea09943522f60fb26eac4df1c210ee69c885090e850a0e1dc82829b5b47f491e4dab8b7647ba6b7c34d06aa204a6b1c5cb1cdd0a0e22793310506131a68cce1b09ae398a5bbc1dd162122a66e0857b16ee4dfc2df808303ba22a49794ce58a62171c9af4cc78cde42947a14a4f80f602ba340c681170a137c5274c7d83ba03ba63dc1dd18bd2c660ee8b1891d315e44744c6f83ba25c2418c25105ba20c495a4c3b846208d40e28c7a986f0b2c1448a1d060a1c640a88230985f399426b8e1e98530ef446b4c138c06181ca264bd9867a30025dcc5c7299219aa5d6cc3b09ae30725d4c72b08b90dd677c837507e52e768df93348d9330ec3648c1c87230e449fa49fb9cca13646f34981947e137c58a477192f6135c4c0468189ae1dc22c0c58113f5030e34080c29707171c07745b599d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e203dc6832815019e0328afb00f6019457d80a100ce02f2050c62900ca2b1456a860d042e3e0429b8681104642d4004853b03be07d49f3917f0446482a03dcadf15ee00c457c4067a88e24e2032c68115aa194456286ab1545015e2dd86270c1619447a28f810a6e0d546b786090012050c61f40538c4a12aa027c6250c8d01363e389e51562036c5f8403588fa23ca002cebb0ca2194c00f83c70b7a001438c804d03be156410f922f0476492c1fa83ad228610848e58ef71d46509c73d8ebf080e00d4776877e809b001400f81390276196430085fd0bea17fc2de880b069e0d34a1382350ca61c64749804f00ce19441e394af00f60f9c0488eab1d5e0fe42ee8ebf02361f547538eb7063210040bc8cee800b196435d86590b7a08c42ac8651003e0f1c0268053225614040488ea3284e3a5c7558eb71dde001418a84011d7e3a4c38e85af0415014e026807b003e16f42ac922d07da469c050865122863bdc1d694271d2e3abc8e58e931d7e0fec0dd841710b23a7c153817702b90136032801f0b7a013403d805300ae19442ac83ed22860eb48d380a11dee509c74b8e9f1d5e472c74982a707f6395a050d21b1d7d015e2ac83ed00ae469c75f406582de3a2a02bc651048202fa029d12b0122509c74b8e8b1d563bbc0b68ebf000a16bc2018e631d2501362de8559245a007c09c813b0ca20f1c0548097015605ac02980291bc60f140c9923507da3bbc7518e971d063adc7558ebf076a01342048cee80a716f42ac922d03be007c32c86510e0a014c02b80a100ca0c2c0c9852915a902860b580ab012e02a42fe85ff22560ccc0488eab1d2e13dc0c992351dde1b6475f820926063a4a032c55900ae04e409d83ed075a0ca4032865115a901960548653078e141c2948191254e472c74f9443235a3abc74583fb293e444202bc311027204ec32883c7030a061c0c18091065237cc02b81af0a0e3a7c75b9443235a3abc20287032221015e0c3818501220eb40d091cb284e3a5c74f8eb7235a3abc153867919d5014e32c85bd0461007e30682cd0106007c344805310aa445c6d591fd015208749764053803e250c1668689018e014c8f4823280a7014c32a801f12860b3434480c700ca020c30690350e0a0d349c08aeb259a0adc7d4929880a7195400f8943059a1a240638065012618342fc85f710464bb402987f921fe18dc1a7834d005a08442d5883f231a007463082991f61014e976801f12860b3434480c700ca020c382834d27022bac0298fa92205014e00f8943059a1a2406380650e0a14e431b808327024bb404981250db619da00fc083059a16f430680a1003e00ac01480172702452c290865300a5007e0508083059a16f4306801f085e14848ce8de2803f020c2de83f101421e8483c80cb0826105420b83b7015a381c992819f0c1a0b34049801f206a15642a992ed23060c8c8b28ef1115a0bcc02b851f054220fc0df821521ad007e04185bd07e202843d0907901960edc1668705226628ac119801f02cd032e16685bd0c1a4964934851921de1c1411a40a1812645340658083059a1834050867710ae445c0f5921f1b2a00a4029c0e900a50286049914d019617ac29c80a0819746a405a84e68143085c0658093229a02841e245eb8b463df487e40cb8e0a40d2050c093229a1a74877409381060b3404980a1206a07840ef855915d64c9420585eb0346067405792ed041e187c0b380cb005203a2065c2cd0106024c81a81e103be02842ac8aeb264a102c2f5819d25da068c057820f0c3e059c0d3802d26ea032c46b461f92be4e0442e45eb95ea40d22e9c943277e1a22170c6531f5245d2050c093010616f41708c46812701a404980a10f5a139a170c539059a1b741708943018e1a22170d2ed033a068c04185390dba400c0f093e70b7a0b8405684e714920f12273d1a915d60d3c22042e18c1a460c7d582f910550abe6ab88c105c217ac67f8bb70592055c1578097015604940ce81db1cbe1a246ef843f084e139a157c2e1055e36e42e9442d8b7e10b4427914a89cf2edc2f58cff05c20494a3d82af1de6076c72f86970c0e328c73a8e772152437c1349087032249ec87984e71c99174e17085eb19fe397c2678e4d1f4e04b430388d685c317ac67f8653176e0abc65182cf05be0b8473a861d0c3e39a430685bd1ce6534c40087950d1622fc5828cc11cbe174c103884511763ca46cf48bb875a251448593c91bbd174e2f58cff0ca618345db85bd1982397c4a289d3015e174c4f18607057e04b445d45d3882a133c2e98e4c93c717ac67f8e2d1175242e21691a8917f242c5db461f9cea0abc651861d059e3114739880113c61e422f5ce17176e187c2de860d0592134472692850bd5187e73482af1ce6385c62288bf0c3e14c446187471e4922fe2238e38855f311470b82af0cea17ae26b8e5e855f39d451788bf19fe475c37582491c2e23041658a371c9a194471c82af088e17ac26e8ddf24e239a42988e72946f134470b4a2f946e385a485c2c9121526d632892709217136c26a8e5f250a393245fc8bf11832c1426f8e16917f0b740ed8e5f09b62c14a2f88bb899e393244ac61b0b8e4e122aec3d906ad0bd62ae82f5087921d64da8a2f184228ca405c60d0ac6195c30447e598fa4bec5bb47a78712010c3d38dad03d1) (ReplayFast.packedGroup 6 0x41ea11cc5f704710d0e29f83428af714dc85240bfa30e4674329865127c23a7c0148de3015a026c0c08091017e3afc9ff8ed288270ca4209921f0eed03ee30680fa8ae317fc84442398bde08e22a0c59d271507be328800127d9068e2ce81ef0a72068c8bc40058caa0012287c2c726ce2afc9b74503859603b227bd1dd0f021a2c2e582ef1f1a4e4426d84e6892312441dc8949003e2c9226bd0f90085124663284dd18cd04de1c48136877334245fc83b918da135c6cc883119960924021849116d1135e6cd86111ae22fe426b8ccb04fe27aa26bc3b909ae31b2277c54100e50ee61dc8d7117f2091c4f586ef00e50ee66b884ef1a120b3c26f8ab7145a0ee46cd44ef8f6605ac6c884ef059e076c68444ef9ae205ac6c88d09034e0b2c5fc8d9b22be1e448b38b1319964dac8b1869e89af366c30886310ef2440412887b309ae0b3c4008d9689cf05fc1fe911a89af3e9c49244919b3619d41648bf9052a35c44f580730c364de48338d968887194c9a391c888130bec4d18f791f4204340858f3709de3d52104c2030411101631f826c88030cec0ee934f053d0fee4c48b1f01be2e321fcc78b08b90f163af8d76876b05443ed43759dc6297a1a6c86f13650cce51e85c514710c5666490710842110a17ec997132a0ccc4d28997062a267c17e84df12a90cce02189970c1619c426891131336194488b8970809f1674027431581de264429889a712e21e7416481d720fe16fc1ac43118946010a182c91100850c0ea73882d26690bf600f897085f31b04789830a85e71a1c92042df809a26841b4899885ab35a40f142b790761fa2154c251123905167908f6f028a3cea14dd3f917650a0e637898284c339f47468e5b1d61019e2e385bf00cd035e8ef93d301ad08ee06e80db178908de5e38bcf09d62f22119c1652986046e059811a8447064ca684217898a3bea098c2c3041e0b7c15e40818c1a16eca6392b50ba20b740998131041e0204428834d050502062dd801706aa020441186dd247614dc2d540e58b761944306801f02ea330400e8251163613d2063c5c7121900f601e80c702aa0392105c1f11f3105b6166808302da08ca104c61322aa15c20fccca50b8a32a20ddc89b1f81068e2de8f45282e1cc40238efc81974a4480580ca83230e4c8bd4183a1b22d545ad85e1161d05ae2838042828701046274003907e000a08fc2b5245d046e1f494b52505045625883c481974f4c26440a1881a476a049c99d0d9101fe4fb8a1280f715648cf406d834e020c248948680cf14c404192f30842331a032c009023e045a021c0cb00da0bf402180650142019c049816b1c0501b6032806d0086517c0508067010616fc04982cb00f617cc2f692ed206a30ec52787190712067497f407b80ca01b4021945f0ca2028403380830b7e0b2c934814300f6180c30285f7206a44c45b992ec80f701940218067014216fc041806d059649a40a1936128be01ec04980cb00fe02b405583b7121607e41ba86290e4501fe032804300ce02842df808300da0b2c934814300fe045408d41438606293a08dd3610b7e0c14a2f8651033a0be46148c3711ad04562df82cb24d2194404184c50d12059c17c830323fe52f203fd36100ce0284032807f0bf2181c22890350142019c0328aeb0ca2046c431407f898e45dc281406d80da010c03280a100ce024c06582fd06a2380a036c04300ca02840338093019601b48398351185d01b69b080cb008601fc1a88c890c3a34640c8814305a201b40c1811522321be43cc880080db032c036419181960194096806d0307032c644936100ca0284033808300860b2c34490a702ce036476a8183030e4bb481a8207041e075c0a18bad04c20aa20c3c87b0fae46a203fc04300ca0284033809301960b2c99b8c850c2228a4317877b0ef21bd4880807f030e04b434480a100ca019c35e812d00860b2c0d18ed50306138c8af82cf057a0a6c107887a830f33dc6714183808601940ce81a30ca2028403385bf0196132426585f1222a0edc25482f9060602bc287823725d901fe154820725d9019e62f80650196282403f91dd0ef244043c0868b0c2205d4033877104fe2e1453b81798b8e4a5c9ce40cb8196028402186730c1601941658cfd0ca23bc45d3885700ce29dc62f824918f64c9a065c0650142010c59980931152380a050c043274a028463a8dc10ca2019416581790ce64b3c16a80cb1ba102866e0865100ca0b2c0bc8673259e0b546e8883101424ccc6034179a77205e43bd916703060284603819923a5060e6e0806528be0d4463a82d500aa075c4378c0682f34ee431886350c2a251c5fb84d91bd505b60b3820722ad05aea23857a8287339c26b8cf880ff2e3426b8baa80872d4c2c080651a524d842df801f059a40d44b08389028600b4a60807f0086049c05a81b08287019469490350237071497640cba38a301a05ec1df03c23e72050c0a119c23352050c4d716f101ee81a873725d9019e59e84d716850196033807b017a06e40328afa80f72a8c562807b15f62b5432886ab0d0101ee56285bb15be019c54080a115aa2be4065893910de47740eb877b0ac61d6c301853700f62bda065cad5158a2b7c0338a8101960b4454982cf069a0d5442886808197019c5408adf0c3a02844008af88143019c54087930efa)) (q (ReplayFast.packedGroup 6 0x4b0c3734393813e0bcc816409f83f212cc22682f30ce6447c4399161091a168c1c9863709e6027c3a1879122ce475c62882c308fe13a60ab81ba813f138c274809f193513ce8b08673096607e4246911f0b4618dc22683350a5e4cd43a487c51f7512360fc844d066a12cc02184f3173a123450344f3a2c219cc32582f309661134439917b0086124402580e709e61ac44768b2a89e745240808a15135d07e62598673223e13cc2d1916110e60bcc29c81f889e7010c179804b0baa039c82a41f98ce6447c8b08c9509e6150c2d184910b6212cc3399161192a447c2d1854309220da443981f889e7458465084b305e60f42226d16109e611340b58c9f00962a122d8c47d191507e685e836b03f24342226c4f309660bcc339864b0bee21cc88f91610c3e150c2d184910caa11341b485b10cc60b2c2b1923322f20de482946558ce6187c279864b22c217d433992d11655187e27991610caa187c598465589e612cc179867322c21954929861f28611956164943129ad18de64681dd16560b24929461f8ce6192c2fa91610d56010c02583aa8b6319cc32585f522c2010c0258f53075511368b086730c9613cc2598581089a16c42f8c5f525a116c664d804b150511361bf844c89e712cc1798673223e21cc8b084f30aa7168c29cc24703e23e6423f82c91ea2214c5d745359f363e8227bc37906f600ac93744f38ce6192c2fb911f22c221cc25981f10b4e3e644d1835b143a158a259c043009619cc325887309662b2426f86b114a512ce439804b0ce6192c56486b117110bce179887303a22682246c4e3084249fa23fc9a3060d0bce021804b05e619cc32585f510e6458430581f11f32268c50e85e511f5115e06e82fc889b21cc3399209223d0bce8b081d105e6113407080df12ad11360e882f322c229ec06d89b085e745845e284df22c2296c0e8c04b008506267b28ff308da3f72097cdf509ba36fa01dc04308f200ec316870114d618442e38315211d00ee01d812f02672b84834412f80761234133403b93ce04bc30a847f008600ec7918e1d0c621dec0998e13288e29d2099c75b179a3e041d692ef160d00ee097847f0086194401d818903a22af42e382f323ba04cc3f78781159211843ab85330d7d0bce00e94851bf504ce29b860d0c521fbc27192df0266009c00982550011074623f818906fe074417988ef15ae23ac27342f386fe3e044788ad90dee139a0e8c5cf0a6618548ee87ef0f021184990418986fe383c7bf88f711f22b6c1e38f8109ee385201dc12f132647743c0868b0ef61d6c3a4861508fe0dfc258910d0fce00ec2e384b2825f0dfc09790db0312074457384df1be1074622b8ad111ca2384273418995d2137c6fa412f88f2010c097818924f24b8c2de8dfa831310cc2dd8f81089904ce0c481330a6e49e2097c04308f20d3c22c8f7f1e4615642a985c7025e04cc3fb84e1119d04ce4448dfa825f0d3c22c85590ab611440e88133025e1fbc27187a305e63f24292927f122913c60a5920a884723ec04a414b812a04240a543b58fce03ba1d9c53912c10c7e12387892059092e1da81511229065e312890082bb010c05ec9cb001602f448889c5136e21c44d481f102ba168c4e185ef01e5057600580bd136e21c44d48911138a128c338860b0c8e17d417e824710a625cca4189c2817b002c338860b0cb2187c05e85bb0be201ac4db40bd85fa19644e1846b0017272400586371385002e32a877922021dec3ad89bf139627243d8800b138e171c9ce85b70b6613c4279938680170eb4005865512e605744e385bd0c1a1de4880877b0eb626fc4e589c90f6e4e7444a93b709c627044e284c725ae17e43038451017905764e482fd075a19543bc91010ef626fc4e586110f62271c9ce88950b62138c27884f313820574263824b1659002e32a877922021e04345877b0eb626fc4e489cb0f6a1ec40bc89c7273a2744211889509e61a941d886df032e14d41d9800b063e47c49f445358f6a19543c0868b02f2271c21189cb0ef244044e489bf273a13cc3d886a50dbe171c3bd875b0b6616dc29a91f08cb326ec26e89bc8cab272c8ee89c88c6f511c17e461f938213444de446b8be60774305867129d2150c20b81dd136e4b6c4ee44178b7e465459985fd1d763a3c2d389610c26187c0488de3228602b420b846b235d187e08c8f830ed62b0a309c2951d3517ce63781790be6153419e897a8be731bc0bc874f0e921bac3b391d312e6262c2f985c7130d17ce338860b25c225e43e0895309be25ea2b9c7470e8215ca2f8c9bd09be256214fd447077105e60bc89ee8347068ca0b417992ee05e44e6867305920a7c2f985f1052a537c0ab8f05259d17c62f885f38b8e27ca2f8c5f10be627ca2f8c9ad139a0a7c0bc87930e964f742f889ec8be726b44e6829f0b7a05e42f694dd137117c60d1857a853f0bf40bc83b91e4a07743a786eb23a626e4418829f135917be0ee82fc82f317bc4f889f323ba171c3c0877905de1a2c88082cf02f227a40ed89cc8bdf27c43e187bf12ba27cc273d1dd0b8e1e0426d82ef0fde138434584e70bbd17b61688e4286c31d240ee83608bd74bf41bf833b067a1e6c56080db18010a462d182908bc317dc9cf45818852186c71545718be215c21dac18107690b8632882e085232444148453f86b6) (ReplayFast.packedGroup 6 0x38bc06d81dd205e411c1348b970a7e4112079d161006a01fc0388037091a02340798ae5184e38bc06d81dd026903ce04580f30416300a079d161006a01fc0388037091a0234079842701b64cac57140f3826a08dc0ee853f191a07c4820904f021640c2046d1cf2522477c08086c1004e004c01481fd11463dac5478a6714fa2b945718ae903e207741689096806f023403f80370b46039c47d8f4a811b19cc01b85a30be2191a045c0370ce6022c2d185e10c8d022e8b0808b03ca01fc3b781d701e611fa045d16100e2022c246808d23be1b0418a408da2c201c40a5808b8a7e2e5c07b8b1680e300dc03f867322c2022c0388ef303fa0d6c0ff80150132021c37e80848117168c32394550bee4e7c04585bd288a1fec5ea929480e301fc8b0807103ae1dbc0f2838912c200fc0f48101038e072404685870965023601a9161020201fc3058b3308a6123483e863b01e639fc304407180fe01c4046814b80fe458407384f105fa26cc4b18a19142e280c0f881dd01c24112046c03522c2473c08091cd002600a404b80ab010a378c355407180fe19cc8b0807102020be400982c9011901c603f916102962fec038848c829700dc03f9161064e482c0a5848c896730cc246c2fd136628649958a16864f06cc193447f9cfe1aaa226c0951de607f40ff853f0d7600545b344439de60d9c4d1926488130b4406040f3934208ec97e81f101e633a21b2c0b3007e4654042423b8dc608ec53d80df14b50cce7af804c862b0c54a2b431f96162c341688b20854f155c2d341b598663dac4b44135a07e412c085902e81db25bc4ab4037806e0bf48b089b301da40b437387570666287c7048a1a81db00dc03f8998806f0ccc03f9161063e109c0f880d900e600d48b08409021a3bcc1b381fd06b607fc27b9265004e00ac0da8099015202b409a81011bc630cc7ad9443060203b41538fdd1eca3ebc7c98f7306ca02ec02f80370d0a1dd2153c0d900e6042479c8f411e9e3d8c15394b5167d04367d0810d02123de43608f54884f2f1c06d8a7c863f0ccc01a9161063e2f1c0f8840907863cdc79e8ef306ce30b49328ffe878701fc073431f80e60ccc03f803522c2039c7a3849718fe18840f88409063e3cdc77983670baa49941688cdc872719cc96793dd1c610cce03f8c2714322b9406d807301ce37bc24b8f46862b482c0868094832f3e5c2ee8f90813f069c424407f813e19cc03f8315032e309a18ac07f013e0ccc1c985a30b4238bc0ee8e3b062a36ec0338e36862b45846478e3b0c3a0c521c9c333013e19cc30586470bea183c31291171b760e4c71781dd062b38dc71d918f27b20c542138e28872722b40214333813e19cc19986470c4a2e5a199c07f013e16845cb42f59b7613746f7407f80fe010a11bc1dd172901fe165916100fe3fa487c407f80fe069c664867322c20b2c06b85bf0b760fa49f9900301d2005491481e500e225f203fc2cb0ce6458403f8043034e41c466482e521f208cc21e90c101970264111409f8c16159c0658073013e08dc2d3801f0b7a01fc6608042846f0b2c33991610c16191c2fa9117037e10ec0d387ad05ca0bd20dfc1bf22f6496a04fc0cb0ace0b2c339916112fa027c2fc85ff27a6191c2d38237034e43e40aa855700e108de04f85ff059619cc06585670bf2191c2d3927100e608dc4be409f8196458401a809f12fa0ccc03985670c162cac5c081f1092e037c7599061209e18ec4944333819601cc8b08035013e25f42b382cb0ce60364595824703e210249a081dd172a0ccc9388eb3092e2e02199c1db00e608de5ba8425172610ec24e8fea82ab268ca5541058b960cca065c09f22c208dc06585a301ed032e11b867322c2191c2fd897d01962e6c59580c1059e0b4459f8fa3024a04140a8815512110cfe0d3804281ef2cac9958b948197458411b856701960bcc07b933a819745844be80cb0d8241f207bd40f01ee3fea065c0cb02c10c0e8a0822f260a462c6af855e85e7497c8f44271846a18ac115426fa75e09ba11bc2370b4609c42e58619062a010a138c09f22c20bca11bc09f0ace458411b85bd02ae09c4179cc951c6a38f429783df105a4f72138c5cb1ff508de33986470bea140a07bcb9b0b9e2e6203fc2cb006a4584328800103de3acc1e180d705f63aac8f0807e81974a44619409f813e30b433986470bf645845e381f10ace172c06082cf05a22f5c9328fa31f4e3bcc09290af242a41c427290ac813f00d48b08bc703e2159c04f8ef306ce268c61692651ffe03da04fd161178e07c42b3809f0b463094065865308863bd45eb82d11859032e58b86730c16445c60180cb0b9630b2105c4dd1821032e8b08bc706060cfc608409f8b4e01cc74985030aaa14d4a1a8f9e806b027c2598673223e45841058bc7179e09c45e585a31786032c3a187930e6600d45e240cb813e45845e384b317860da443982371c22032c2cb4271813e082c0219161179e12cc2e586730c96183c30586d10fa22c2c11b866b05924a141678a1c841712cc179887322c219cc105847f03fa3cec1658c1883f30e248f4409f813e12cc179867310e6447c8b08553072619cc439844d22f6027c12381f909660bcc325860f205a1b9c370868b0dda4e4421091c304e205e21c9c873089a45ec25981f90b9601cc8e184210726))) (q (q (ReplayFast.packedGroup 6 0x234024852b05ca149c210843909c6021c04a807f03ae07941c492c105924eb418582cf0326206490b87a723d251d42da8c33088a0bf40ae8249013e21d203fc09500fe19cc024803722c2023448880e3010a163a04fd2c9264e28d2042c67322c2027c04240e38ce601242958439122200048b080e302aa51840fe40e380fe19cc01b9161011a163a04fc155183207f204ac6730092149c27e94850b46021c295843922c200d404689110002182c11792b9012a497c8f4855b18664fcca6e82f702ba3f2c0a480ec812b000433980490a5610e429384fd290a168c0438911045e4ae432385f722c2023404a830301cd02560008c3327e61fca043c07f010e168c1a583a6810f19cc01b9161011a01fc488802b03fa25842c740858ce6149c271852b084245840468c3327e600dc8b08085026a4122042c2fd03ba21d203fc673009214ac21c852709fa458401a89110002182c0718085014201fc4b0933a80ff19cc024852b284a038c29384fd290a45e42b04049922200d433991610c160c0402485a30c8e17d4967807f01c602148bc933a80ff19cc01a80490002069c18085a30c8e17d496785f905f6458401b808d12220ea428b847304d23ddc26381570b4600047fd8cbb0cce372a024c1a9034e00d418091610ce600dc0468911000201240e3807f21f207f400a80870a7e170203fd161006e19cc04680490b1e01fc0f24049806a027c02482fd034e0bec488803722c2182c1b19413012202140718961012a08ec4d092fd0c4607c40ee85731255038e488867301c5027e0d391610ce600dc0468911036630643b781fd0b1e4cec07b870d24fd012601a82fb22c219cc04689110c160124a098091010a027c071c0f706fa10c493f409f92c213c2042c1ff015a240a024c1a9034e45843398037011a24440008049252a021c0ea858e809324448b080490a7e19cc01b808d0b1e01fe3399161006a0c0417d826f034200dc0468911000225841af81c7074646543e9822102ae090a024c1a722c219cc01b808d03ca01240e788fb2091012647d807f09022c52000c09f22c219cc01a80370086023402482fd18660c04000804f052216ec9388dd7038d000604f803500920bf48b08673006e010c0468c3305f63d6c00081b509e202144888443063d0216071808519a22f0a04fc0e722c219cc01b8043011a00040da804905fa0b2c04f81a723ea243c7a980e3a86202167748b108003010c59985bf059200dc339916121f202340004049806e19cc8b08043011a012459986ab0003021421981c7021600048f94085806a19cc93f852b28e6141417d8415012101268b08673006e010c04681b5010a038c0248911120e212421981a9039e0434a099221002e0d2445e410d81ce043482440498392038c0428043036a45843398035006e0234305820b038e08a4293935505f60c040d0871f07ca0f6c2c781cb01ce012424787a304d2043482481dd053613ac5cf426981ce23ec81c42298086082c0e480e3010a06d48b08673006e023478080e7039e30cc82485f325f9082e0e480e3010a010c0da91610ce600dc04680e7039e0ccc82441cf83ba05f426f8b868393038c02186731df2072493f852b083247cc0d49145135507260718085008606d48b08673011a50d48cc86250366191c78684f10be6259a071c04322c2182c04f8cc901c61664000914119820fa49f940e38ce6458401b8043011a06d4042809f034e41c4664860b0842138c0e38cc107d24fcc071890f0be621d2042d1610ce600dc021808d0c16013c14885bb1bae071c6608084811b1b040464085806a010c0da80e70b7619cc4a0863b052200dc0278dd722c2182c0e38f5326aa0c042c7852b1866503c0fe8367125210dc00a8027039e03ec2608085167605e481485d5292a171c78d8ffc836b00dc33991610c16079492f804f052216ec0808dd7038e33040da41c79d663a0c2328ea6836b00d477591610202071c2ac85bb29ba0a44339804f1bae0d6c3058f5326aa0c04a0d852b18660d940bc81b50a69071e14885bb0ce6013c6eb860b0c8e17d40798cc102973f847a5907d05bd04d667494371341043697e823b238a4792085ceb71d66118c74140f7883248842d0877281c7038c14140f381ce47a492f8389000a445a071d4311dd22d82046d00b0a4d022e11480e280ff079481b904b00e303d4a18403780e2022c1e180370ce61894323859d00fe02340f281dd11f63cd2046c0710116077401b86730c4a191c2ce85a1011a458403f80370ce6189432380710116168403980f30a6247149628427136503ce64884011b790236339860b29d2105a045c3c300e200dc33986250c8e167403f8a1715c6036c33986250c8e167450b85a100e63d1c24b8dec80e301fc0738071006e19cc31286470b4201cc60890f11e8d01c603f8a6701ee0bf201bc08b22c201fc01b807103ae02340f8835b01e6043401b9161091903ce045916100fe00dc03881d7011a07c41ad876f1e6d02365e389b3084e535c646408b81160bd2038c07f01ce458401a807f006e1234079830100e2299c04680f781ba3042046c44d162d01c68b0803500fe01c401b808d091a03cc17d80f70602042c5718c8d01b607c481986e70eae2e5429f8ec50725042e085932b14f9042e29780db258903de5728c27191e) (ReplayFast.packedGroup 6 0x16f40eb8f45066a0fe20a5c135027a16741bf8931212104f67258a27024e30d40ee854b1c0104360868e4a826b04d47258e4f06fe169c09e8c99265630d209acd4b026a00043228e4f02ae394c2e28fc082930b1c87c4135826a326409ed0eb1a9504d67278135027716f45d2413583e209946118fa482234de435b8110824f380423e8e24821b3804076c0ed1caa042ea238c3481db30d407681dd0216010c22d891129ae393a076cd8f067a03b40eb8ba5057240d46e540ed8c163cfc076410b8c164ed4076ccf500860ae484886710f81039619483310b35032e4658054810334ac69986d11a59017e6fc808119be092402f40819bf20204a238dfe8103020464088311a4d02066fc824700bf07749938dfc80bb010c02e808100be40d44c4408193be032c07280d9010229cc05bc08327e502060eb82fd016e1d3c375806101ca29cc4ff80e501b2277c0d39163010103960eb82fd01ca4bdc05b40e593be032c50780e509be25b2072c2c9034e174a05bc0b7146228ec0eb89ff05d6283a065c1e5016f277c4c482c90b7a02dc0028f52816f18344ef867524d23832040c4d3144901868e9815c80bb01744ff405f92da137c507405d89ba283a02dc2750c7d016602d80590c62016c30886151231016608680590ef6020402f805b06a224dc040805d290a010a02fc2c900b60d443ad806100be16dc49f80b70cea24d426c88df003e136c40340b780ba4b3a040c05b06a21dec37a88291022020402a880f103e15b426f84d1102a1f74072882481031dec8b381d725a6203a02cc77b0eb6043402c9267016e0204a2f80ca81031dec02c875b24ce1bd404040b7821a016405b944700b5020609d80ee80bb03b408540598ef6049c02c877b024e03ba02cc77b026a183439c894d027a0b0c256882f00b224bc942805c80b3016c316805909b2133c46c8081123d04f637a813b8ada220a093c6f5024e217c2b6888705ba241426f84d1100e13d44914135926e24fc093c05b00c2017c3c791dc821b018402f810d0ef61d6c45785b7114d043602d86310c2a225a064c03b0c69017602e8061123e12f4489405b80b603243f584df1125016e02d80c91155016e02d804281ef194c30482bb259a035422940cb91f2134448f405b8192018402f80cb059a03b487c805b044a3eb416680ed21f208943058671222e03dc9e7810d02a2049a07bc0ed059a43e411280f70986049e02e805f1ed903de33880ed0c16445c0868151026a03da086c6710a4e14a4251942880b7182c33880ed222e22b402d805f021a1c1c23d91b12022049c2619017077a40042368896824f11ec8d890110ce2016c02f93cf26fa4f3480790150a460e04251846911650436086805b00c23c9a086c2cd01da43e4110805d00b604340b29007024e1c641019008826b4f34906844f0991049e0d2819f01da19c4107887b10d203da086c0ed0c1619c488b810d025a4f3c9e680f781ee148a086c10d024e13142619273077a182c33880ed222e406c38c88ad026a492407bc4a301ed04d68d8805b27420efc19891af0dee04d409d813d0612401209ec05b08c611b48119021204e407c2518cbb042a199c19e893e8277233426e88e4826b4034815856b204904367d49165220503b6030805b00be194c328813b01da3b040868ec281db04ec8fe86510ca6020c8c380ed023e087404880ad078103b609d813d00c2017c76b8eff0a1a4ffc78140cb8ce2018402d805f019604ec8c48ec11dfe461c89593ff0a51032e06480ca81c7013c5aa40cb81c60b1c40f884101961ef2071d0f90716038c40f87a90197037c065881481c719c4305881f09ba223493887c111410326021867501c6182c00084a301da04d440f880f0f52037c26880cb102a137440d87c1019104d6030805f01ee194c328813b1d2e3aac086d16505c103de30588ad222e03dc45c88f911de2324933833b230903de030805f09ba22cc46a8d9d11b103b607180ed0216043435584dd01ed043626f87dc821704e409d40f789be1fc2076c0e310961f2440f87f501b6032c43e865309c21aac46440c98596069c07b80ed1102032448d40ed834e0b2c33a927101d903de02f813b23123a5a076c87901922342071c8ff01c6137c40240e39296216c07182cf00c2017c076893b24ce1d8437c856d110a0b744a888770c3a2112076c833008619d40f5801f1242134c46d40e383b6010a065c6e50ad902de3f084df1095027e2a1862d0305025617181bc810f480c11a4085805a2034a254049a11605e201bd1f7061d00d60e18c3c8003010c02480010ce600d40d38cc905ca00dc23893f2806f012401a8673034e0b948b08037011a0b2c66490710002182c8a08599038e330421e823301960c2a01ac0490002458401a91cd0d82402c04b80ab087a149201ac049000200dc3399161006a013c1ab87f3010a013411d85eb091622da042c00100921fcc07383cd010a00da01ac049006a4864a1a927e806b000401a8ac8810b122c7a3403580021fcc01b8035009202140e380e70c1630cc1808521010e0a9c0a5408781ce01240428c33035200048b084f1247e07fa042c0e70092000401b9161010a4afc0fe808702f206fc1b485a9016d021e00084f10b5241f2042c04900022fac1e6407f90320aea024c911000200dc33991610c16)) (q (ReplayFast.packedGroup 6 0xa8408640f9894a465a065c05523f218a429b81e300ca5204306825103be00241628e0504da18a412880090ca6182415a81672282416a024c6290a6e019412894810c1a194c0f1805503be002406192370b7a182416280c90f021a2c31685d1057e43747ab80d5059e47541188227221e03e433b8049021a09e4065410d8d22057c7f240cba20a166c2e192e11a450126167862900924414105404984f20a1c024406581921dec05280cb021a051c2dd853722ce474c0eb85630086085400f8bbf0196043400f80a501921dec0a385bb0a6e459c8e981d70ac6010c10a881701921dec05280cb021a051c2dd853722ce474c0eb85630086019410ad16723ae036437a82cb1ea64fcc0d383e11cde24b2032c0cb021a007c032865116a1019608685bb0a6e0294064877b22ce051c8e981d70ac635bc06580c3003e0d54306862900ca2d420a3c10d0b76032c00f860d00862d043288cc1166d043608680a501921dec8b3805503ae474c669862d04c6037c005410d814a03243bd916700aa075c8e985370c1a18a426e84d304ba21fc66f82450ca2182422784510e0a2cf2065c0a501921dec8b380cb00aa075c8e9828f09ba4a02065c0a50196043410a814684530014a4241478b7614dc0eb85631ade0d5430680430452051c52580050bca2a72114c0430b761834a378651167a1794658414789aa18a4064877b0dea459c8eb814701b60ab410381170012281210ac1d71bee2082086c4df021a202410a410d814a03243bd9167021a475c2dd87810d160854401869320f108560868215045219440028a4c845316ec29b80cb03ae158c6b7804306aa030c3069485149a18a40324215814a03243bd91671dc6475a086c4d109be2a4432880431486521454340cb814a03243bd916723a618a429b80cb03c60974122860d021a077c13182b7001251ba086c0cb0a6e078c05280c90ef6459c8e9860d28de03243bd916723a618a43ad825d04c6179c12282b70012045c37d820727d22a5a065c0a501921dec8b391d304ba098c12280cb28de0adc2dd85370ac60d54061860d0c52194403240cb814a03243bd916723a6030c131825d0bce24c42dd87810d161d6c2ac86fb152e4b542e38421278e16ca061c10d0a6e032c061859f1f02029431482150ca60944949821d22f2497c22982290eda04b46414229814a043429b80cb018618a47c0859f042a08741638c82843b094416e82c308090856064877b22ce075c8e9821d211a085210ed1d319621374657421581921dec8b381d723a618b492f825d23d2002c2f1935703ae18b48e9800b04c61bcc0218a8d0596069c64983bd1211043601d859f01863aec31682a11fea521425440a58086043416782150b3e029410e810d042a167c05282cf0452007c07788c514e908a608682cf042a167c05280ef118a2c8210ac10d0a6e18a43168509042a029411483b3271e09e425590ce8453043410a80a5059e087607788c50739085608682cf0a6e18a47c080c304f2164c2e182ef0739082e8488f2311ce0022086c10d071e082c086935a84170434328948521d90436086820b003e14dc0f1860d0c52087485a82150011087642684df0fc5085632894850c5218b40fa82a10515082e08686510b76183458a84df147e3304587410d81921de48808a65003e0434077939d03b62d442758b4e821b043460f41e383c2208c02a410d89a204320ead29f23c5073e0d387168243069c1658cc102c647f409041c997fe0b445e9405980b2139a0e3c059236906f602c8702836b016435941b380b20ec20a6c0590bb5051602c86a48187167c7df40b98c5214dc12886530c1a5132037c5ad00de16b40d981b500aa16ec2b283350172018c03483f10842030c25084950f95030e31a87810e260e3205cc5ad036a01542b283550af21e1432982510c52519430481f5005a002406a828d22a20ba4167805506aa16ec0fb81f504a200ec287936f0c6a19743bd87790eb6440402181d30172030c1b9852881732c240a283ad14aa4e0c52c406f8a8616140fa94650c520944329925f258e02e4a5381e31e7600bc01f8f211f663ed4189845b07ae05340378346836b18a41f58b5a836718a41f58b48835318a49f78c2b0b210686505833b17b10556322869082a309ac7ee414b892e152a09ec38d06c21c4209bc1371bf104ee318877b22ce474ca36413789be2bb209ac1372569049e0938af080db1cbc0368adc824f137c6ff410b86220002076c1271caa04d40858d8f1c0203b472585a300860e848484135824e395408583111b1d043608681271caa189c0858d8f0b464c5c0214127986a2e94a238e4b1c0204ec848410b826a3954093810b1c95049e09a8e55024e18d43bd9167029604f40eb92d3186904f609a8e55027a01520a5c14b15e6137c700414b826a39540a58055003e2e920a5cc350296393c64c81351caa049c31a877b22ce075c8e98cf51a9617443968e528297326461a8a270c5204d472a81270c6a1e0436b877b22ce052c0eb91d3040a33d40f68d4b05ba0b0c136414b826a395409386350ef60dfc02a85651c020cd406f868d2646126a09ecba51c0204ee00f84df15e504d609e813b06fe05440a5813d026a537c0d14151826a04f42ce8fbe829704d409e8c35144e049c700829701be3894223814b0af6) (q (ReplayFast.packedGroup 6 0x39c02685cb0ace06f40ab823320ca191482c42338b96159c0ab86c720c5030e06181bc841b08cc1068b48846716fc1068d01041a06f426e80a4841b083411985bf1aca13746ba423396da0836135820d0b8e2ffc5b885bd04850836135820d04da4ccc5ff8b11178616fc127823284db05e4135820d0cc6196c32b83b909224b3c5b885ed05a21e4c37884ee84d709ac13686630cb6195c9678b7084db09ac10683b917fe4714639426b84d60ee4331865b0cae4b3c588826b077216ec331865b0cae4b3c1068491037a09b48b38b3916be4b4c27081d7148e2d846c4916316c909b6106826b092218741dc85bb0cc6196c32b92cf0b8e1e443358b39059e0c2c6c487cc84d7171c106826b178607749ec91c7164a16fc1e58c6484d709ac2df91c5162109ae119824717de13745f842338c3a47145f7826b0466138c1fb83c9299509ae2e381a1251108ce5f783ad075e2fd4263844503422192106c20d0b7a0ee40de85bf10620a541e6804b10d60aac999879e841b2dc40de90eb052a196c11983710b761554106815716be42ec1eb83cf07a6407486294a9219508ce5b881bd052a198c32d83b916ee01cc18382cf0c364fec5b641bd846606f41dc80c90ef61d243ad826b076a2ffc077861125f22fc40d084df14c242543f2426b84660a7c0dec1bd0466010c135826d1a2203243bd916704de075c02a801f16e109be0d3867504c61e5c06c938922c64242136c1bd0466010c13591dd0ef6459c136805503ae47ec131825d01b2179c13786750596069c9948163199a04b472c426fa3ba1e04345877b0eb634342e392d50b660f2c680426d837a08cc021860d0b76007c5a486750596069c03593291b1613446ba41bd8466010c362886723ba1e0434585070b8e0bbc3f792d507fa09b43f681bd0e424a1c215426d80b2137c45a426b908603bc1358a6100b22ffa135cb110c1a16f4166801f1b9e4a145ee42698b8e094a119c2331a1d094e3ae879325ca5312119c3c500862ff41198ccf0cea368c5b7824303d608a46c684d31acd090e1249309077108ce3aa8c710466369c30e82cf0ca619d45fe8b6f1ad20ee40ee93fb1b4508ce93e8755053908be20a869c844f12ac1294011802210cc83c415582aa03aa10ec2cb095e50b2105c4110b19082603285aa83c7449453180dd1801073e7a68f3d0cce3d22086c653021905ae36681f2800b34e471b8c2702d619cc0e781dd172e38bc16492cf0ca200146e241cf83c6309c71d825d264e1b9c717868b041238a46f784df09ba4b545728dbb172e10840e7420982d619cc26d84d9099e2b946dd8e23059626d20f1cc2702d6091c1248c8f106233b20b5cc2702d638bc0ee82af02d638bc064877b0e92078a0b5cb97059205ac714860d0b7a4a14711822909a636ea0f1c7e71c6d077e3ad8dc52736424205cd10d0a621262040c0b9014a34c45a680811a5a077c0248d2a83bf2f8405294471a6102960408d2d060a029402141458c82190c7fa40a5828a182c5a68671014a53a464140a5814a34ac33881451a66340c3058b4d10aa34bc6728d12828b2f8465882490086029469581dd264e34ba052cb4d010234b42ce8ebb03bd020604085cb1a6502060408d2b014a34c45a6856702ae05120efcbe1115a039c0a3cee31e9505165f080431d7e22b40738ee31e9903ee2ef80f787fa0512052cd33006234ba040cd330a86159c07b80a5010103de30c85cb0fa24aca052c5cb014a177c07d8766814b0ff40bf80b90c32172c132888f028a0c3416b80f70dce029457e875301f71d249098be0814b080c05240f78c32172c297874d0eae3c7a05cc0b91a0603dc696806f1a62182c0a38d2b0a5e010c33880fb1a66172c9af8d1329d22d320a3c0f71a5a31540f881471a2603dc69680b91a0634cc1cc87690e96315431085cb0aea34920a3cb4d0b7601bc698800501f6043616284d681f703dc6968d3318aa1024658406f98aa2f8412380b901ee34b4316806e81ef03dc00e8d3081ef010c699867101ee34ac3058d2f18aa187405c8d030a62171c9af8d13169a16fca74917d131d03e630386ca81ef010c065c59d0c4a426a061c671008502e600e8d310172168c6998c551a4a188c061804312224c5c69685fb0bee03049cf82cf22fa032c3ca866909d6349c7d38c8281971d5c9ee8d2e818734cc2e38d2e817334ac05c88a51a6102e605c83051a5902e66958c5526562f82052d1d317c101be4298d2b0ace34c42d592dd0ef6459c12e81d70a1214b469785c50411019602480b9018624c43148065014a18b4150806e817301243148065014a0d4a037c62d00de02e2052c21d07d50126314853703c60194a40860d04a2029400482c50b7a00ec3298049003e010c7a980f9057203dc16780cb026503dea4082c50ca6094430480f70d2e437415480d523f2529c1f940f9803e0944329860d0c1203ec06a8699059e04cc15c80cb8f1a0bbc27580cb09be2a82065c5c71bf902960ef8ec6809318a429b806504a252040f1860d0186029402a81d703be00240248207019603243bd875b22ce09742f3909127d23962065c6290a6e078c032860d04a201540ef8653018648dc2de86090c5a032c95a80d523aa531c07c40cb8c5214dc0f180650c1a094432980c3246e16f43049277058a18b4065858501f2) (ReplayFast.packedGroup 6 0x3da05cc11d1a8603c40768611026603243c0868b0ef61d6c09b81390172301209cc13301dd04de07880ed0c2204cc09480c90ef61d6c3a4805f212a03ba099c11d01e20074064877d00be04a416680ed0c2204cc09acd431a8e32d42e3825104a504ce07880ed0c22047402f812901921e04345877b0eb61bd48b391d323ae075c06c8d431a8e05b405c8d16825304745a8412597ca0476078811d06a203b4308805f024a0134099813501de04a40ee91690ba24ab406c820f066a0cec3c38dc6826b03243bd87490fce019c0cc4129825203ba092c0f1023a0494099c0c90ef61d2458c87e717410496092813501e20474064877b0e9203b47928129a8a233ca092c0f1023a0d44064877b0eb603b402f94810ba20b7495a82070422083c0948125298a10b46e381db09b2390208ec11d01e203b4099805f0596010c33a81a726522e82099c0f101da017c00f805503ae04d48fd8132826b03c407691dd0ef24404308805f01de20044a78042826703c407685bd00be010c01782cb0cea069c660932928d5047607880ed00be0b2c08e8675034e4ca4723411d823a33c402f81751c7e03c407686110c621e043bc868b220203c4308805f1c8e1ff440092d5273a370c093c2cf0842138c191411d98622e7c07680f100be47748f591fb0ef603640eb86f502da4202078c72f00be03c4724801f174503c6076805f01e22e8a07ec2c7033a434a078c0671ca10336212804c80df0cf4026405f93c22934021867500de01cc02f80f080e700bca74405f80be01bc0218675256a0944164807315ba03243bc91010ef6459c22c81d70d42098c0c0813512d601240ef406f808601bc11480cd01e329a42708c04819b01cc56e8043045211640eb80ed0c2204ea037c137005e010c0398add01921e04345877b0e9203b403785bf06ba17940778aef19e604e408e8e8680e7017c14a826701ce124c79d405f80be049c52680cd008608a403940cd837204da060c1dd0a95017e000810b009a11e453281330182017c53f826701be111c60b86e90eb21cac46340c1805e010c0768a6501822b4c6408a05048e40cc37086ed09c2086c6d48cdf0b76531a060c02f01da29943398a7f00e6099c60b82470b761b8489e86ed043651ba049c58101d901ce16c8da909c22b4a037c4590f5640f2028c265037234dc5528be7108e01ba01cc067042500ce1c3804c805f00bc0a4803900661834330860b0cbe01440f282311d5a3a4474c8e951d7216b41bf85670c160a7413281f30da61c3c2ee8ebd0afa01ca017c033012647e40e29255008e00bc0a4860b1d5a39e475085dd24860f5475c8ebd068a15f4752409380720142039cea528461cf4a2d405181e23a3201cc60d0c1600e42d28eb8807300cc75c8ead0afe177475e4033818200cc1cf8eb8806703f474680f1018203f474680330c1a1984305865f00a210cc74c803904f208b4049829880a303f474680731d6100ce0198eb9073e5192019c0fd1d1a00cc1bf81790292159c7588eb91d3a3a941cd80511d420c4c1018e910afe3af4203836f0e16033475a817f0cce01cc2838376819b071c20780fd0cbe05c40bd81771d123a0474280b50a02145c06684c3087e098435183f2806705e407e860d0c163a3401985ad1e2100ce026860d1d3a3a9402883831d420d5c1ec83e7078e3aa473c83ff00661dfc0b8817f1d123c0475a41799d72183430583970b59052675c860d0c16169207ec0c101fa0e5c75c410d8a2e010a07ec0c10c1a3a9475c839f07123ac407e8e81021a39f4a318461240a3ad2086c60d03f103f6306846528c607e473e40c1a8ca3ae2049c32501f901ce306860b012612140ee8a291c6501ae2e28d6280af39ac733404d837a010c338820d0c16015c0bc8073009a3304165806b0c26035c74180f512650136060804d034635ca026c057037a05e408681c9009a475c0a4807304921b84376821b1292537c0f783b88437186c168915883df04340e4804d23ae1b9c3a68f2510cd072602181bd00ae083430594c70a92010c0de80570ce20834305813f018601ac28d81c880af010c10681bd0466015c54c80c319590726021820d037a2ac40618cc280af222c0868249039206f40a4821b03de090c0398d030c36134426e8d071a02015c1dc92ab1a19090e0e4810d037a16741dc93331a19086e0bc810d04920a8c10d8c5300e61bbc6814233837a137c05241ef841a06f40eb81dd282e0ee20e4c0c11a15068e26f8ab8829303046d08149041a06f40d18d79021a072406f817883930ee40e4810c8293043406081491b42010c0de81790ce20dc41dc8d7901be072696285311b4905260de82951a2104365ff807317e22f740868bc3037a010c338820d0c1653740e48bd302f2093c25a8bf500d636ba086cbf117ba06f4021820d0c16137c530861319810306060810d037a19cc106860b029203b403586c4829313446bc410d81823442061c65302910306060820d037a2c4406191950ca222c2061cbdd0183030c204820d037a030459c94dd16910306061820d037a04342a48265041a06f499580c107720b3c10d801f03de4652061c0c3164a2d24a49820d037a140c2e58567037a194497a886d11ea2d22061c5cb0ace08340de860b018608cc1668e650cc908ce021820d037a182c24f86510bca))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae02582cb014e000433a81a70466191499d40a7811a0b2c0d3867504660d641ab85ad014e3f520cdc47d0099051e0a38d51266e238c6a8875519f639c473682cb034e31042e3819b09c638cc30d81db0cd20b3c597419b88de076c21081a705960b3c589876725a905568b1804e828f3754580413d89a6013a09dc653008604be2df812881d715e42c180f4804b128c0268671004a024c19c8ddb1e4642440f58b7e804b0094060c4dd1401009606f8479018217a422e87290e2609247838024818311e4060819b01be04bc12f844717521ba2060c4a3009a11e43388c1f1b6a10941c6813d171e1c4470991670b7a097412f81d719d215ec16690f903d632ec9a492f501210096251804d08f203041c684251bb62dfc5678cdb0b7a030a004c6710a520dfc338826d02aa3efc075863d1df247cc20c832b22823d2c48482fd00123aec116821b050e009498e8ee2804b064c159919080130dfc13681551f7e03ac8f9914112120bf400b802500560cb419584191df248641b1863d09c611e433890eb0276051c0048091045a09d455785c3051e284414889611466077419e909c852319c416a8bbc851f0484850808080134abc0c980090a09051e1bf80eb23e645040a3426d86fe4814014826c82ab19141bf8155243247cc2ce828d8b0a0a2e4b08e44850f0b1c7169141218e058a140d3cb02bd09ee619897484ef100c2038fd884df2fac1d1804c808f0d5c0238ff10b7e4682136d1f302a9099e17e84a308d64bf2130d1370a55096e23589828243010c1308d3717c6096c68a8b4f04ce19c4039812084d7177478e4267953e34f41308d37010234fc82191dd169e1dec3a4875b09ba345484a8d3a84c32d3c12d8d15003e2a7a12dc4dd0101094e3ad87490a62126497c412183ba34fc659945123a634f4373874d276a0204021833d242601344888004805f00bc09040f3805e03ca127c02f16d5022e017808a848700bc2094003805e000a11ac02f050108ce01787a6846300bc49e422d805e3b3210ec02f1721086e017825a842700bc146420d805e304a101c02f210907ce01792a883df00bc88e41e9805e4a120efc02f259907260179134838f00bc6e641c5805e330200dc02f003506f601787c0801300bc00441b9805e215a0d1c02f10a906760178276833300bc7874179805e531a0bbc02f0b1105c601794a482db00bca53415f805e51220a8c02f222d052e0179224829300bc6244145805e454209dc02f237104e60178c1a826f00bc9364135805e057a094c02f0bc904960179172823300bc91c4111805e148207ac02f0c1103b63798a8d01be297205cc275063902de0ee8b86813b18b404e829d1db902969918ee4813b027402684a109120bf40eb834c813b017c04e8043005e007416580550b76531c66081a7250a17fc2fa85fd0c02013c405827b0c2e1344a57846f19920244a348513023232ec90e859a813b017c02a809d014a007426f804304522902052c05f009a02740528043005e015424a801d0b7608a4a6384df14b22184521409d80be015400e809d008608a4594409d8076017c02a80a5003a02dc04e8b8e816f00bc02a85bb10c2010c11494c71679029600e805521720276114804281270e44026408d805e069c33a82c90b7e02dc88b80830d1e4a1484191fd03d208d202fc62d0b5a18b414e8fbe809f02740278d45011a350409280930099013e092804d013a27540468d41093a02e402f80a5009e051432640a5824a129c046c0ed014a02e4338809d13aa017c0948c59024a0134291804f1a8a34d490c808c814b03b404e80a51a8a02e433889d502523164092804d1a6a50d4046c08d1cc103b6092804d013a02946a2812918b218844ea84791a6a0f8c07a836908ee1cd43ab844b1a8d029605c809d00be04a4065405f805e0494026809d1a8602e4052833d022204a462c80ed0c3a017c21284291a2e350433887c1196a0b445dc8d46822302746a1809d0172275408880a4823b0a5c7ac4111824a013424b809d067a04f45f2409d813a047405c805f059604a400080d7026a32040888de8826b137404e411181ea3d643228f68813b02e400084790252010c04e8c77180a36a46db811113f1027601780b90002017c23c81250ce604a404e87c1271230c464b8df91c422884088c24701be03d4088409d8596069c339830f03b600bc0d38f83043a3fa417b809d07d229c2099c691009904a602f80b902520a5433982cb061e04a419f805e825304cc0948d450172049402689d5014a2f9424b80ed0b96037c69a836902a20dac1bc91411e9904ce092804d13aa04a46a28be50172029469a80df06d23cec8a083791f69024e0498d34825300bc05c80a50252350c29b859d17ca189c4ea80df1d763d2c8a891e923161502094c12517ca013405c89d503ba052c05241258172042c02180b9024a168c25183a12755049605c8043094600045f289111a8a04940948f8526563162094c0b90086128c0008d35024a02e4251800117ca24446a2852f01da186c02f81dd052e172c36883df1e162d443a3874508ce0b344618134824b02e40858d42823b137450240f18c8a3aea05cc11d1a8e03b409480b901e2017c00f805503ae047400e80c90ef244043c0868b0ef6459c1328611273a200496a812523a605fc44c82d7061a) (ReplayFast.packedGroup 6 0x2c82018c00b009e00c4028801d001243a2028c00d00aa075c0058065027a0126064877b0eb6459c6f28c0f1bc2474c9db8cdb040e17446914031809e002c2698b7e80170124005805f21720034005805f130201440ca91dd0f061ae43bc91010f021a2c018939d25aa138c210927f08f20294032809d013e0dfc40e80591495029652987b91309014633a800b00be37ec05e804f00a2137c5c591dd0ef244043c0868b014902f68ee877922021e0434584d514aa02969ce8f3125a9027e02f800b09be0294526405f801a012411485bd059207a4005903d001a002c2de80490452477416481e9009e19d49948b1d040e4e4a024c00d00160074032808109be017a005c09f001a002400e800b084200ec03280c723ba1e043458f150bbd002e00680bd013e002400e8049020e003404f8009003a012401d815701ee003404f862d00120a840ab801d017a01540f08e9b1ad2147c00580e90206013c2688cbb1f81002e0068e9b1ad20b3402a81d723ba1de488086110c5a48ac55a91f9077a422c89291fb0016094431990dd141a288a083d1dd0ef244043f7939d1f1a32ec26e8ddc81ef18b41508e26813f027c05e800d00aa47743bc910101ee2d6402581db059e3b64083916d05de1f7c27185c3176a0e5423740f7801a47743bc91010c2200c440082cf03b600740328b56813f02f48ee877922021e043458611009a027c40089d1129e2d2a04fc00d00aa075c07791fb168a027c25b40bd817a04fc006801f00a216ec8ee877b0c5a15a433a82cb034e05e49948b4501de47ec10a869a817b04fc006801f00a2013c7c08433017a138c275846f169d02f63f784d1197502966fd8051801a19448ee8779220216ec028801d1ea607141618a550c2220047648a4280a30144219800d069e3e045e69413074a003402880f700763e04328812703ae055c8ee877b0c2218b41508fc119762e0c05291fb26ae3b8404f80bc824f16ec1a786cf1f023d4c0e282c32216049c8e0896481ef014400685bb069e10cc7c081570ca2158c07b8f53038a0b0c33a81270fde138c29483011f81049e5c18ee123d6290a07bc00d02ae18b415080c51f823cec65d8b8301be25d2028c00d0c5a082400685bb0ca218b401d82271ea60714a48805080bf2aa40188aa680a300343168065095616ac0ab90f51dc24182006c05101ee003402f84df14a1017e0068b8680a303dc0068b0301ee01440068aff001a137c7074051824e0b1432982a30086141c8ee877922021e04345861101ee18b49ce92d50b8e20041fe817f00be053416b826500a219d48a9414d801a1bfc9038725029a10ac27087fe80bf47743bc9101273a1844400817f0f021a2c96a83fd001a0dfc4e8805f04ca0b5c903814d113a04bc469412781ee010c093804d23ba1e04345800d0c5a27440c18ac7154a49840974183801a03dc02184df09aa013c3288081025e2af2093c37f024e0b240c14127824e003454a845903ae0dfc8ee877b22ce00348e98a6d001a13844698058824f0dfc2df812703d2060e0068aa5113a0162093c00d220d03de07b812700860b2c0d380090cea4ca40068bae824f03dc00681830012049c72e4183801a2eca093c00d26c503de316818301ee07ac064877922021e04345800d0c22049c6a741eb801a354a07bc00d18f2184400e80c90ef244043c0868b04ca00346a7889d17ce4b54400939d02fe03dc18689d905ae09fc695409f825a027a093c80125aa049c9ce4103803e310a04fc2c7298244b2006c8a503d6134402780c90ef61d24081820d0432086c2a2845508b6010c04f854703ae11641668337068213743bc875b22ce1e9400686110cfe0914657809f059a03243bd875b020604b427a913f05ce081c1088cd7075a498c68f400d859a336c6f288dd181e094409684f504be44fc173824d0422003466b421b89ba040c2988d1e843307ac26e810306b2040c064877b0e9207ac10681d70fce3364268804f28be137c56541298252010a106c1eb0206083410c84dd1a3e03243bd86110ef244043ad907510020a94a624219820607ac10c84dd1bc9086608180c90ef61d240f5916725f2263422d91d7181d083608180c90ef6459c3a4809f041a075c8e983b4841b01b422c41eb83d6040c1068cd31b6a5144600420d9b6a1844064877d013e0b1412882691b6107aea2380c90ef61e043458c1f04a603ba0ecc5bf07e207641f64103a88e040a0e0d2c11bed05c61698bd0820703243bd874901de4be419a83b503ae1d6c04f85310b721e0434585bf06ba29d204fc09f06a203243bc91010ef61d6c3a48265132614c43f393f90c22171c99794c51002040c271817f03820eb433f84450972029a0b7c5ff0419029e263804e811b0ce4026406d8086002600480a7290900260ed8171001200dc025808d0f5a07ac1ac806d081e05ba0f5c1a70cea0b2c119406d82e207ac27c8009006e01b20b7c43902dd07ae0d3871b03b61eb404a8009006e238a0b8c009006e076c02587ad08de10e4218816f812a0a72053c1db034e19d41658e8b02de19f410c841d1dbe11ba01bc4a300010026053804b0002191475d81db014e00040d382cb009a02341ab80090cea08cc01b804b052a18f4322807702e23e0c319933b050248a201bc675034e0b2c9f9900301d200540f580372451)) (q (ReplayFast.packedGroup 6 0xe40a6401980aa194c03f800b058e00642df80830d1e04440b383f507e20cd48c583ad0256081c02c918524c50066044807f001601ac00c80c700a20eb430382bf00b2081c29892630eba1d141ef401980aa002400c82c700ae059403a819f034a086c0348abb01f2091203ac2c7057a0aec10786070fb2086c028405780aa002400c82c700fa01dc042821b00ea086402b407580aa002400c807d010a086c03b82c7032601a455d8075113d02160248051042a0212034c3ad00aa002400c807f00d2002c163821b275a10740c9805923622aec3848331015e14c436580c9047a17ec04f859b02aa3d0c1e9928880d3023c02ac2c701e201542df81b90cee2dec072405580fe002c02c853101e204b406d80fd256a13b408182cf00d2031c12284e3088a181c95e82bf040e20dc035824700a901a608182cf01e204b407e8131214e4ad402c80db075a01a48d8920f26d220640f58227082a03b402485f90c060214361859a820703f402c80f1025a036c16382bb0c0e091402880ed075a138c9a581ea81fb03c409682c70cee04dc07e82bd057608943038165048a08bc02840fd81e204b406d82c70ca60b3c0648225056205940ea818501fa4c3406340fd80b20eb49b481eb0c52077c8a683be81930b3c02c812d058e44fc30385fb0c0a09441228051075a46c406486b526d208f42cd81ea81e3036c03f800b0206019c02c40ed82620b1c95a824500a246c490793ad082a00ac29e93590b91036e06d81e081cb020c07e812d0d1e04c48538187015e08cc06340db837204ec33b407f80fe007c04440c9858e44fc15e819322e101fe03f801900b20b1c329812d01924b3c27186770432086c28c94c302ca01dc057820f025644fc15e80850c0e17ec20e823d048a0eb407281eb2696028a03fc2c70ca6002406d812d01924ad4967947f00fe10541228607042a084c15d8705010a0bfc03e827080ff0324004812d0262429ca3f82c7015e01fc40c869d01fa181c302825904ae0af4a61821f048a209c87f40db8012007c08140c9825a0b1c063804900a201a4301832f0b7a021438287cf0ac5031e096804e811f068c3298083059a16fc09681670d1e1464088805118d64c92044c4d309a2053203ac215048900fe09387ae805f01d4017803f11f600bc0bc8ce9025e521497e91e5011219bc06681e3276a01e441891c50475022603781a1024e06fc06d8ac080f303b40ae403f805e00fa03ac037005e05e201fc179000203c474d402f81b219d49f981a7059600240b1803f0a5201d432b9189225600bc047407581b200fc0048675034e0b2c9f98529016641c40e2830f07d20224a1e801501920a54322805da4524cea01fc0d9034e0b2c0b18675007e026404d9129061e017414a822280bb0b2c0d38675061e0a7400480d9034e0b2c0b1867527e600fc894830f00ba071403c8075013606343d68dc904fa09cc00380f502be162c063415f9072170201fc0d903b600fc064c009041101768c493ff28d23a5c75585af00b100fe16581a70cea0c3c01b805d034e1eb43ea800927e619d414a86450c7a3fa40e2803f2676268c0af823d0192180c1168f16807f079401f85bb011101760d382cb02c6000402e83bd18650a1e7fc8fdb1ee9014e25580530c91040e26784d302050a061bf836c809b0e34026427f87020132136c385009909a624b804c84bf0e0c026425d86d2013212ac4b108a509362589102809f132c0274245899a013a119c3b7009d08a625f804e844f0eec027421b89f2013a10cc4fb009d04b6096804e842b113c027421388a2013a0f7c651009d01fe161807e82570b1c0954003800607ba0eac2c520bd071e12a8212824f150c3cd40c98c02071a035c06500b201ac0ea800b01921374033812683ab075409384dd019107a629b86290061075600f80648307019402184d1059607a402740f7a7d24a34400406583aa19440c18043042a137c032812f01ed085605e812f010108365f48d4d19724ccc6aa41bf867601320a3c1bf009904ae12c8a78818f04ac027405980b2031a005c00b028d0176005805c8413002c1fd41eb80160aba0f0c00b13f507560058adc8307002c5664179801629ca0aac00b1ced05360058db2827b002c5be412780163032083c00b1a41040e0058dd281ef002c52b40c980163072063c00b1ab502f60058b8c814b002c5ad40a38016357204fc00b1bcd02760058e1e812b002c5a3406b8016312a032c00b1555017e0058b1e80b3002c39f806d00162eea02bd3fd015d01560058ca70b8e32aa028c4c9009d0126877804e807701ac02b40318ca6094407a401d81b213440aa400b8016010a006c09b0ca60752005c0510c5a002c471801c8017003401885bb00760d3c9168051086a10cc051804900162d740ed846f082a025201dc09d0092002c01d883500a900ee024800d006216ec31680650b5600ec028925f0a1217f40e2822680ab18b4006800b009201940648b21006216ac3bd91670b7600ec02887f903ae098c06c802f044d0146005804914b2137c5c740498062002c006801f04522ab2018c00d00620194006803100aa075c005804901921e04345877b0eb6107c44884dd1c3100c6018800d0ca20074a42805503ae002c028803b202618bc3bd916725a62cd2028c031001a194400e94850016) (q (ReplayFast.packedGroup 6 0x3ecc8908fb4810f035406980f480b307542914039853e010a011c1d500850036006802303b60ac40ef402383aa120c7fa400d8086005401380e90046003404b8039257e169c07f853b04f500e621b822e8047008c01c81c30cb60452011c023004e00540d6802b013602640fa80b4807300e40fa80150056008c4098097004e016407f945280b300e40fa802b0136008c0138015035a086404d897e8073026c0159139007204c4a4781c304de02cc02c80870cba045606b811880b309bc08a821f00b2091410f86070046009c00a81ad0136025c04c802b248e08440e5818b058250fc32e82170d5250cc04841158046009c00a81ad0386026c04c802b043e378c09280b58bae0862058c22f008500e604d802b007244e41a1403981ae07aa006c02b013644e405a800d028e00340f5834301ad003602182bf0136026405a826f291e15542ac80150046009c41c92bf0162003404b802b03aa06941f8827d022a00ac011801504520b240e28038859307fc06b8e44857f02d415f826e858709d40754045a282321c079804480d748c42a7806a857f04c4a474237846e01bc12c42bd8012096e037808d030d000600083748017096c005420d8002083203fc00100fe002a006c0010019099e133800a84f7000413d42bb80022d5a0b8c00102e109860008260804b0094005411d8002047215cc001244d030e061800a8197002c00080ca83cf00040f342b780022d3a15ac00116b1092e000824a856711ac00542b180021a52157c0011fd90ab60008b4c8557000418b42a98c9a002a153c0011ad90a8670d800a853f3e14005429d86e2002a14dc0011f0d0a660008c56831700040c541ab800206aa14bc0011dc50a560008aac8523000448a428f8002451a13fc8ad001509f600093b084e700045ed4271800229ba12cc00118b5095e0008c5c84ab000484d800a848f0004a56424580022c8a11dc00121b108de000917c8467505c005422fa832002a113d3170015088e000915a843f00046a4421b8002453210ccac3001508468d7800a841f00049394209a1f2002a103c64f001507ae784800a83c7000441e41e18946002a0efd11f0015076e323800a83b3190400541d58ce2002a0e8c63900150716313800a8387189400541bf8002348a0dcc0011a9d06c60008aa6835f000465f41a7800232ba0d1c001102d06860008a9a832700045ef418d800234720c3c0011a3506160008aa483070004522417d80020bc20bcc00105d905d600081b082cb00040d741638002273a0afc00113b10556000895a829b00044eb414580022fa209ec00117cd04ee0008bec826f00044ed413580023532098c59d001504be2d0800a825700045e041298b46002a090c64500150466325800a82230004587410f80022d52085c0011695041e0008c62820700046a940fd8002356207cc643001503de0008bd081e3000465b40ed80022cda072c0011971038e4b0837c81b7002c00080e281af000414b40bd9f46134409640b780020482052c00109be297a04ad18b2462002c31c854f0289023e0008974810300ac406821121b9015600584791e55012e0008b5c806f3be489c832b00aa029a017c00b1e963cec3228f4680130204000c04300160294000800901ce00bc05e4001812a002c05b8037011e012c4fa80cd12f6002c0178001014a191475d82c9001216f4073813520b9012e005802f00020294322804b001203260738f4a8097002c04780a5052a2ca4005802f0002023c0258479205a1ba45c086b927b502de005802f000202943228ebb0ce602dc0649270816f002c00080a50c8a3aec0978095811e079407280b70095023e047800b000202943228ebb0086137426f80db01da035c09490f9038a0794a48809481db002c00080a50c8a03b40f282831f29035e0058663014a000402580db0c8a137c26e829501da0794072823702fa035ca1840ed8016010c00080a50c8a3aec14a804b0d56002456383ab238a3dfa072c00b000202943228f9481b7002c0218001014a191426e8ebb290a036c33185bb12f2002c00080a50c8a0a546fd8b75164e035e06b847481b7002c00080a50c8a3aec87c80c9a9223d2a05ec0010c8a3d2a052c08f03a2028e0738f3a813f1474021409d8976013a02ec06f2769012e005810b0016000402e86450096039c253802f1e950176005804b01ce0004253802f1e75012e0058001094e012c0058001094e0b2c14a80d70c8a069c00482fd0ce624248f6876300b9011602290e0812b05f48264091a74610ea02acef922720a1c014805480db3fbc7ea827f1fc101ae0a2918a80cb3e6408790d508c6528202fcf591f6a06ec002c465000901667e18fc504be3f1a00fc00b0c4a046412a81c88033002c0f280010b1e2d3a005c00b00be01ac005c065001601b400f400b8032016400f8095266602f400584dd030616ec09e408f805e010a033c4470c3619fa00fc0650102023c02c80a5003e002c03380a2811f1374083408981aa0952016c215005902160d2949c80ff191475985fd0b3a16843128ea704da3abc2ae8091234a3bbc2cd40779512070c7c4407586ae3be4a12832103b101a67d9827f1f69015e3b387650eb6440407b4055830250aa01cc81301e9006600c80a5003205d46e488e28033006409684d309a2027402c807f0016) (ReplayFast.packedGroup 6 0x48c7b94039806a13ac05b4035839e52ec0848f668063148c00984190b15009e06b80028043137c0aa401b8046076a00ac00304ea039c2114013800609bc090806c800b13740b14003800600e406c801500860a8400281e11d36004c2d38021006200d4013801b0afe3f0401d842f0bba3ee201ac8e9002900c61de920100d2036455a8f7b1ede05040004027802600e406c8043000a078401380a9012e00f401f803104460a3c55a908b25fa01e417e82670bde049c79f40318042004c01c80d9002a010c00281e1051200c48cf8035026619ec21e908b1516099a018c01500860a8400281e10026169c144857f004200e406c8fc11eb200ec7d89035006100fe06c808f2116067c47d403d802a071478c40278042010c009803901b20754013803b00e6043c0de88fa807700140f0835702663ecc33d908b007d009e01080050086078400a82a10026169c74d803901b2071415580f5004e07dc2bf8285007600140f080150542169c0fb92c1233e00d4099867b03a6422c01f805280773f047d88f59007637dc0d1403b8072036402180af00621f64042908b011d00c601c80bb02f600541328ce90b9a06d4004802981ba0002013c01504220a24120817c8043001402181e1002a0a8400985a71d3616142bb857d00360a2c10c401b802a071402f80310156079c00d40138086075414e8e9b0072004c6b48ee10041004e02181d5053a00e40ab8fc11976023c06f8b830095000e01c80d9002a010c150800503c2075400980291d36000c14e8379004e08e401d803d077a3ee477085110cf6058404e83dd0d5d009e0138015038a052416d81c6807b010c0ea803900060a74010c1571f81000e1c48e45002a00140f08ff107120a842d380131d3600a401080d9038a07dc2bc8585000604cc7c580d10cf63ecc8458059007d00e603b8f3b03f20054021800500ee078415085a700720014021807700e23cec07381d503c23a6c0a8914124623cb409985110cf6483448b8fb31f7a015404e8edf02e600f47e08fb704ee4944790407780e2010c0ea8e9b1ad2028a038c01500860a8400281e103aa01c4087829d1d363cec04a91ed228203143b183790ac6391409985bb122e07ea038c54300d3079411d8f8a80cb00fc037808d1811018e0378d928037006c144405f82de005202cc5ef050640d497e4053802a0994836905120321ab48494051850e013a00ac01527a63c4c8e68101015202ac0138029019e378c7df805101d60802028c015239a04047898fbf000a00549e980ab019e00a46f181d101ea1544722403b8b4e153c03440179fc63f143338fde802b010c00a80e71e760a5c00084570011005600a80171f7e030c00281e103aa15541ab8073037a043a00bc00503c2075400b8133007600140f081331f72106c47e403ba2720dec065828d00a500e62c28e44802f005416380c3000a0784288851d0072466420680172282046c0b440399eb23ef47da846d016d005600281e1002a144428e80390532091c8458fbd1eb2450423691991f6900e60bc8fb0802b05e400281e1002a3efc03d803901963ec41ab8299048e40d408e80711f1500e60bc800503c245ec7da82b91f6100567df800503c23ee403481791d360744127837901963ec411b8fb2800b00e402c8043040e001409481e5072e0a7c04c803b1f76017c722801502ae268c23080d48073010c02c80510a2e00e480590c9000a023a028c0050132014402f825d0575014600282b700b20264a1a90bf217a075408c85f9007200ec23184eb00a241ba02cc0991f72018c02182070252016400a405f800a0ada02cc1d509c6148a00ac005021e001401d86d10575001601c8005002a02ac8e6401580b200149488015013204048e68029019e02a41be86970bb23ec40dd825680b33c4c002c07701320054002829b225e3eec048837d00bd0016002809902ad001603b8099002a001402c837d0086019410340919f7e0196722812912c10166002803b013602ac20684191f72433402c817521923ef4285814c80b310642068058800b005404c8077000a0b1474d804303aa04642fd90dd0412088472240059f3200ec002829904ae428c032812909c61b4412c4005a0d640ec8588005216502062df83f480ef02640318fb9286a02b404885a70ab2005472240638842034a00ac0770072072c00a81c30552046401a8f88802b01dc01c806303fa268c074940f282a00540408fb51f7600ec0598fb10b96095a059d0b7024a41da03bc039039614fc0e182a90232196c32e8076815b02d47dd403b807602660e18023023100ee07e803b0123081c021403b812200ec2744091813204a401d8091015a038c72240998076024405680990b4e3eec72280b30ab23ee405a89170882012c9458aeb054d00ee048823d015a00e40fe802b1bc607341ad92bb0096041c86e8f890a7e0454094803a824b119414c403ba82a024411e823f1f763f047d88f5900760a6409d845f0e4d045605685a70a7635a47dd80b31d963ee2048c091007207fa048c1571f7e3e640f88fc10376041c0e2829f0232196c2ee8fb9072e13fc04840d381a6051a028d29100a103a60fe81ff0056063a048c40d25160242069c0e901a606447da40e99f7600cc7d940d5a186199c85840d384da3eea05acfb504be3eca059c03304da)))) (q (q (ReplayFast.packedGroup 6 0x75416685bf056627f4113400580060014004400f8012137c0aa80038006003c06f8008801f010c0138ebb038a089c0ea800300120374000811102a209fc1ab801e8007003c00c8003008603240ea801b0026007a001c1110086075401381c5044e000c00d80130192007e0048ebb1faa054412d401b9e963aec00ac27f01cd000e0218027038a089c00480b70902111c00a800309be060a00ac00904760fe4037810e8007009c00a8043038a089c00484dd09a2042c2dd848703de07549388f4b056a056c07981a30b8e08b43fc933b1ff6084c0014019844e010a00ac011020e02dc0e2804303aa089c0ed8015049206bc02581d5001201cc012401583aa002424093790e22012c00a81af00e606fc04680cd00990056004805d09a2040c0f7827f0529004e9188f4a802309940134003846a000a007c2b10005002e0908002800f002c007812f002204c40038357006a3f442ee8fd6801b0d5c7e9400b801e04bc09882bd000f000c008800f025e04c409080070bfe18047598eaf003600cc1218ea30286302a003c0030016001c007812f0242039c006802905f9002e0018043000e003c09781310242039c00688fb002e002a006c003001e048409780070086076400881ab001a09841388013026202048cf866c8027000c007812f03b20484073807311f6005c0474007804e000c007812f0262004c7f881d902a204840e1806b011e480400340138006003c090812f002209bc0ec81511df20fbc0ac80d70006003c090801104de004c0ce8007011d004e0018011001e04bc0ec812123e644e4291821a8023003c098812f00220d5c15e858d08163c040098009000604bc09080151fa609a42f782fd1e7e057426880c6802b000c09781310242057c1348fd2802300442068019002a004a00cc0110012000c007812f03b2048406d806f1e0215f4025840d0b0a0064a1282b7033600aa00ccef90ae2029a008c003001e04bc00d8f0103b2070c157842f00260054008815b029e01ac10e801f009d0046001800f025e0abc2178013002a067c06b8f010242004400f808f009203fc00340118006003c09782af085e004c00a819f01ae04c409083e51fe2004407f87d903ee006200fc003025e0764090804b011e036c00482b7003e01bc015c4eb21c5006e001812f02423acc03f8ea304be3a9a00ac003001e04c40ec8151206a07bc39d8961243d004e001800f025e0abc06b8f0103b2048413980e7000e0084004400f8036027c02180150036070c113851500263be401580750d4e01440c0824b00624914004800f006e000c0e182271df209540538603042a4e3c9c68279044e00f464e400f804a003c607403d80ca073c03140379d7609341c48177267500c600d81c3044e14540098ef900a23aec12a825103320a4401b812c8057000c00d81c3044e005407c802b008a0794004823b00764132015c01b0386089c0098ef90a2a005475d80510302092c1f7802b2482054c2e082088057089c12a825103320a442e080c28027000c0e1801b044e005407c8013006200ac0228f4b001200ee088803981be023a01bc4d1001100c600181c3044e006c07c8013008a005475d8255017207cc7a5814b00820d5c1a188fb00e61654115402ba91e0d5c0a88083008e427a00ac043000600ac29b801b01f2070c0ca8255044e147401b8015058e016c0f493ef06564e3a00ac00301f2070c113803704aa11e40188009011e037c08986b722ce475c26884dd03de069c29b81c30b7641e4a3c8d6f0466005460a40379d7635a2018c00909a207bc6b48110805b018417e402b8a6e006c0e18165052209541138515006e06a200dc1c30035005692f816c800f04bc0038015005323ec00bcf4704d20ab200ac0170262001c0f281c50c0e005401482930afe08ec0cb40298006001c09881e50051005600180070262079400a802984f213c200ac015025e0abc2178007038a0a4c0fb81a30fb1005e0018017000e04c40f282c309e100560978131002e001c00a8043034a0794014810d0142007c0c482b6805304bc09883570026161427840158262079409781c50522163400a83570332004a003c003025e07640158007005100ae00b81510053007c00480291e8d005e75991d91d05001e0018043059a04bc0988567038a0d5c00380350056194c12880c3058604e40e482930026080c00f8017023e08940b3401784ca005a015c043025e04c41ab8035000e0b340e2802d006200ac30285770526004c0f3858c806b04bc2be820b002500c6001813103ea0b0c32b8a88805708448d8802a805b067c16681c5041e1c64149860104120884278402b825e159c1328017003f09a400440179f5e3f9c0b58fa0800f000c1668043005a059c003812d0c0607142ff80870c0e04bc0988357033e07640448031003e00ac4b0820b021a08ac08f80170baa06247e980931c69005e0e794bb002e042412f8f5c800f000c30181c50bfe0b34021802d02ce181c097813103b2001c29194db041608c40f3821103da1c6411581d71eb60d5c10286d522ce00e401a94bb002e199c12f8fd680730d5c2ea91b700c63f4a016c00300860b342ff82090c0e04c40ec819f027e0704097808b049601f4112913f022e00e4109802c80730d5c13280310416163408681e71eb600e42ea8faf1e8e) (ReplayFast.packedGroup 4 0x12c00d80090b9600ec001800b0022159c00f81d7011e09a400b8ff7241647b465e401f811e000c005801104d2005c1798f928037043c00cc009001e006406f801b1dce008c87b815d037a030200dc01b001e00e400c401b8046006c00c80d9059a007c0a88083128602fc0b3401f801e006406f81dd003e00b437381630e9a4ada00fc01b0b96009c00781dd04a2249c16780bc8037003c00c80e101be055200cc3d1001d004e2d38002802304a4001400f802204ec0078145000e000c005812f01de002409e806f0cde1084058400f801e04f2008c003026200640a2400f8222000c2b385430b4e04ec00786190b9603dc3e892b302e2004c00880ee8033000c094800b0ace002409d85cb02ae0bf41348ff68027002416680a48023172c30c87d10f761b4429781e30222002400883fd03661c3c00980190ea615bc135892b0ea2471c3a382a50632019c14040198b96094c18d85bf0325004e29787670ed21d243a5826b1255004600481b70bbe064c3b385bf0635003e09d81450b9618640f1811100120a8c16280110256094417e800f027a14bc36887d10f7605fc16b80ef061a015c07d400f8006002c094826902ae3fda002c4dd0319000e0078003000a00240218ebb04fe0082007c003011d00160218005001e000c17e815f011e)) (q (ReplayFast.packedGroup 3 0x60a002c00d00120014037800f002e077402e8007003e069c26f81a10a9a1d3c375801d04c5005e009800580060024000812f000900360af8001026a0024001800b025e09a400b82bd0019005e0008135025e002c011800904d2003c06f8eb3005e039c0fc815104763e4a000c0230012006c00c80170002003c0af80df02061864010815109ba061a010c0090ca607bc07881b90892475c29988c30dc1007e26e80088037008c001800b002e0004008801b001209a438a801f0299000600080190012137c0c240018012137c001800b002200240aa800101ce09a47a3401f8ace09fc0ab81051d7d006e7598d68802f) (q (ReplayFast.packedGroup 2 0x4bc00981bd0419004e001800d0012001c037812f0002137c0d840078046003c00681dd000600140048001276a15343a786eb000e04bc07281bd1ec206c2003c00f001a00140ee854d0e9e1bac0098007002e077413180d912860a5a00bc023001a003c0ee854d0e9e1bac9da80050012098c07080ed037a) (ReplayFast.packedGroup 1 0x140088005000604c40008137000a000c098800100120aec134800f01be010c002800300163acc00a802e800b008c001800d000a0024000800700de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31578 : (runProg 6 (evenMask 217) (s31578,get4 s31578 0) p31578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h24 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,Z6905,(R u1 Z5 1)⟩,⟨Z969,(R (R Z4858 u76 76) u127 127),Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R (R Z5767 u106 106) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,Z4399,Z7274,Z292⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨Z2246,(R Z5465 u106 106),Z2246,Z2246⟩,⟨Z3322,(R (R Z5962 u4 4) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4584 u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1644,Z5045,Z1644,Z1644⟩,⟨(R Z2451 u127 127),(R Z5587 u32 32),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,Z6476,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4777 u22 22) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R (R (R Z5268 u22 22) u106 106) u107 107),Z1819,Z1819⟩,⟨Z2647,(R Z5675 u107 107),Z2647,Z2647⟩,⟨Z3862,(R (R Z6788 u4 4) u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4216 u22 22) u106 106),Z7009,(R u65 Z28 65)⟩,⟨Z1109,(R Z4877 u76 76),Z1109,Z1109⟩,⟨Z2030,(R (R Z5382 u90 90) u107 107),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z5790 u107 107),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4447 u32 32),(R Z7594 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4983 u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z5498 u127 127),Z2262,Z2262⟩,⟨Z3385,(R (R Z5998 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨(R u65 Z1689 65),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R Z5606 u32 32),Z2500,Z2500⟩,⟨Z3689,(R (R (R Z6721 u4 4) u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨Z794,(R (R Z4794 u76 76) u90 90),Z794,Z794⟩,⟨Z1865,(R (R Z5288 u22 22) u117 117),Z1865,Z1865⟩,⟨Z2700,(R Z5701 u127 127),Z2700,Z2700⟩,⟨(R Z3939 u107 107),(R (R Z6814 u4 4) u68 68),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4263 u32 32) u90 90),Z7069,(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z4922 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z5406 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,(R Z5819 u117 117),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z401 1),(R Z4480 u107 107),(R (R Z7752 u28 28) u52 52),(R u1 Z401 1)⟩,⟨Z1499,(R Z5002 u106 106),Z1499,Z1499⟩,⟨Z2334,Z5521,Z2334,Z2334⟩,⟨Z3446,Z6056,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4695 u117 117),Z653,Z653⟩,⟨Z1732,(R Z5227 u22 22),Z1732,Z1732⟩,⟨(R Z2556 u117 117),(R Z5625 u32 32),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,(R (R Z6741 u4 4) u68 68),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z828 1),(R Z4818 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u117 117),(R (R Z5314 u32 32) u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z5725,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4002 u76 76),(R (R (R Z6847 u4 4) u28 28) u68 68),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4317 u32 32),(R Z7168 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4940 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2194,(R Z5441 u32 32),Z2194,Z2194⟩,⟨(R u126 Z3206 126),(R Z5846 u127 127),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z459,(R (R Z4553 u106 106) u107 107),Z7791,Z459⟩,⟨Z1582,(R Z5021 u107 107),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5544 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,Z6244,Z3563,Z3563⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4741 u76 76) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1764 u106 106),(R (R Z5248 u22 22) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,(R Z5654 u107 107),Z2610,Z2610⟩,⟨Z3809,(R (R Z6758 u4 4) u68 68),Z3809,Z3809⟩⟩,⟨⟨Z909,(R (R (R Z4837 u32 32) u76 76) u127 127),Z909,Z909⟩,⟨Z1957,(R (R (R Z5342 u32 32) u90 90) u106 106),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z5746 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4059 u90 90),(R (R (R Z6867 u4 4) u52 52) u68 68),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4120 u127 127),Z6919,(R u1 Z16 1)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z4862 u76 76) u106 106),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u7 Z1997 7),(R Z5367 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z5772 u106 106),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,(R Z4422 u32 32),Z7289,Z296⟩,⟨Z1388,Z4967,Z1388,Z1388⟩,⟨Z2250,(R Z5471 u106 106),Z2250,Z2250⟩,⟨Z3333,(R (R Z5970 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z550,(R Z4594 u107 107),Z550,Z550⟩,⟨Z1655,(R Z5052 u117 117),Z1655,Z1655⟩,⟨(R u46 Z2456 46),(R Z5592 u32 32),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3644,Z6592,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4782 u22 22) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5272 u22 22) u106 106),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2655,Z5681,Z2655,Z2655⟩,⟨Z3868,(R (R Z6793 u4 4) u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4231 u22 22),Z7033,(R u65 Z32 65)⟩,⟨Z1121,(R Z4883 u76 76),Z1121,Z1121⟩,⟨(R u56 Z2047 56),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3059 121),(R Z5797 u107 107),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4462 u32 32),Z7626,(R u71 Z330 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4987 u32 32) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5505 u117 117) u127 127),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3413,(R (R Z6006 u4 4) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z631,Z4654,Z631,Z631⟩,⟨(R u65 Z1698 65),(R (R Z5212 u22 22) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u110 110),(R (R Z5610 u32 32) u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3712,(R (R Z6726 u4 4) u68 68),Z3712,Z3712⟩⟩,⟨⟨Z804,(R Z4799 u76 76),Z804,Z804⟩,⟨(R Z1869 u68 68),(R (R Z5294 u22 22) u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2716 u84 84),(R Z5709 u106 106),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z3983 u22 22) u76 76),(R (R Z6821 u4 4) u68 68),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4274 u90 90) u106 106),Z7088,(R Z87 u68 68)⟩,⟨(R u57 Z1242 57),(R Z4926 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,Z5826,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z421 65),(R Z4515 u106 106),(R Z7760 u28 28),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z5007,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),Z5525,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3471,Z6134,Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4714 u117 117),Z663,Z663⟩,⟨Z1739,(R (R Z5235 u22 22) u32 32),Z1739,Z1739⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5630 u32 32),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3776,(R (R Z6745 u4 4) u68 68),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z847 65),(R Z4824 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5319 u90 90),Z1925,Z1925⟩,⟨(R u56 Z2828 56),Z5730,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z4011 u76 76) u106 106),(R (R Z6853 u4 4) u68 68),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R Z7225 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R Z4944 u90 90),Z1358,Z1358⟩,⟨Z2202,(R Z5445 u107 107),Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),Z5855,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4562 u106 106),Z7829,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1591,(R (R Z5028 u107 107) u127 127),Z1591,Z1591⟩,⟨Z2407,(R (R Z5550 u106 106) u127 127),Z2407,Z2407⟩,⟨Z3569,Z6292,Z3569,Z3569⟩⟩,⟨⟨(R Z704 u110 110),(R Z4746 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1773,(R Z5252 u22 22),Z1773,Z1773⟩,⟨Z2629,(R Z5662 u127 127),Z2629,Z2629⟩,⟨Z3828,(R (R (R Z6762 u4 4) u52 52) u68 68),Z3828,Z3828⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4842 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,(R (R Z5347 u32 32) u90 90),Z1966,Z1966⟩,⟨(R u57 Z2947 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4068,(R (R (R Z6872 u4 4) u52 52) u68 68),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4195 u22 22),Z6975,(R u65 Z20 65)⟩,⟨Z1054,(R (R (R Z4867 u76 76) u106 106) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z5777 u106 106),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4430 u32 32) u106 106),Z7394,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1392,Z4971,Z1392,Z1392⟩,⟨Z2254,(R (R Z5477 u107 107) u117 117),Z2254,Z2254⟩,⟨Z3372,(R (R Z5978 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4603 u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1659,(R (R Z5196 u22 22) u90 90),Z1659,Z1659⟩,⟨Z2485,(R (R Z5597 u32 32) u127 127),Z2485,Z2485⟩,⟨Z3653,(R Z6694 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4786 u32 32) u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,(R (R Z5277 u22 22) u107 107),Z1846,Z1846⟩,⟨Z2660,Z5687,Z2660,Z2660⟩,⟨Z3882,(R (R Z6801 u4 4) u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4246 u22 22),Z7040,(R u1 Z40 1)⟩,⟨(R Z1126 u88 88),(R Z4892 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2061,(R Z5391 u90 90),Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5803 u107 107) u117 117),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4469,(R Z7734 u28 28),(R u71 Z362 71)⟩,⟨Z1484,(R Z4992 u106 106),Z1484,Z1484⟩,⟨Z2295,(R (R Z5511 u32 32) u106 106),Z2295,Z2295⟩,⟨Z3425,(R (R Z6014 u4 4) u68 68),Z3425,Z3425⟩⟩,⟨⟨Z641,Z4666,Z641,Z641⟩,⟨(R u65 Z1704 65),(R Z5216 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z5615 u32 32) u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R (R Z6732 u4 4) u68 68),Z3718,Z3718⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4803 u76 76) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1888,(R Z5301 u22 22),Z1888,Z1888⟩,⟨Z2738,(R (R Z5713 u106 106) u117 117),Z2738,Z2738⟩,⟨(R Z3993 u76 76),(R (R (R Z6839 u4 4) u28 28) u68 68),(R Z3993 u76 76),(R Z3993 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4286 u90 90),(R Z7129 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),(R Z4931 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5425,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5833 u117 117),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4523,(R Z7765 u28 28),(R u65 Z428 65)⟩,⟨Z1566,(R (R Z5012 u106 106) u107 107),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5531 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3505,Z6172,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4731 u127 127),Z680,Z680⟩,⟨Z1751,(R (R Z5239 u22 22) u32 32),Z1751,Z1751⟩,⟨Z2590,(R Z5641 u32 32),Z2590,Z2590⟩,⟨Z3784,(R (R Z6749 u4 4) u68 68),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4828 u32 32) u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z5327 u32 32) u90 90),Z1931,Z1931⟩,⟨Z2839,(R Z5734 u117 117),Z2839,Z2839⟩,⟨(R Z4022 u76 76),(R (R Z6858 u4 4) u68 68),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z4334 u107 107),(R Z7252 u28 28),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1365 u28 28),(R (R Z4948 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z5452,Z2209,Z2209⟩,⟨(R u126 Z3302 126),(R Z5862 u127 127),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z499,(R Z4569 u106 106),Z7845,Z499⟩,⟨(R Z1603 u127 127),Z5034,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2418,Z5560,Z2418,Z2418⟩,⟨Z3575,Z6384,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R (R Z5257 u22 22) u127 127),Z1790,Z1790⟩,⟨(R Z2635 u52 52),(R Z5666 u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,(R (R Z6772 u4 4) u68 68),Z3835,Z3835⟩⟩,⟨⟨(R u20 Z926 20),(R Z4847 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1974 u110 110),(R (R Z5353 u90 90) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4079,(R (R Z6877 u4 4) u68 68),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4210 u22 22),(R Z6993 u28 28),(R u65 Z24 65)⟩,⟨(R Z1073 u117 117),(R (R Z4871 u76 76) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),(R (R Z5377 u90 90) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R (R Z5782 u106 106) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4437 u32 32),Z7494,(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4979 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2258,(R Z5487 u127 127),Z2258,Z2258⟩,⟨Z3378,(R (R (R Z5990 u4 4) u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R Z4619 u107 107) u127 127),Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R Z5200 u22 22) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,(R Z5601 u32 32),Z2490,Z2490⟩,⟨Z3665,(R (R Z6715 u4 4) u68 68),Z3665,Z3665⟩⟩,⟨⟨(R Z780 u8 8),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1855,(R (R (R Z5281 u22 22) u107 107) u117 117),Z1855,Z1855⟩,⟨Z2664,Z5696,Z2664,Z2664⟩,⟨Z3886,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4258 u90 90),Z7050,(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R (R Z4897 u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R (R Z5399 u90 90) u117 117),Z2074,Z2074⟩,⟨Z3105,(R Z5809 u107 107),Z3105,Z3105⟩⟩,⟨⟨Z387,(R Z4475 u106 106),(R Z7744 u28 28),Z387⟩,⟨Z1495,Z4997,Z1495,Z1495⟩,⟨Z2306,(R Z5516 u32 32),Z2306,Z2306⟩,⟨Z3437,(R (R (R Z6022 u4 4) u52 52) u68 68),Z3437,Z3437⟩⟩,⟨⟨Z649,Z4686,Z649,Z649⟩,⟨Z1723,(R Z5223 u22 22),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R (R Z5620 u32 32) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z6736 u4 4) u68 68),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),(R Z4814 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R (R Z5306 u22 22) u127 127),Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5718 u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z3997 u32 32) u76 76),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4306 u90 90),(R Z7136 u28 28),Z194⟩,⟨(R u121 Z1280 121),(R (R Z4936 u22 22) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R Z5435 u32 32),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3199 126),(R Z5839 u117 117),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,(R Z4539 u117 117),(R Z7774 u52 52),Z440⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5016 u106 106),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5538 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3519,(R Z6196 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z689,(R Z4737 u76 76),Z689,Z689⟩,⟨(R Z1760 u106 106),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R (R Z5646 u32 32) u127 127),Z2602,Z2602⟩,⟨Z3801,(R (R (R Z6754 u4 4) u28 28) u68 68),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4832 u32 32) u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1951,(R (R Z5336 u90 90) u117 117),Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),Z5741,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z6863 u4 4) u68 68),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z288,Z4379,Z7258,Z288⟩,⟨Z1372,Z4955,Z1372,Z1372⟩,⟨Z2242,Z5457,Z2242,Z2242⟩,⟨Z3318,(R (R Z5954 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z515,(R (R Z4575 u106 106) u117 117),Z515,Z515⟩,⟨Z1635,(R Z5038 u117 117),Z1635,Z1635⟩,⟨Z2429,Z5570,Z2429,Z2429⟩,⟨Z3596,Z6432,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4773 u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z5262 u22 22),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2643,(R (R Z5671 u106 106) u127 127),Z2643,Z2643⟩,⟨Z3858,(R (R Z6780 u4 4) u68 68),Z3858,Z3858⟩⟩,⟨⟨(R Z964 u84 84),(R Z4851 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5357 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z5762 u106 106),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4086 u107 107),(R (R (R Z6881 u4 4) u52 52) u68 68),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4108 u117 117),Z6910,(R u1 Z6 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u7 Z1993 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z5768 u106 106),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,(R Z4407 u117 117),Z7277,Z293⟩,⟨Z1377,Z4960,Z1377,Z1377⟩,⟨Z2247,(R Z5466 u106 106),Z2247,Z2247⟩,⟨Z3324,(R (R Z5964 u4 4) u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4586 u106 106) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1651,(R Z5046 u127 127),Z1651,Z1651⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5588 u32 32) u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3620,Z6484,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4778 u22 22) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R (R Z5269 u22 22) u106 106),Z1820,Z1820⟩,⟨Z2648,(R (R Z5676 u107 107) u117 117),Z2648,Z2648⟩,⟨Z3863,(R (R Z6789 u4 4) u68 68),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4218 u22 22) u107 107),Z7018,(R u65 Z29 65)⟩,⟨Z1110,(R (R Z4879 u76 76) u117 117),Z1110,Z1110⟩,⟨(R u56 Z2036 56),(R (R Z5383 u90 90) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3034 57),(R Z5791 u107 107),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4450 u32 32),(R (R Z7595 u28 28) u52 52),(R u71 Z327 71)⟩,⟨Z1447,(R Z4984 u32 32),Z1447,Z1447⟩,⟨Z2285,Z5501,Z2285,Z2285⟩,⟨Z3386,(R (R Z6000 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z626,(R Z4647 u127 127),Z626,Z626⟩,⟨(R u65 Z1692 65),(R (R Z5209 u22 22) u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R (R Z5607 u32 32) u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3690,(R (R Z6723 u4 4) u68 68),Z3690,Z3690⟩⟩,⟨⟨Z798,(R (R (R Z4795 u76 76) u90 90) u117 117),Z798,Z798⟩,⟨(R Z1866 u68 68),(R Z5290 u22 22),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2706,(R Z5703 u117 117),Z2706,Z2706⟩,⟨(R Z3974 u76 76),(R (R Z6815 u4 4) u68 68),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4265 u90 90),Z7081,(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),(R Z4923 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2082 u120 120),(R (R Z5408 u90 90) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3116,Z5821,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z402 1),Z4486,(R Z7753 u28 28),(R u1 Z402 1)⟩,⟨(R u126 Z1530 126),Z5004,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z5522 u106 106),Z2336,Z2336⟩,⟨Z3447,Z6080,Z3447,Z3447⟩⟩,⟨⟨Z654,Z4703,Z654,Z654⟩,⟨Z1734,(R Z5228 u22 22),Z1734,Z1734⟩,⟨Z2560,(R Z5626 u32 32),Z2560,Z2560⟩,⟨Z3759,(R (R Z6742 u4 4) u68 68),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R Z4820 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R Z5315 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,Z5726,Z2825,Z2825⟩,⟨(R Z4003 u76 76),(R (R Z6848 u4 4) u68 68),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4318 u32 32),Z7169,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4941 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R (R Z5442 u32 32) u127 127),Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z5848 u117 117),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z462,(R (R Z4554 u106 106) u107 107),Z7812,Z462⟩,⟨Z1584,(R Z5023 u107 107),Z1584,Z1584⟩,⟨Z2401,(R Z5545 u106 106),Z2401,Z2401⟩,⟨Z3564,Z6248,Z3564,Z3564⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4742 u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1765,(R (R Z5249 u22 22) u107 107),Z1765,Z1765⟩,⟨Z2611,Z5656,Z2611,Z2611⟩,⟨Z3823,(R (R Z6759 u4 4) u68 68),Z3823,Z3823⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4838 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1960,(R (R (R Z5343 u32 32) u90 90) u107 107),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z5748 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4060 u90 90),(R (R Z6868 u4 4) u68 68),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4189 u22 22) u90 90),Z6920,(R u1 Z17 1)⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z4863 u76 76) u106 106),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u71 Z2007 71),(R (R Z5369 u90 90) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5773 u106 106) u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z297,(R Z4424 u32 32),(R Z7290 u52 52),Z297⟩,⟨Z1389,Z4968,Z1389,Z1389⟩,⟨Z2251,(R (R Z5472 u106 106) u127 127),Z2251,Z2251⟩,⟨Z3335,(R (R Z5972 u4 4) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z553,(R Z4595 u107 107),Z553,Z553⟩,⟨(R Z1656 u88 88),(R (R Z5193 u22 22) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2459,(R Z5593 u32 32),Z2459,Z2459⟩,⟨Z3645,Z6652,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4783 u22 22) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R (R Z5273 u22 22) u106 106) u117 117),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2657,(R Z5683 u117 117),Z2657,Z2657⟩,⟨Z3875,(R (R (R Z6796 u4 4) u28 28) u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4234 u22 22),Z7035,(R u65 Z33 65)⟩,⟨(R Z1123 u88 88),(R Z4884 u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2052 u8 8),(R (R Z5388 u90 90) u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z5800 u107 107),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4463 u32 32),(R Z7628 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4989 u32 32),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5508 u127 127),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3415,(R (R Z6008 u4 4) u68 68),Z3415,Z3415⟩⟩,⟨⟨Z632,Z4655,Z632,Z632⟩,⟨(R u65 Z1700 65),(R (R Z5213 u22 22) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u110 110),(R (R Z5611 u32 32) u106 106),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3713,(R (R Z6727 u4 4) u68 68),Z3713,Z3713⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4800 u32 32) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1870 u68 68),(R Z5296 u22 22),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5710 u106 106),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z6822 u4 4) u68 68),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4275 u90 90) u106 106),Z7091,Z88⟩,⟨(R u57 Z1244 57),(R (R Z4927 u22 22) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),(R (R Z5417 u90 90) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3120,(R Z5827 u127 127),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z422 65),(R Z4518 u107 107),(R Z7762 u28 28),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z5008 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2345 u110 110),Z5526,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3472,Z6150,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z665 46),(R Z4715 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1741,(R (R Z5236 u22 22) u32 32),Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5631 u32 32) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3778,(R (R (R Z6746 u4 4) u52 52) u68 68),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4825 u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1926 46),(R Z5321 u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2830 56),(R Z5731 u127 127),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z4012 u76 76) u106 106),(R (R (R Z6854 u4 4) u52 52) u68 68),(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨Z247,Z4323,(R Z7248 u28 28),Z247⟩,⟨Z1361,(R Z4945 u90 90),Z1361,Z1361⟩,⟨Z2204,Z5446,Z2204,Z2204⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5856 u127 127),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4565 u106 106),(R Z7830 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1600,Z5029,Z1600,Z1600⟩,⟨Z2413,(R Z5551 u107 107),Z2413,Z2413⟩,⟨Z3570,Z6304,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z4747 u76 76) u117 117),Z705,Z705⟩,⟨Z1779,(R Z5253 u22 22),Z1779,Z1779⟩,⟨Z2632,(R (R Z5663 u106 106) u107 107),Z2632,Z2632⟩,⟨Z3829,(R (R Z6764 u4 4) u68 68),Z3829,Z3829⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4843 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,(R (R (R Z5348 u32 32) u90 90) u117 117),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5754 u106 106) u107 107),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4071 u32 32),(R (R Z6874 u4 4) u68 68),(R Z4071 u32 32),(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4198 u22 22),Z6976,(R u65 Z21 65)⟩,⟨Z1060,(R (R Z4868 u76 76) u107 107),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R (R Z5374 u90 90) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z5778 u106 106) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4431 u32 32) u106 106),(R Z7445 u28 28),(R u71 Z318 71)⟩,⟨Z1393,Z4972,Z1393,Z1393⟩,⟨Z2255,(R Z5479 u107 107),Z2255,Z2255⟩,⟨Z3373,(R (R Z5980 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4607 u107 107) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u1 Z1663 1),(R (R Z5197 u22 22) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2486,(R (R Z5598 u32 32) u106 106),Z2486,Z2486⟩,⟨Z3656,Z6708,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4787 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1847,(R (R Z5278 u22 22) u107 107),Z1847,Z1847⟩,⟨Z2661,(R Z5689 u117 117),Z2661,Z2661⟩,⟨Z3883,(R (R Z6802 u4 4) u68 68),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4247 u22 22),Z7041,(R u1 Z41 1)⟩,⟨Z1127,(R (R Z4893 u76 76) u127 127),Z1127,Z1127⟩,⟨Z2067,(R (R Z5393 u90 90) u117 117),Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5805 u107 107),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4471,(R Z7737 u28 28),(R u71 Z364 71)⟩,⟨Z1485,(R Z4993 u107 107),Z1485,Z1485⟩,⟨(R u46 Z2297 46),(R (R Z5512 u32 32) u107 107),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,(R (R Z6016 u4 4) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z644,(R Z4670 u127 127),Z644,Z644⟩,⟨Z1706,(R (R Z5218 u22 22) u117 117),Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R (R (R Z5616 u32 32) u106 106) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R (R Z6733 u4 4) u68 68),Z3719,Z3719⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4804 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1893,(R (R Z5302 u22 22) u127 127),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5715 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3994 u76 76),(R (R (R Z6840 u4 4) u28 28) u68 68),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4294 u90 90),(R Z7130 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z4932 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5431 u32 32),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z5834 u117 117) u127 127),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4529,(R (R Z7766 u28 28) u52 52),(R u65 Z430 65)⟩,⟨Z1569,(R Z5013 u106 106),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5532 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3506,Z6176,Z3506,Z3506⟩⟩,⟨⟨Z681,(R (R Z4734 u22 22) u76 76),Z681,Z681⟩,⟨Z1754,(R (R Z5240 u22 22) u32 32),Z1754,Z1754⟩,⟨Z2596,(R (R Z5642 u32 32) u127 127),Z2596,Z2596⟩,⟨Z3786,(R (R Z6750 u4 4) u68 68),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 Z1935 46),(R Z5328 u90 90),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z5736,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4026 u76 76),(R (R Z6859 u4 4) u68 68),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),Z4342,(R Z7253 u28 28),(R (R Z271 u8 8) u22 22)⟩,⟨Z1368,(R Z4950 u90 90),Z1368,Z1368⟩,⟨Z2210,(R Z5453 u127 127),Z2210,Z2210⟩,⟨(R u126 Z3303 126),(R Z5864 u117 117),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z500,(R Z4570 u106 106),Z7847,Z500⟩,⟨(R Z1604 u127 127),(R Z5035 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2420,(R Z5562 u117 117),Z2420,Z2420⟩,⟨Z3589,Z6400,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4770 u22 22) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R (R Z5258 u22 22) u106 106),Z1791,Z1791⟩,⟨(R Z2637 u52 52),(R Z5667 u106 106),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3837,(R (R Z6775 u4 4) u68 68),Z3837,Z3837⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4848 u76 76) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1975 u110 110),(R (R Z5354 u90 90) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4082 u106 106),(R (R Z6878 u4 4) u68 68),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4211 u22 22),(R Z6997 u28 28),(R u65 Z25 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R (R Z5784 u106 106) u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4442 u32 32),Z7497,(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4980 u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2259,Z5488,Z2259,Z2259⟩,⟨Z3380,(R (R (R Z5992 u4 4) u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z620,Z4627,Z620,Z620⟩,⟨(R u1 Z1674 1),(R (R Z5201 u22 22) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2497,(R Z5602 u32 32),Z2497,Z2497⟩,⟨Z3666,(R (R Z6716 u4 4) u68 68),Z3666,Z3666⟩⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R (R Z4791 u76 76) u90 90),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1856,(R (R (R Z5284 u22 22) u107 107) u127 127),Z1856,Z1856⟩,⟨Z2665,(R Z5697 u127 127),Z2665,Z2665⟩,⟨(R Z3895 u76 76),(R (R Z6810 u4 4) u68 68),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4260 u90 90),(R Z7051 u52 52),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),(R (R Z4899 u76 76) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R Z5401 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3106,(R (R Z5810 u107 107) u127 127),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),(R Z4477 u107 107),(R Z7747 u28 28),(R u1 Z389 1)⟩,⟨Z1496,(R Z4998 u117 117),Z1496,Z1496⟩,⟨Z2310,(R (R Z5517 u32 32) u117 117),Z2310,Z2310⟩,⟨Z3441,(R (R (R Z6024 u4 4) u52 52) u68 68),Z3441,Z3441⟩⟩,⟨⟨Z650,Z4687,Z650,Z650⟩,⟨Z1724,(R Z5224 u22 22),Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R (R (R Z5621 u32 32) u107 107) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3753,(R (R (R Z6738 u4 4) u28 28) u68 68),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z823 1),(R Z4815 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R (R Z5308 u22 22) u117 117),Z1908,Z1908⟩,⟨(R u126 Z2815 126),(R Z5720 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3998 u32 32) u76 76),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4307 u90 90),Z7155,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1282 u90 90),(R Z4937 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2154 46),(R Z5437 u32 32),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3201 126),Z5841,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z452,Z4547,Z7778,Z452⟩,⟨(R Z1579 u23 23),(R (R Z5017 u106 106) u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5541 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3521,Z6212,Z3521,Z3521⟩⟩,⟨⟨Z690,(R (R Z4738 u32 32) u76 76),Z690,Z690⟩,⟨Z1761,(R (R Z5245 u22 22) u32 32),Z1761,Z1761⟩,⟨Z2605,(R (R Z5648 u32 32) u117 117),Z2605,Z2605⟩,⟨Z3803,(R (R Z6755 u4 4) u68 68),Z3803,Z3803⟩⟩,⟨⟨Z873,(R (R Z4833 u32 32) u76 76),Z873,Z873⟩,⟨Z1953,(R (R Z5339 u90 90) u127 127),Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5742 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4054 u22 22),(R (R Z6864 u4 4) u68 68),(R Z4054 u22 22),(R Z4054 u22 22)⟩⟩⟩,⟨⟨⟨Z289,(R Z4382 u106 106),Z7261,Z289⟩,⟨Z1373,(R Z4956 u106 106),Z1373,Z1373⟩,⟨Z2243,(R Z5460 u117 117),Z2243,Z2243⟩,⟨Z3319,(R (R Z5956 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z519,(R (R Z4576 u106 106) u117 117),Z519,Z519⟩,⟨Z1638,Z5040,Z1638,Z1638⟩,⟨Z2431,Z5575,Z2431,Z2431⟩,⟨Z3610,Z6448,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),(R (R Z5264 u22 22) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2644,(R Z5672 u107 107),Z2644,Z2644⟩,⟨Z3859,(R (R (R Z6783 u4 4) u28 28) u68 68),Z3859,Z3859⟩⟩,⟨⟨(R Z966 u84 84),(R Z4852 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z5763 u106 106),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4088 u107 107),(R (R (R Z6883 u4 4) u52 52) u68 68),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4115,Z6916,(R u1 Z11 1)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R Z4860 u76 76) u106 106),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5365 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z5769 u106 106),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,Z4415,(R Z7285 u52 52),Z294⟩,⟨Z1378,(R Z4965 u127 127),Z1378,Z1378⟩,⟨Z2248,(R Z5467 u106 106),Z2248,Z2248⟩,⟨Z3325,(R (R Z5966 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4587 u106 106) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1653 u88 88),Z5049,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5589 u32 32) u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3635,(R Z6568 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4779 u22 22) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,(R (R Z5270 u22 22) u106 106),Z1823,Z1823⟩,⟨Z2649,(R Z5678 u107 107),Z2649,Z2649⟩,⟨Z3864,(R (R Z6790 u4 4) u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4223 u22 22),Z7019,(R u65 Z30 65)⟩,⟨Z1112,(R Z4881 u76 76),Z1112,Z1112⟩,⟨(R u56 Z2042 56),(R (R Z5384 u90 90) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3046 121),(R (R Z5795 u107 107) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4451 u32 32),(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨Z1458,(R Z4985 u32 32),Z1458,Z1458⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5502 u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3388,(R (R Z6002 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨Z628,Z4650,Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z5210 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u110 110),(R (R (R Z5608 u32 32) u106 106) u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3696,(R (R Z6724 u4 4) u68 68),Z3696,Z3696⟩⟩,⟨⟨Z799,(R (R Z4797 u76 76) u90 90),Z799,Z799⟩,⟨(R Z1867 u68 68),(R (R Z5291 u22 22) u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5704 u117 117) u127 127),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z3976 u76 76),(R (R (R Z6816 u4 4) u52 52) u68 68),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4266 u90 90),Z7082,(R u65 Z70 65)⟩,⟨Z1235,(R (R Z4924 u22 22) u32 32),Z1235,Z1235⟩,⟨Z2083,(R Z5410 u90 90),Z2083,Z2083⟩,⟨Z3117,(R Z5822 u127 127),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z415 65),Z4491,(R Z7758 u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z5005,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z5523 u107 107),Z2339,Z2339⟩,⟨Z3469,Z6120,Z3469,Z3469⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1735,(R (R Z5231 u22 22) u117 117),Z1735,Z1735⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5627 u32 32),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R (R Z6743 u4 4) u68 68),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R Z4821 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R (R Z5317 u90 90) u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2826 56),Z5727,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4006 u76 76),(R (R Z6849 u4 4) u68 68),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4319 u32 32),(R Z7172 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R (R Z4942 u90 90) u106 106),Z1341,Z1341⟩,⟨Z2198,Z5443,Z2198,Z2198⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z5852 u127 127),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4555 u106 106) u107 107),(R Z7815 u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨Z1585,(R Z5024 u107 107),Z1585,Z1585⟩,⟨Z2402,(R (R Z5547 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3566,Z6268,Z3566,Z3566⟩⟩,⟨⟨(R Z702 u110 110),(R Z4743 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1768,(R Z5250 u22 22),Z1768,Z1768⟩,⟨Z2612,(R Z5659 u117 117),Z2612,Z2612⟩,⟨Z3826,(R (R Z6760 u4 4) u68 68),Z3826,Z3826⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4839 u76 76) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1962,(R (R Z5344 u32 32) u90 90),Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R (R Z5749 u117 117) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4062,(R (R Z6869 u4 4) u68 68),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4190 u22 22) u90 90),Z6968,(R u1 Z18 1)⟩,⟨(R Z1049 u23 23),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2010 71),(R Z5371 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5774 u106 106),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z298,(R Z4427 u32 32),(R Z7292 u52 52),Z298⟩,⟨Z1390,(R Z4969 u106 106),Z1390,Z1390⟩,⟨Z2252,(R Z5475 u107 107),Z2252,Z2252⟩,⟨Z3337,(R (R Z5974 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z559,(R Z4598 u107 107),Z559,Z559⟩,⟨(R Z1657 u88 88),(R (R Z5194 u22 22) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2463,(R (R Z5594 u32 32) u117 117),Z2463,Z2463⟩,⟨Z3647,Z6664,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4784 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5275 u22 22) u106 106),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2658,Z5685,Z2658,Z2658⟩,⟨Z3880,(R (R Z6798 u4 4) u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4235 u22 22),Z7037,(R u65 Z34 65)⟩,⟨(R Z1124 u88 88),(R Z4887 u76 76),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2057,(R (R (R Z5389 u90 90) u107 107) u127 127),Z2057,Z2057⟩,⟨Z3071,(R (R Z5801 u107 107) u127 127),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4466 u32 32) u127 127),(R Z7630 u52 52),(R u71 Z332 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4990 u32 32) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5509 u32 32),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,(R (R Z6010 u4 4) u68 68),Z3422,Z3422⟩⟩,⟨⟨Z635,(R Z4658 u117 117),Z635,Z635⟩,⟨(R u65 Z1701 65),(R Z5214 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R (R Z5612 u32 32) u106 106),Z2507,Z2507⟩,⟨Z3715,(R (R (R Z6729 u4 4) u52 52) u68 68),Z3715,Z3715⟩⟩,⟨⟨(R Z806 u76 76),(R Z4801 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R (R Z5297 u22 22) u127 127),Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5711 u106 106),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3988 u76 76) u90 90),(R (R Z6823 u4 4) u68 68),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4276 u90 90) u106 106),(R Z7093 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1245 57),(R Z4929 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z5419,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,Z5830,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z424 65),(R Z4519 u107 107),(R Z7763 u28 28),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),Z5010,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u110 110),(R Z5528 u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,Z6158,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4719 u117 117) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1744,(R (R (R Z5237 u22 22) u32 32) u106 106),Z1744,Z1744⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5638 u32 32),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R (R Z6747 u4 4) u68 68),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4826 u32 32) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z5323 u90 90) u117 117),Z1928,Z1928⟩,⟨(R u56 Z2833 56),Z5732,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z6856 u4 4) u68 68),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4330 u106 106),(R Z7249 u28 28),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1363 u28 28),(R Z4946 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z5448,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5858 u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4566 u106 106),(R Z7832 u52 52),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1601 u127 127),Z5030,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2415,(R Z5554 u107 107),Z2415,Z2415⟩,⟨Z3572,Z6316,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R Z4749 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5254 u22 22) u117 117),Z1787,Z1787⟩,⟨Z2633,(R Z5664 u106 106),Z2633,Z2633⟩,⟨Z3830,(R (R Z6767 u4 4) u68 68),Z3830,Z3830⟩⟩,⟨⟨Z917,(R Z4844 u76 76),Z917,Z917⟩,⟨(R Z1971 u110 110),(R (R (R Z5351 u32 32) u90 90) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2949 121),(R (R Z5755 u106 106) u107 107),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4073,(R (R Z6875 u4 4) u68 68),Z4073,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4199 u22 22),Z6977,(R u65 Z22 65)⟩,⟨Z1070,(R (R Z4869 u76 76) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R (R Z5375 u90 90) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R (R Z5779 u106 106) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4434 u32 32) u107 107),(R (R Z7451 u28 28) u52 52),(R u71 Z319 71)⟩,⟨Z1427,Z4973,Z1427,Z1427⟩,⟨Z2256,(R (R Z5480 u107 107) u127 127),Z2256,Z2256⟩,⟨Z3375,(R (R Z5982 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4614 u107 107),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R (R Z5599 u32 32) u107 107),Z2487,Z2487⟩,⟨Z3658,(R (R Z6713 u4 4) u68 68),Z3658,Z3658⟩⟩,⟨⟨Z758,(R (R Z4788 u76 76) u90 90),Z758,Z758⟩,⟨Z1849,(R (R Z5279 u22 22) u107 107),Z1849,Z1849⟩,⟨Z2662,Z5691,Z2662,Z2662⟩,⟨Z3884,(R (R (R Z6804 u4 4) u52 52) u68 68),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4252 u22 22) u127 127),(R Z7043 u28 28),(R u1 Z42 1)⟩,⟨(R Z1128 u88 88),(R (R Z4894 u76 76) u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2069,(R (R Z5396 u90 90) u127 127),Z2069,Z2069⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5806 u107 107) u127 127),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4473 u106 106),(R Z7738 u28 28),(R u71 Z369 71)⟩,⟨Z1487,Z4994,Z1487,Z1487⟩,⟨(R u46 Z2299 46),(R Z5513 u32 32),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,(R (R Z6018 u4 4) u68 68),Z3430,Z3430⟩⟩,⟨⟨Z646,(R Z4671 u127 127),Z646,Z646⟩,⟨Z1712,(R (R Z5221 u22 22) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R (R Z5617 u32 32) u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3721,(R (R Z6734 u4 4) u68 68),Z3721,Z3721⟩⟩,⟨⟨Z811,(R Z4807 u76 76),Z811,Z811⟩,⟨Z1894,(R (R Z5303 u22 22) u117 117),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5716 u106 106) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3995 u76 76),(R (R (R Z6841 u4 4) u28 28) u68 68),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4298 u90 90) u117 117),(R Z7133 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z4933 u22 22) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2141 46),(R (R Z5433 u32 32) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3195 126),(R Z5837 u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4531,(R Z7767 u28 28),(R u65 Z431 65)⟩,⟨Z1572,(R Z5014 u106 106),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5535,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3509,Z6184,Z3509,Z3509⟩⟩,⟨⟨Z683,(R (R Z4735 u76 76) u90 90),Z683,Z683⟩,⟨Z1757,(R (R Z5241 u22 22) u32 32),Z1757,Z1757⟩,⟨Z2598,(R (R Z5643 u32 32) u117 117),Z2598,Z2598⟩,⟨Z3787,(R (R Z6751 u4 4) u68 68),Z3787,Z3787⟩⟩,⟨⟨Z859,(R (R Z4830 u32 32) u76 76),Z859,Z859⟩,⟨Z1937,(R (R Z5330 u90 90) u106 106),Z1937,Z1937⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5737 u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4030 u76 76),(R (R (R Z6861 u4 4) u52 52) u68 68),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z284,Z4350,(R Z7254 u28 28),Z284⟩,⟨Z1369,(R (R Z4951 u90 90) u127 127),Z1369,Z1369⟩,⟨Z2212,(R Z5454 u106 106),Z2212,Z2212⟩,⟨(R u126 Z3306 126),(R Z5868 u127 127),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z503,(R Z4571 u106 106),(R Z7851 u52 52),Z503⟩,⟨(R Z1605 u127 127),Z5036,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2423,(R Z5565 u127 127),Z2423,Z2423⟩,⟨Z3591,Z6416,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R (R Z5259 u22 22) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2638 u52 52),(R (R Z5668 u106 106) u117 117),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3841,(R (R (R Z6777 u4 4) u52 52) u68 68),Z3841,Z3841⟩⟩,⟨⟨Z958,(R (R Z4849 u76 76) u106 106),Z958,Z958⟩,⟨(R Z1976 u110 110),(R Z5355 u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4083 u106 106),(R (R (R Z6879 u4 4) u52 52) u68 68),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4213 u22 22) u106 106),(R Z7000 u28 28),(R u65 Z26 65)⟩,⟨(R Z1075 u117 117),(R (R Z4874 u76 76) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5380 u90 90) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4445 u32 32),(R Z7544 u52 52),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4981 u32 32) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2260,Z5492,Z2260,Z2260⟩,⟨Z3382,(R (R Z5994 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z621,Z4631,Z621,Z621⟩,⟨(R u1 Z1675 1),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,(R Z5603 u32 32),Z2498,Z2498⟩,⟨Z3668,(R (R Z6717 u4 4) u68 68),Z3668,Z3668⟩⟩,⟨⟨Z787,(R (R Z4792 u76 76) u90 90),Z787,Z787⟩,⟨Z1858,(R Z5285 u22 22),Z1858,Z1858⟩,⟨Z2694,(R Z5698 u117 117),Z2694,Z2694⟩,⟨(R Z3907 u22 22),(R (R Z6811 u4 4) u68 68),(R Z3907 u22 22),(R Z3907 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4261 u32 32) u90 90),Z7067,(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R (R Z5402 u90 90) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3107,(R (R (R Z5813 u107 107) u117 117) u127 127),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z392 1),(R Z4478 u107 107),(R Z7750 u28 28),(R u1 Z392 1)⟩,⟨Z1497,Z5000,Z1497,Z1497⟩,⟨(R Z2321 u61 61),(R Z5519 u32 32),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R (R Z6026 u4 4) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z651,(R Z4690 u127 127),Z651,Z651⟩,⟨Z1726,(R (R Z5225 u22 22) u106 106),Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R (R Z5623 u32 32) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R (R Z6739 u4 4) u68 68),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4816 u76 76) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,(R (R (R Z5309 u22 22) u117 117) u127 127),Z1919,Z1919⟩,⟨(R u126 Z2816 126),(R (R Z5721 u107 107) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3999 u32 32) u76 76),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4310 u90 90) u127 127),(R Z7165 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4938 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z5438 u32 32),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3203 126),(R Z5842 u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z453,(R Z4549 u127 127),Z7779,Z453⟩,⟨Z1580,(R Z5019 u106 106),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5542 u106 106) u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3522,Z6224,Z3522,Z3522⟩⟩,⟨⟨Z692,(R Z4739 u76 76),Z692,Z692⟩,⟨(R Z1762 u106 106),(R (R (R Z5246 u22 22) u32 32) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,(R (R Z5652 u32 32) u127 127),Z2607,Z2607⟩,⟨Z3805,(R (R Z6756 u4 4) u68 68),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1954,(R (R Z5340 u32 32) u90 90),Z1954,Z1954⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z5743 u117 117),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨(R Z4055 u22 22),(R (R Z6865 u4 4) u68 68),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨Z290,(R Z4383 u106 106),Z7262,Z290⟩,⟨Z1374,(R Z4957 u107 107),Z1374,Z1374⟩,⟨Z2244,(R Z5463 u127 127),Z2244,Z2244⟩,⟨Z3320,(R (R Z5958 u4 4) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z540 u76 76),(R Z4582 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1639,(R Z5041 u127 127),Z1639,Z1639⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5577 u117 117),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3611,Z6468,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),(R Z5266 u22 22),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2645,(R Z5673 u107 107),Z2645,Z2645⟩,⟨Z3860,(R (R Z6785 u4 4) u68 68),Z3860,Z3860⟩⟩,⟨⟨(R Z967 u84 84),(R Z4853 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5361 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R (R Z5764 u106 106) u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4092,Z6900,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4119 u127 127),Z6918,(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4861 u76 76) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5366 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z5770 u106 106) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z295,(R Z4419 u127 127),Z7286,Z295⟩,⟨Z1384,(R Z4966 u32 32),Z1384,Z1384⟩,⟨Z2249,(R (R Z5469 u106 106) u117 117),Z2249,Z2249⟩,⟨Z3326,(R (R Z5968 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4590 u107 107),Z547,Z547⟩,⟨(R Z1654 u88 88),(R Z5050 u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2454,(R Z5590 u32 32),Z2454,Z2454⟩,⟨Z3641,Z6584,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4780 u22 22) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1829,(R (R Z5271 u22 22) u106 106),Z1829,Z1829⟩,⟨Z2652,(R (R Z5679 u107 107) u127 127),Z2652,Z2652⟩,⟨Z3866,(R (R (R Z6791 u4 4) u52 52) u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4230 u22 22),Z7021,(R u65 Z31 65)⟩,⟨Z1119,(R (R Z4882 u76 76) u127 127),Z1119,Z1119⟩,⟨(R u56 Z2044 56),(R (R Z5385 u90 90) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),(R Z5796 u107 107),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4455 u32 32) u117 117),(R Z7616 u52 52),(R u71 Z329 71)⟩,⟨Z1461,(R Z4986 u32 32),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5504 u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3390,(R (R Z6004 u4 4) u68 68),Z3390,Z3390⟩⟩,⟨⟨Z629,Z4652,Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5211 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u110 110),(R (R Z5609 u32 32) u106 106),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3708,(R (R Z6725 u4 4) u68 68),Z3708,Z3708⟩⟩,⟨⟨Z800,(R (R (R Z4798 u76 76) u90 90) u127 127),Z800,Z800⟩,⟨(R Z1868 u68 68),(R Z5292 u22 22),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5707 u127 127),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z3982 u22 22) u76 76),(R (R Z6817 u4 4) u68 68),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4271 u90 90),Z7086,(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R Z4925 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z5413 u90 90) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,(R Z5824 u117 117),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R Z7759 u28 28),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),Z5006,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u110 110),Z5524,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3470,(R Z6130 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z659 46),(R Z4707 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1737,(R Z5233 u22 22),Z1737,Z1737⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5628 u32 32) u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R (R Z6744 u4 4) u68 68),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4822 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5318 u90 90) u107 107),Z1924,Z1924⟩,⟨(R u56 Z2827 56),(R Z5728 u117 117),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨(R (R Z4010 u76 76) u106 106),(R (R Z6852 u4 4) u68 68),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4321,Z7202,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,(R (R Z4943 u90 90) u107 107),Z1355,Z1355⟩,⟨Z2200,(R Z5444 u106 106),Z2200,Z2200⟩,⟨Z3231,(R Z5853 u117 117),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4556 u106 106) u107 107),(R Z7817 u52 52),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1590,(R (R Z5025 u107 107) u117 117),Z1590,Z1590⟩,⟨Z2404,(R Z5549 u106 106),Z2404,Z2404⟩,⟨Z3568,Z6272,Z3568,Z3568⟩⟩,⟨⟨(R Z703 u110 110),(R Z4745 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1770,(R Z5251 u22 22),Z1770,Z1770⟩,⟨Z2613,Z5661,Z2613,Z2613⟩,⟨Z3827,(R (R Z6761 u4 4) u68 68),Z3827,Z3827⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4840 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,(R (R Z5346 u32 32) u90 90),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z5752 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4064,(R (R Z6870 u4 4) u68 68),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4191 u22 22) u90 90),Z6974,(R u65 Z19 65)⟩,⟨Z1051,(R (R Z4866 u76 76) u106 106),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R (R Z5372 u90 90) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z5775 u106 106) u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4429 u32 32) u106 106),(R Z7358 u28 28),(R u7 Z308 7)⟩,⟨Z1391,(R Z4970 u107 107),Z1391,Z1391⟩,⟨Z2253,(R Z5476 u107 107),Z2253,Z2253⟩,⟨Z3341,(R (R Z5976 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z569 u28 28),(R Z4602 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1658 u88 88),(R (R (R Z5195 u22 22) u32 32) u90 90),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2479 u64 64),(R Z5596 u32 32),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3651,Z6672,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1845,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1845,Z1845⟩,⟨Z2659,(R Z5686 u127 127),Z2659,Z2659⟩,⟨Z3881,(R (R Z6799 u4 4) u68 68),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4239 u22 22) u117 117),Z7039,Z35⟩,⟨(R Z1125 u88 88),(R (R Z4890 u76 76) u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2058,(R Z5390 u90 90),Z2058,Z2058⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5802 u107 107),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4467 u32 32) u127 127),(R Z7632 u52 52),(R u71 Z333 71)⟩,⟨Z1476,Z4991,Z1476,Z1476⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5510 u32 32),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3424,(R (R Z6012 u4 4) u68 68),Z3424,Z3424⟩⟩,⟨⟨Z638,(R Z4659 u117 117),Z638,Z638⟩,⟨(R u65 Z1703 65),(R Z5215 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R (R Z5613 u32 32) u106 106) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R (R Z6731 u4 4) u68 68),Z3716,Z3716⟩⟩,⟨⟨(R Z807 u76 76),(R Z4802 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1879,(R (R Z5299 u22 22) u117 117),Z1879,Z1879⟩,⟨Z2735,(R Z5712 u106 106),Z2735,Z2735⟩,⟨(R Z3990 u76 76),(R (R Z6825 u4 4) u68 68),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u90 90) u107 107),Z7103,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z4930 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5423,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3123,(R Z5831 u127 127),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z427 65),(R Z4520 u107 107),(R (R Z7764 u28 28) u52 52),(R u65 Z427 65)⟩,⟨Z1553,(R Z5011 u127 127),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5530,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,Z6166,Z3501,Z3501⟩⟩,⟨⟨Z679,(R Z4730 u127 127),Z679,Z679⟩,⟨Z1750,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1750,Z1750⟩,⟨Z2589,(R (R Z5639 u32 32) u117 117),Z2589,Z2589⟩,⟨Z3783,(R (R Z6748 u4 4) u68 68),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4827 u32 32) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u46 Z1929 46),(R (R Z5326 u90 90) u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2836,Z5733,Z2836,Z2836⟩,⟨(R Z4018 u76 76),(R (R Z6857 u4 4) u68 68),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4332 u106 106),(R Z7250 u28 28),(R Z269 u8 8)⟩,⟨(R Z1364 u28 28),(R Z4947 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2208,(R Z5450 u117 117),Z2208,Z2208⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z5859 u117 117) u127 127),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4567 u106 106),Z7839,Z493⟩,⟨(R Z1602 u127 127),(R Z5032 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2417,Z5559,Z2417,Z2417⟩,⟨Z3574,Z6340,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4750 u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5256 u22 22),Z1788,Z1788⟩,⟨(R Z2634 u52 52),(R Z5665 u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,(R (R (R Z6769 u4 4) u28 28) u68 68),Z3833,Z3833⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z4845 u76 76) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1972 u110 110),(R Z5352 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4074,(R (R (R Z6876 u4 4) u52 52) u68 68),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4204 u22 22) u32 32),Z6979,(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z4870 u76 76) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5376 u90 90) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z5781 u106 106),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4435 u32 32) u107 107),Z7492,(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4978 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2257,Z5482,Z2257,Z2257⟩,⟨Z3376,(R (R Z5984 u4 4) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4618 u107 107) u127 127),Z609,Z609⟩,⟨(R u1 Z1669 1),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,(R Z5600 u32 32),Z2489,Z2489⟩,⟨Z3663,(R (R Z6714 u4 4) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1850,(R (R Z5280 u22 22) u107 107),Z1850,Z1850⟩,⟨Z2663,(R Z5694 u117 117),Z2663,Z2663⟩,⟨Z3885,(R (R Z6805 u4 4) u68 68),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u90 90),Z7049,(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z4896 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z5397 u90 90),Z2071,Z2071⟩,⟨Z3102,(R (R Z5807 u107 107) u117 117),Z3102,Z3102⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4474 u106 106),(R Z7740 u28 28),(R (R Z386 u68 68) u88 88)⟩,⟨Z1490,Z4996,Z1490,Z1490⟩,⟨(R u46 Z2304 46),(R Z5515 u32 32),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3433,(R (R Z6020 u4 4) u68 68),Z3433,Z3433⟩⟩,⟨⟨Z647,(R Z4679 u117 117),Z647,Z647⟩,⟨Z1720,(R (R Z5222 u22 22) u32 32),Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R (R Z5619 u32 32) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R (R Z6735 u4 4) u68 68),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4813 u32 32) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z5305 u22 22),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5717 u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z3996 u76 76),(R (R (R Z6842 u4 4) u28 28) u68 68),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),(R Z7134 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1279 121),(R Z4935 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R (R Z5434 u32 32) u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3197 126),Z5838,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z436,Z4535,(R (R Z7768 u28 28) u52 52),Z436⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5015 u106 106),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5536,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3512,Z6188,Z3512,Z3512⟩⟩,⟨⟨Z686,(R Z4736 u76 76),Z686,Z686⟩,⟨(R Z1759 u106 106),(R (R Z5242 u22 22) u32 32),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2599,(R Z5645 u32 32),Z2599,Z2599⟩,⟨Z3789,(R (R Z6752 u4 4) u68 68),Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R Z4831 u32 32) u76 76),Z864,Z864⟩,⟨(R u46 Z1942 46),(R (R Z5331 u90 90) u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5739 u117 117),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4042 u76 76),(R (R Z6862 u4 4) u68 68),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨Z287,Z4363,(R Z7256 u28 28),Z287⟩,⟨Z1370,Z4954,Z1370,Z1370⟩,⟨Z2213,Z5456,Z2213,Z2213⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z514,(R (R Z4573 u106 106) u117 117),(R Z7852 u52 52),Z514⟩,⟨Z1633,Z5037,Z1633,Z1633⟩,⟨Z2426,Z5566,Z2426,Z2426⟩,⟨Z3593,Z6424,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4772 u22 22) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z5261 u22 22),Z1814,Z1814⟩,⟨Z2642,(R Z5670 u106 106),Z2642,Z2642⟩,⟨Z3854,(R (R Z6779 u4 4) u68 68),Z3854,Z3854⟩⟩,⟨⟨Z961,(R (R Z4850 u76 76) u107 107),Z961,Z961⟩,⟨Z1977,(R Z5356 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z5761 u106 106),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4084 u106 106),(R (R Z6880 u4 4) u68 68),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4215 u22 22) u106 106),Z7002,(R u65 Z27 65)⟩,⟨Z1108,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1108,Z1108⟩,⟨Z2024,(R (R (R Z5381 u90 90) u106 106) u127 127),Z2024,Z2024⟩,⟨(R u57 Z3032 57),(R (R Z5788 u106 106) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4446 u32 32),(R Z7593 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4982 u32 32) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2261,(R Z5493 u127 127),Z2261,Z2261⟩,⟨Z3384,(R (R Z5996 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z4635 u117 117),Z623,Z623⟩,⟨(R u1 Z1678 1),(R (R Z5206 u22 22) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2499,(R (R Z5604 u32 32) u117 117),Z2499,Z2499⟩,⟨Z3670,(R (R Z6718 u4 4) u68 68),Z3670,Z3670⟩⟩,⟨⟨Z788,(R (R Z4793 u76 76) u90 90),Z788,Z788⟩,⟨Z1861,(R Z5286 u22 22),Z1861,Z1861⟩,⟨Z2695,Z5700,Z2695,Z2695⟩,⟨Z3931,(R (R Z6813 u4 4) u68 68),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4262 u32 32) u90 90),Z7068,(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R (R Z4921 u22 22) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),(R (R Z5404 u90 90) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3114,Z5817,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z398 1),(R Z4479 u107 107),(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1498,(R Z5001 u127 127),Z1498,Z1498⟩,⟨Z2332,(R (R Z5520 u32 32) u127 127),Z2332,Z2332⟩,⟨Z3445,(R (R Z6028 u4 4) u68 68),Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4691 u127 127),Z652,Z652⟩,⟨Z1729,(R (R Z5226 u22 22) u107 107),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R (R (R Z5624 u32 32) u107 107) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R (R Z6740 u4 4) u68 68),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4817 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u117 117),(R (R Z5312 u22 22) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z5724 u107 107) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4001 u76 76),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R Z4001 u76 76),(R Z4001 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4311 u90 90) u127 127),Z7167,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4939 u32 32) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2193,(R (R Z5439 u32 32) u117 117),Z2193,Z2193⟩,⟨(R u126 Z3204 126),Z5845,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R Z4551 u127 127),Z7790,Z456⟩,⟨Z1581,(R (R Z5020 u106 106) u127 127),Z1581,Z1581⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5543 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3524,Z6236,Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z4740 u76 76),Z695,Z695⟩,⟨(R Z1763 u106 106),(R Z5247 u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,(R Z5653 u106 106),Z2608,Z2608⟩,⟨Z3806,(R (R Z6757 u4 4) u68 68),Z3806,Z3806⟩⟩,⟨⟨Z897,(R (R Z4836 u32 32) u76 76),Z897,Z897⟩,⟨Z1956,(R (R Z5341 u32 32) u90 90),Z1956,Z1956⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z5745,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4058 u90 90),(R (R Z6866 u4 4) u68 68),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z291,(R Z4384 u106 106),Z7268,Z291⟩,⟨Z1375,Z4958,Z1375,Z1375⟩,⟨Z2245,(R (R Z5464 u106 106) u107 107),Z2245,Z2245⟩,⟨Z3321,(R (R Z5960 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4583 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1642,(R Z5043 u117 117),Z1642,Z1642⟩,⟨(R (R Z2450 u107 107) u127 127),Z5579,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3612,Z6472,Z3612,Z3612⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4776 u22 22) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R (R Z5267 u22 22) u127 127),Z1818,Z1818⟩,⟨Z2646,(R Z5674 u107 107),Z2646,Z2646⟩,⟨Z3861,(R (R Z6786 u4 4) u68 68),Z3861,Z3861⟩⟩,⟨⟨(R Z968 u84 84),(R Z4857 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5362 u90 90) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z5766 u106 106),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4097,Z6904,Z4097,Z4097⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31578 ok31578)
