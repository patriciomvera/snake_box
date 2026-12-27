import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s41652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 7305703376888051138596) (lf 57349)) (node (lf 14966595743) (lf 1035953267681312868) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 8265123235300205346880) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 5534689831825006821388) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 7453367408067613327408) (lf 9740205138888510980100)) (node (lf 125355399856260) (lf 112155286732840) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 127552744570892) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 125353654517800) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 129756131000460) (lf 1103490772168654896) (lf 129756131000460) (lf 129756131000460)) (node (lf 206716307161176) (lf 6493947550754970746902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302433935496) (lf 1008908580441292858) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 169328347856916) (lf 105565330604086) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586635) (lf 828747002958528520) (lf 6107586635) (lf 6107586635)) (node (lf 3326223) (lf 6272640667264605274138) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204357) (lf 3260741) (lf 7453277330577507614758) (lf 1204357)) (node (lf 106113677910173) (lf 7527046286976412385308) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570601027) (lf 8486484168583169130568) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 5682272791614206427148) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 3449251) (lf 130854232637502) (lf 1663115)) (node (lf 819750800901554310) (lf 1008911876090232872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 1103463281961631756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1067481769849749676) (lf 6125012668180596998164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1812127763) (lf 1008900883591462956) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 134705745313866) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 1044925283570057238) (lf 1941693) (lf 1941693))) (node (node (lf 120407060603027) (lf 1008911876090232843) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 794653) (lf 6493992579054663139336) (lf 794653) (lf 794653)) (node (lf 3293467) (lf 7453376403172240179226) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 7969885243834116915238) (lf 1409359877)) (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 85771235426332) (lf 972885277557686334) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 16643981352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1103478675795738646) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696963120) (lf 6493992585651732906004) (lf 24696963120) (lf 24696963120))) (node (node (lf 10537312389) (lf 9060401204) (lf 10537312389) (lf 10537312389)) (node (lf 26941189365801) (lf 1008908577555300404) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 7969624018563054534664) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 891813891356016662) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 8043681238323460374586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 828755799051681800) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 8781442900588476366880) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8781541985277836836906) (lf 11074183301)) (node (lf 55528357404707) (lf 125354795368476) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 7305658327697637818380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302667) (lf 9328558120) (lf 8781541999571487998020) (lf 1302667)) (node (lf 26941055131685) (lf 1026915279751774252) (lf 26941055131685) (lf 26941055131685)) (node (lf 630859) (lf 1103500666968145956) (lf 630859) (lf 630859)) (node (lf 2040053) (lf 972858889278570516) (lf 2040053) (lf 2040053))) (node (node (lf 10805764233) (lf 100064618528822) (lf 10805764233) (lf 10805764233)) (node (lf 105564995960976) (lf 15301640244) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 1044916486537379848) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1044946174291296278) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 16644137080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044787617948) (lf 8265042170506912530496) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140752589619360) (lf 1071957875511640072) (lf 140752589619360) (lf 140752589619360)) (node (lf 3457325) (lf 8781623044573571514400) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 891813892295540772) (lf 548869)) (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 112163608428616) (lf 141300197695665) (lf 141300197695665)) (node (lf 195719848542244) (lf 6124985642184786214924) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9731907717) (lf 3441009) (lf 7969885249331675054128) (lf 9731907717)) (node (lf 30239321546787) (lf 123151745187880) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 1103469878763061256) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7969885229540465754124) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 401425) (lf 136348502523944) (lf 401425) (lf 401425)) (node (lf 130304007577741) (lf 8265042159511796252716) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 1103512762401538096) (lf 778319) (lf 778319)) (node (lf 141303956300009) (lf 1044919786011836438) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878685320429704) (lf 1035930177937129530) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638307680295) (lf 109963377180726) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 6051252706886319079432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 765696603209416730) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3211591) (lf 101166210334758) (lf 1204359)) (node (lf 123708011454623) (lf 8486276978811053899804) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7305586270103599759372) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 1071964475802632260) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 1116998268757737512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1103473177566429196) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 7305604288900155785236) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 1053936877918584843) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 8486484153190006341676) (lf 7449468971) (lf 7449468971)) (node (lf 630857) (lf 134706148212846) (lf 630857) (lf 630857)) (node (lf 17248936159) (lf 6494019608349008805910) (lf 17248936159) (lf 17248936159))) (node (node (lf 120409073868947) (lf 109960223178824) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1008906378532274230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 7453223270889304653832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 6272631663363885400096) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 1071984265803972646) (lf 2483134469)) (node (lf 3422871587) (lf 8412535038512355262492) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 15301640278) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 720652910354235404) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 837755301926486044) (lf 127556636950590) (lf 385041)) (node (lf 102815948431523) (lf 1026940568519524392) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 134705744887830) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 7305658332095684329492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256632915856606773254) (lf 123154362794036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737416605737) (lf 105558888153140) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 5682263782215928414216) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 882787994900611094) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 14630871130) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 12482953274) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 7231916385199915925512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424553) (lf 882793492458749984) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3457381) (lf 882806693846089776) (lf 1105927)) (node (lf 55528357437477) (lf 981870486714236956) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 128658296356966) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129425608) (lf 1044928581433901068) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 102263909990440) (lf 1044946177512521798) (lf 1433735)) (node (lf 1351106279510458404) (lf 100067101294636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 630853) (lf 134702523793446) (lf 630853) (lf 630853)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 1008906381149601846) (lf 14563860617) (lf 14563860617)) (node (lf 3959857203) (lf 119852807929908) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 6051207670890045292552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 1071984264730230806) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 125353386082390) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 8265060184905422045248) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 7305793433487435923464) (lf 6778806339) (lf 6778806339)) (node (lf 3260721) (lf 6494001601647080685604) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7969885242734605287460) (lf 286731)) (node (lf 53330676293649) (lf 85765396955164) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620096901296) (lf 119860189937736) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 125909316706469) (lf 666609714825691148) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1138699) (lf 3359091) (lf 1044946176036126768) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 12482723880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 1103478674856214536) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 1044957168736649228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715081) (lf 837764098019508268) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486564) (lf 8265060173910305767468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 134704670638142) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360888) (lf 720658407912374294) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 900825487650652224) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 720650711330979848) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 7231916395095520575514) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3342663) (lf 972878685722574886) (lf 1335435)) (node (lf 106113677893777) (lf 900805692213329948) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 6125012663782550487052) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 85770966892555) (lf 1071965575314260038) (lf 112710479126669)) (node (lf 26940786647049) (lf 1053954470104891432) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 1103512759985618956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943847) (lf 6125039689778361270292) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 102263641554996) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 12396644405983100600336) (lf 5903588682303826657288) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17181884638) (lf 828759098526138390) (lf 17181884638) (lf 17181884638))) (node (node (lf 8043618171440365453450) (lf 1117002667811340360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 828753600028393480) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 828753601639006240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3293529) (lf 7969786166841337839658) (lf 4630814725)) (node (lf 15235063971) (lf 105563585773596) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 123159932829786) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394278) (lf 8781370831999322030092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 10470121500) (lf 127557845057598) (lf 647199)) (node (lf 129205167055019) (lf 1026943867054456872) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 1103472079396962336) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 7231916391796985692180) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 126452897726516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362477585) (lf 13422362676) (lf 4362477585) (lf 4362477585)) (node (lf 52232641470535) (lf 6493920521460625080328) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 1071939182068744214) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 15301640203) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 126456320278586) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288929) (lf 1044931879700398088) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3424615) (lf 127555698294832) (lf 581639)) (node (lf 55528357404677) (lf 918828887084204072) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 1035947767908483158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 7305703363693911605260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 1105960) (lf 8781650087062056714310) (lf 1695919)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 1103500667102363686) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 8191246162823429537812) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942549) (lf 1035927978913873974) (lf 14563942549) (lf 14563942549)) (node (lf 12550856883) (lf 1117012562409111604) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987498056) (lf 828744803935240200) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260685) (lf 6493974574551758274586) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1053962168632688730) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 123158187999296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 7453376393276635529224) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7969741127546529169444) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 828755801064947750) (lf 548899)) (node (lf 87046201075363972919820304) (lf 1026906483658653724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 128656283091016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 7969660049559096819724) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 3252619) (lf 1071984266475061296) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1026922976333217832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1103492968507588616) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 675621312126959636) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1103512763743715396) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 6125057705276382412822) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 12885426187) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107859607) (lf 12214517814) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 7969714090555602108424) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 127555698114586) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3342667) (lf 891803990382592038) (lf 1597603)) (node (lf 15100813457) (lf 1008892084880834588) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 981896874993303628) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 693631312589963276) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 109960223064075) (lf 1071975470918910040) (lf 112711552835717)) (node (lf 1400875) (lf 15033172008) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1103490770289606676) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 7231844334202947633172) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 112159514787892) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 100061329932340) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 6493884492663606050824) (lf 5839151123) (lf 5839151123)) (node (lf 2105569) (lf 7969786155846221561878) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236557) (lf 981896878013235276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8043645209526441345082) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 7453232278088559411208) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 7231916398394055458848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 127555698245674) (lf 13221568645)) (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 136354072559706) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 1053928081825431563) (lf 7453376426261984362564) (lf 1187975)) (node (lf 8633913991695816810634) (lf 864785690750517292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 1103473179177041956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 900819990092513334) (lf 10805764245) (lf 10805764245)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 7305577260705321746440) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 7453376400973216923670) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 15704612970) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668568) (lf 909828288926007304) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326251) (lf 7969885240535582031904) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1630343) (lf 3441003) (lf 972874282441359408) (lf 1630343)) (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 9150612001129799385178) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545428901930) (lf 891813890684928012) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 123154362794024) (lf 1071984269159415896) (lf 2214731789)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049668) (lf 134705745051690) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023655) (lf 8781623037976501747732) (lf 2023655) (lf 2023655))) (node (node (lf 12416458889) (lf 12482723851) (lf 12416458889) (lf 12416458889)) (node (lf 12550824083) (lf 7379535399074901999670) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 8781370839695903424538) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1053965465221332999) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 7969903241739952013320) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 1044928583044513828) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3162431) (lf 7453277329477995986980) (lf 90117)) (node (lf 10671579287) (lf 1053967666190827620) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 8634058116775067467840) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 5682263784414951669772) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 7969876242132420296752) (lf 79791760605864921497911300)) (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1103458883646619656) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 7305793435686459179020) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139273) (lf 126453166161960) (lf 139273) (lf 139273)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103492971191943216) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 693636810148102166) (lf 25233924214) (lf 25233924214))) (node (node (lf 972865490509791368) (lf 1026922978682372154) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1387137825643986964) (lf 864791189785149494) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586587) (lf 7305604282303086018568) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335429) (lf 3293509) (lf 7969786164642314584102) (lf 1335429)) (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 8634058121173113978952) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 5903633720499123699724) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3473785) (lf 891820490707484740) (lf 1155085)) (node (lf 1035923583015338118) (lf 1026926274868150312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 1103466580496564236) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1026915279751708679) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 981879282807259180) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1103512764146368586) (lf 16040845519) (lf 16040845519)) (node (lf 140753864851644) (lf 6494001593950499291158) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 120409073885339) (lf 1035933476472012864) (lf 120409073885339) (lf 120409073885339)) (node (lf 828762948696850582) (lf 128655075131446) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 630813) (lf 828752500516749320) (lf 630813) (lf 630813)) (node (lf 3490079) (lf 1044943975536443418) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 1044943976341749798) (lf 2483101701)) (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9150639015030982262860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526567) (lf 6272613637970259607564) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 85770967089180) (lf 1071964470836232254) (lf 7527046286980976582794)) (node (lf 96218878664867) (lf 119852807929896) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 134702523662358) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 7305649324896429572116) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 9328836660) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737416622121) (lf 1026922976333217844) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8190984947447971807240) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 972878684648833046) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 1106006) (lf 2214830101) (lf 2214830101)) (node (lf 1414162721943142426) (lf 8265042167208377647162) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 7231889363602151653384) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 891813892027105312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 1044946175633473578) (lf 13221666949)) (node (lf 55528894275619) (lf 126454307012636) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 126459138850916) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 1044926382410612748) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433739) (lf 100059182333963) (lf 8191327254005001420868) (lf 1433739)) (node (lf 26941055131661) (lf 1035922479140732972) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 134705745002532) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 127553281441812) (lf 2007269) (lf 2007269))) (node (node (lf 12416458903) (lf 100061329932299) (lf 12416458903) (lf 12416458903)) (node (lf 105564995944592) (lf 15435874356) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348809) (lf 8781316786604770230280) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 8191327228716233981974) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413179532) (lf 119855827861590) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356244535) (lf 8633977051981774651456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 882780298319216648) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 1044957170078826528) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 972878685588357156) (lf 155655)) (node (lf 35736342749213) (lf 1117021359509012586) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 8633995070778330677320) (lf 141300197695649) (lf 141300197695649)) (node (lf 195719848296484) (lf 6272559594774731063308) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 13490004101) (lf 3457393) (lf 1044943977012838448) (lf 13490004101)) (node (lf 30239724216359) (lf 125351036878888) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1103472077786349576) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690250) (lf 1044943974596919308) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 136348770959400) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 8633977040986658373676) (lf 103915460010125) (lf 103915460010125)) (node (lf 909391) (lf 134703463465030) (lf 909391) (lf 909391)) (node (lf 141303956185273) (lf 8781343815899115896854) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320413320) (lf 1053944576446644282) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638307680279) (lf 8043681236124437119030) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 6125039683181291503624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 7305676349792728727578) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3227975) (lf 882806693175001126) (lf 1335431)) (node (lf 10805813393) (lf 819740897712701468) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 13690912844) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1044917586317459468) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 972886383511928902) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 1103478675124649996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927759) (lf 7969687075554907602964) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 794701) (lf 5460866824533992112136) (lf 794701) (lf 794701)) (node (lf 16577847519) (lf 7305676347593705472022) (lf 16577847519) (lf 16577847519))) (node (node (lf 6862900449933387776138) (lf 1008916276754251848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107986675685179542) (lf 1116992771199778870) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001999) (lf 7969732104954111623176) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 828759099868315690) (lf 4630618117)) (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 15435874390) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7305631306099873546252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 918820095219302428) (lf 1071965570347876414) (lf 647185)) (node (lf 129204227498147) (lf 1035947767908483112) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 1103469879971020826) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023669) (lf 7305676346494193844244) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044682629126) (lf 125351036878855) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288703017) (lf 981890277923356724) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 5903624711100845686792) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 891795194289569814) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397517) (lf 15033491552) (lf 88521223397517) (lf 88521223397517)) (node (lf 103366643826858) (lf 119859250413626) (lf 103366643826858) (lf 103366643826858)) (node (lf 6510338081) (lf 7305703361494888349704) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 891800691847708704) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3539301) (lf 891813893100847152) (lf 73735)) (node (lf 55528894308389) (lf 9150566931048665137180) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 828759097855049740) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 105562176487464) (lf 1044953874094030918) (lf 1695879)) (node (lf 1351106279510458380) (lf 819749695953223724) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5167947789) (lf 1103489671985922086) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 8781532965983954173972) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139159) (lf 1008906378532012043) (lf 14564139159) (lf 14564139159)) (node (lf 3557187619) (lf 126450683002932) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987498056) (lf 6124994647185017716744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 6051252716781923729434) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 126452897726550) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 9150503900445091135552) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806307) (lf 7453367386077380771848) (lf 6778806307) (lf 6778806307)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1044946175230820388) (lf 548875)) (node (lf 10625612834976808796176) (lf 837755296490520604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027620096901280) (lf 123158724870216) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 130307766132933) (lf 7231790286609372577804) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 106507) (lf 3391859) (lf 1044953872617635888) (lf 106507)) (node (lf 88859811084653856798556166) (lf 102260353220648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899512329) (lf 134702523547656) (lf 4899512329) (lf 4899512329)) (node (lf 1071985919098699946) (lf 5682272796012252938260) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 11879456905) (lf 11879456905)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 16443572286) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812229816) (lf 7305631311597431685142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85231410240267290920763402) (lf 900825483422728203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512780695877238806) (lf 112162400469046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 7231844327605877866504) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3162443) (lf 999900283486847014) (lf 1597579)) (node (lf 123705863938193) (lf 10469408796) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 6272586616372495335436) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 9060024331) (lf 127556906319946) (lf 112711552868493)) (node (lf 1333091880732508196) (lf 1117004865827602472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044953874296258696) (lf 1103472078591655956) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407411994831) (lf 6272613642368306118676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 102263909990452) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 17181819102) (lf 792716001950433302) (lf 17181819102) (lf 17181819102))) (node (node (lf 8043618172539877081226) (lf 13691314252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 8486529194683838267446) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 747672309095251976) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 7305658338692754096160) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 1044931881982099498) (lf 9463472261)) (node (lf 11476983971) (lf 109961632350236) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 125358956118106) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 6272631652368769122316) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 981870489734168604) (lf 1071975465952673854) (lf 647215)) (node (lf 129205167022243) (lf 1053965465221333032) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 1103490771094913056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 136348502523956) (lf 12282159251) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 981894675969933364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 828743704423596040) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 7305793441184017317910) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 15436144742) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 128655343566906) (lf 102816283967642) (lf 102816283967642)) (node (lf 141302345490649) (lf 101164197068808) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 7969876233336327274528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3457383) (lf 1071957878195994672) (lf 1122439)) (node (lf 55528894275589) (lf 11543085096) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 1053962166686400598) (lf 113812943986883) (lf 113812943986883)) (node (lf 58830516477995) (lf 7969786150348663422988) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 1071984267951456326) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 8043618180232095678508) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 134705745018918) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 1044943975133790228) (lf 2040055) (lf 2040055))) (node (node (lf 12416360585) (lf 900822189115768890) (lf 12416360585) (lf 12416360585)) (node (lf 12282388643) (lf 1026943867054456884) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248956297288) (lf 7231799291609604079624) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293453) (lf 828750302701420570) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 125357211287616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772459235) (lf 7969885227341442498568) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 1044926384021225508) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 774704901304713244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 8191020978444014092300) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155211) (lf 3375481) (lf 108863999754302) (lf 1155211)) (node (lf 100617059360931) (lf 12885426216) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595147973) (lf 1103500665089097736) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676941) (lf 7305586274501646270484) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 11543085067) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1103500669249847366) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 6272631657866327261206) (lf 2105533) (lf 2105533))) (node (node (lf 102815008792731) (lf 12886040640) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669479) (lf 119858981978166) (lf 135802102669479) (lf 135802102669479)) (node (lf 745549) (lf 8191075019440519381000) (lf 745549) (lf 745549)) (node (lf 3195163) (lf 972862187813453850) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 127554489401382) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 1026906483658752028) (lf 15101075617) (lf 15101075617)) (node (lf 42336097181763) (lf 1008918473160179788) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288199) (lf 7305604284502109274124) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 112159246352395) (lf 127558248497246) (lf 112711552966797)) (node (lf 58827831877675) (lf 15301640232) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1103500665894404116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 7305631310497920057364) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243008891726479364) (lf 425991) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040452263) (lf 900822184887795764) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 828739306377019400) (lf 6107586627) (lf 6107586627)) (node (lf 2105537) (lf 1044931880639922198) (lf 2105537) (lf 2105537))) (node (node (lf 2214830107) (lf 1053954472051294284) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115755) (lf 9150449853951027707962) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321423) (lf 7969741112153366380552) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 7305703374689027883040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 972870983906476074) (lf 10000375941)) (node (lf 15235113123) (lf 10469687324) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 125359358771296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835916005) (lf 1044925282898968588) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 1053928084040663068) (lf 7969885260326791331908) (lf 1302673)) (node (lf 8633913990596238000266) (lf 11543150636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1103475378200330276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 972878684514615316) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 918834388602028086) (lf 10134659209) (lf 10134659209)) (node (lf 105564995961004) (lf 704564) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511432038939215151174) (lf 7453151213295266594824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 16643981319) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062240) (lf 972878683709308936) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375405) (lf 1044943975939096608) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3457387) (lf 127555160490032) (lf 1122313)) (node (lf 94569074278532) (lf 1035922479140667432) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 9150621008329054142554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 972878683977744396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 125351036780551) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125925) (lf 864785692227010604) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713499443340) (lf 134702523875376) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023607) (lf 1044957169273520148) (lf 2023607) (lf 2023607))) (node (node (lf 14563942537) (lf 12483387450) (lf 14563942537) (lf 14563942537)) (node (lf 837769598262853778) (lf 102266795671606) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885001) (lf 1044917586049024008) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 6272631660065350516762) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798358) (lf 1053965467167572064) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 828759099465662500) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 7969786163542802956324) (lf 155653)) (node (lf 14966579355) (lf 1053967664244621323) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 9150566950839874437184) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152082650513412) (lf 3375473) (lf 8781532981377116962864) (lf 9740205152082650513412)) (node (lf 125355869642884) (lf 5771788328) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 1103463281693196296) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962027) (lf 7969876222341210996748) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 128651921014824) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 1103500667773452336) (lf 647243) (lf 647243)) (node (lf 206716307161176) (lf 7305604289999667413014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 972878685320429716) (lf 1026922976333217803) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 169328347742228) (lf 8043645207327418089526) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107521051) (lf 7453178234893030866952) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3342661) (lf 1044931881713664038) (lf 1597573)) (node (lf 12953329823) (lf 8043555121041219354652) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 9150566955237920948296) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3506553) (lf 972885284000301124) (lf 42334217805837)) (node (lf 1035927981061849222) (lf 1035933474257109032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 1103469879031496716) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960551) (lf 828747003763834900) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998051014) (lf 134705745428568) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249001711) (lf 828753600967917590) (lf 17249001711) (lf 17249001711))) (node (node (lf 102815008776339) (lf 918844280247222279) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107986675685277862) (lf 136351656640566) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567305452923486236) (lf 7231862342004387381256) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3178785) (lf 8781541976481743814682) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 8191327237512327004198) (lf 4630585349)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512800755716) (lf 14630469718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 127008828350631) (lf 6493974566855176880140) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 85771235524636) (lf 909835981346619454) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 123151745466408) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 1103490770423824406) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 1044925283435839508) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 119855827861556) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 900825483422728244) (lf 3288719401) (lf 3288719401)) (node (lf 119860928987282) (lf 1044912088490803208) (lf 119860928987282) (lf 119860928987282)) (node (lf 3187075) (lf 127555698081814) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 1138774) (lf 2214830093) (lf 2214830093)) (node (lf 103916399648939) (lf 112162668904506) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 972878685319921696) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 1044953872214982698) (lf 13221798021)) (node (lf 29140078370853) (lf 128653330300956) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 128658162139236) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 765688906628022284) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 100064886702120) (lf 1044953873959813188) (lf 1695883)) (node (lf 24741897609229) (lf 1116987273641361452) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 1103512761596231716) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 1071938082557116436) (lf 2023543) (lf 2023543))) (node (node (lf 14563942551) (lf 981884783385329718) (lf 14563942551) (lf 14563942551)) (node (lf 1466419) (lf 15704342580) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 5682272789415183171592) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 1044953870872805398) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 119856096297046) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 112163071557696) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 891787497708175368) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8781650066171335786528) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 127555698196516) (lf 548871)) (node (lf 53330676293663) (lf 1117021359777448042) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 9150503904843137646664) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425541) (lf 6493920523659648335884) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 13490069641) (lf 3482023) (lf 8781541988576371720240) (lf 13490069641)) (node (lf 56628003282983) (lf 136347495333928) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528713) (lf 1103473177297993736) (lf 4899528713) (lf 4899528713)) (node (lf 1071986469458690218) (lf 8781541968785162420236) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 819749699241558060) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 134704671424600) (lf 5302214727) (lf 5302214727)) (node (lf 136904835801273) (lf 6493974572352735019030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1053944574500093963) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 6493974564656153624584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 1044928582373425178) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3260743) (lf 891813892429758502) (lf 1597575)) (node (lf 12953329821) (lf 837755296490618908) (lf 12953329821) (lf 12953329821)) (node (lf 13624729795) (lf 119860458373196) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 8781325796003048243212) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 999907981276201030) (lf 81000834017453136398098442)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 1103490769752735756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927727) (lf 1044919785877618708) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 794697) (lf 5534653800828964536328) (lf 794697) (lf 794697)) (node (lf 140753999085790) (lf 1044928582104989718) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 8043492070650799079562) (lf 1026930675263766600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986125593821334) (lf 8265123229802647207990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001951) (lf 1044925282630533128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293473) (lf 7305649331493499338784) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 7231916403891613597738) (lf 2483200005)) (node (lf 11476967587) (lf 8043618171436002656284) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 15704342614) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 7453205258689818394636) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 10470088732) (lf 972888576092618814) (lf 385035)) (node (lf 129205167038635) (lf 1053962166686400552) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461699) (lf 1103490770692259866) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007267) (lf 1044928581970771988) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 125351036878859) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362477613) (lf 1008911876090232884) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254343) (lf 6051198663690790535176) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 999881586957074454) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 15033524320) (lf 86322065875085) (lf 86322065875085)) (node (lf 103366643826842) (lf 123157785346106) (lf 103366643826842) (lf 103366643826842)) (node (lf 794713) (lf 7453277314084833198088) (lf 794713) (lf 794713)) (node (lf 3522857) (lf 972865486348337184) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3359079) (lf 909828291610361904) (lf 188423)) (node (lf 29140078338053) (lf 837764092583575592) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 136355146301546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 792710504392294412) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 109960223064104) (lf 8781623065464292442182) (lf 1433759)) (node (lf 1351104630041640972) (lf 8043600165833586163756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 630797) (lf 1103490771497566246) (lf 630797) (lf 630797)) (node (lf 7986798679) (lf 7453376399873705295892) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805747849) (lf 1008906381418037302) (lf 10805747849) (lf 10805747849)) (node (lf 3557187603) (lf 1008926169741606964) (lf 3557187603) (lf 3557187603)) (node (lf 1549291054346977352) (lf 6272568599774962565128) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195149) (lf 6125039693076896153626) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 136348502523990) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 12885606464) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7305658340891777351716) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 1044953871812329508) (lf 286739)) (node (lf 10625756950164884652048) (lf 864776894657396764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153027620096835744) (lf 125357748158536) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 130307766132901) (lf 7305577262904345001996) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 221195) (lf 3424627) (lf 8781623053369664536624) (lf 221195)) (node (lf 88859811120682653817520134) (lf 981886979388424232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1103489669972656136) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 5903633724897170210836) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 11543429164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1103490773510832196) (lf 7449731143) (lf 7449731143)) (node (lf 9187586568371679461560) (lf 1044923084546768918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590831888008332066826) (lf 918839882200645639) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957927) (lf 8043699250522946633782) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 7305631303900850290696) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 7969786158045244817434) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3195211) (lf 127555698212902) (lf 1335443)) (node (lf 123708011454621) (lf 85767678754844) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 128656551526476) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 6493947545257412608012) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 100064618266635) (lf 999917876880851032) (lf 95118293049477)) (node (lf 1333088032240467976) (lf 704552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1044953874296242312) (lf 1103473178103300116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943823) (lf 828750302298767380) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 109960223064116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 900819985864507444) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 6124949611188743929864) (lf 6107619411) (lf 6107619411)) (node (lf 16510730462) (lf 7231916392896497319958) (lf 16510730462) (lf 16510730462))) (node (node (lf 1286173) (lf 13690830859) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 7379562422871689527354) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393488019486) (lf 7231871349203642138632) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 7305676353091263610912) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 101166478770218) (lf 10000343173)) (node (lf 12013854883) (lf 112160655638556) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 126458467762266) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076843046387410583718) (lf 738667308863750156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 1008892087498440732) (lf 127558247759934) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 1117018059967332392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 1103500666699710496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 1044931880505704468) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 837769595577647158) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 1008916274136809524) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317907527) (lf 666607515802435592) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 1044942875756363798) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 15435874315) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179297) (lf 882806691161735176) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 8191237162221244547104) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3359083) (lf 882802288551772208) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 981879282806915112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 1035953265466703958) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 1044931879968833548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 9060401192) (lf 1044953874362466378) (lf 1187857)) (node (lf 130304007577771) (lf 8412553061706957799468) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1103512761730449446) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 8781541973183208931348) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563844233) (lf 918836587625283642) (lf 14563844233) (lf 14563844233)) (node (lf 12282388627) (lf 1035951066443415604) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930377) (lf 7305586267904576503816) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 720660606935629850) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 126456722931776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 765702100767555620) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7231916401692590342182) (lf 1106053)) (node (lf 10625756967207516209168) (lf 6715389547731715719196) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4765294659) (lf 1008916274136924232) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1044916486805815308) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1269899) (lf 3408249) (lf 118759604551742) (lf 1269899)) (node (lf 127005875298467) (lf 105558888153128) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 134705744773128) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 1044917586854330388) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 11543863340) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 134705745281094) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 6493992586751244533782) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 105562176667712) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 745501) (lf 1044923083607244808) (lf 745501) (lf 745501)) (node (lf 3244315) (lf 999883785980330010) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7305793449980110340134) (lf 1089541)) (node (lf 123708011454609) (lf 1035913683047710748) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1117004865827684428) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 1044919785340747788) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 9060401163) (lf 130857454469230) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 134705744871444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 7453205263087864905748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1243022085866012676) (lf 1105972) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1071953480082866342) (lf 12482723892) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6107586579) (lf 7231754255613330292744) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 8781442895090918227990) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 1053954470104891403) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 7527172404258653405242) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 1044926382142177288) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 7969786161343779700768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8781532978078582079530) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 126458870415456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608659657) (lf 6272640659568023879692) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433745) (lf 1116978478555529244) (lf 8191246189211708604484) (lf 1433745)) (node (lf 8633913991695749628042) (lf 981879282806980652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 1103478676735262756) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 127555698065428) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 12214919222) (lf 12416376981) (lf 12416376981)) (node (lf 97318457409680) (lf 14630469684) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1044943975268007958) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 16644104312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 109964048269376) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909216) (lf 999900281473581064) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391789) (lf 8781541979780278698016) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3539307) (lf 1071953475719905328) (lf 40134926016521)) (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035937878814244998) (lf 9150639022727563657306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245323) (lf 127555697999884) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 139277) (lf 125353386082344) (lf 139277) (lf 139277)) (node (lf 103915460059277) (lf 8043645201829859950636) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756131049612) (lf 134701986070576) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577781943) (lf 5903651740395191353366) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139169) (lf 102263910219834) (lf 14564139169) (lf 14564139169)) (node (lf 1387137825643986964) (lf 8043618185729653817398) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007624) (lf 5903651732698609958920) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 6493992588950267789338) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 1053965465221333003) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 1026926274868330560) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1044953869933281288) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 792723698531827748) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 1044931881579446308) (lf 286725)) (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 9150639008433912496192) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 6051198665889813790732) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9740205152083120300038) (lf 3408241) (lf 7453376415266868084784) (lf 9740205152083120300038)) (node (lf 1368103) (lf 119852807651368) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1103464381204840456) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 8781532961585907662860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 270353) (lf 128652189450280) (lf 270353) (lf 270353)) (node (lf 103915728511117) (lf 8043681230626878980140) (lf 103915728511117) (lf 103915728511117)) (node (lf 647239) (lf 134705745100848) (lf 647239) (lf 647239)) (node (lf 25233924184) (lf 8191048005539336503318) (lf 25233924184) (lf 25233924184))) (node (node (lf 972878684649324680) (lf 1026922978950807610) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7969687068957837836296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3162439) (lf 8781442903887011250214) (lf 1138823)) (node (lf 15100813471) (lf 8412490002516081475612) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 8634085142770878251080) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 6493929530858903093260) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 127556503666756) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1053947873035026472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 1103472078054785036) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960527) (lf 693635710636474388) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 1035922481355735084) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 8412697176895033917484) (lf 4228243499) (lf 4228243499)) (node (lf 647241) (lf 1103512765085892696) (lf 647241) (lf 647241)) (node (lf 17249001695) (lf 7305658333195195957270) (lf 17249001695) (lf 17249001695))) (node (node (lf 120409073901723) (lf 13422878792) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107986675685277846) (lf 981884780365398070) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1044953871141240858) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1044953871946547238) (lf 1409392645)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 15033172054) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941383) (lf 828750301761896460) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 819740903416971292) (lf 972886377069330494) (lf 253969)) (node (lf 129204361732267) (lf 1008926169741606952) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 1103500666028621846) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 123151745187847) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477615) (lf 12885426228) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587207) (lf 5534689829625983565832) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 1071957876451164182) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 14630469643) (lf 1946329101) (lf 1946329101)) (node (lf 103916399583387) (lf 8043699252721969889338) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338137) (lf 828759097586614280) (lf 6510338137) (lf 6510338137)) (node (lf 3408169) (lf 127555698163744) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 8781623050071129653290) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 136349911810076) (lf 24741763391493) (lf 24741763391493)) (node (lf 56630687883331) (lf 136354743648356) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108541542600) (lf 7969759128750899150860) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 102263641554984) (lf 1044957172494745668) (lf 1302663)) (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1103478676869480486) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376969) (lf 1008906378532012039) (lf 12416376969) (lf 12416376969)) (node (lf 3691421747) (lf 16643981364) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 5903633718300100444168) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 1044957169407737878) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 123154362794070) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 8043699256020504772672) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 972852292208803848) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 6272640672762163413028) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 891802890870964260) (lf 155659)) (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 869298094524989600) (lf 13422477384) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108474425509) (lf 828743704692031500) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 900799099506311300) (lf 3539313) (lf 7969903263730184568880) (lf 900799099506311300)) (node (lf 56628540153895) (lf 12214255656) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1103475376321282056) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 1044953870201716748) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 837764097751072812) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 8043699245025388494892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 16443572408) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360920) (lf 828750302432985110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 1053944576715079738) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578662) (lf 8633977046484216512566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 828750301493461000) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 8781415875692177211418) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3293511) (lf 909828290939273254) (lf 1204363)) (node (lf 15100813469) (lf 864776894657495068) (lf 15100813469) (lf 15100813469)) (node (lf 14161600707) (lf 123158993305676) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 6051225687487578062860) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 3383707) (lf 127556637884486) (lf 95118293082253)) (node (lf 26940786663433) (lf 981896874993221672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 134705744805900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 6051252713483388846100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 100064618266676) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 598033) (lf 5682227753418909384712) (lf 598033) (lf 598033)) (node (lf 17181884654) (lf 8781415873493153955862) (lf 17181884654) (lf 17181884654))) (node (node (lf 8043618172539944263818) (lf 1035937874518523976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 8412697182392592056374) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393756520526) (lf 6494001586253917896712) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326241) (lf 1044925284241145888) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 7305703380186586021930) (lf 4630683653)) (node (lf 12013838499) (lf 7379562406379015110684) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 16643981398) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394310) (lf 8191075021639542636556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 10469212171) (lf 127556905418814) (lf 385055)) (node (lf 102816082649251) (lf 1117012562409111592) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314800843) (lf 134705744920602) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 792714902438805524) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 125353654517812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362477609) (lf 1026926274868150324) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 6124985639985762959368) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 127553415659542) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 15301927012) (lf 103914386186389) (lf 103914386186389)) (node (lf 103366643761306) (lf 125356808634426) (lf 103366643761306) (lf 103366643761306)) (node (lf 794657) (lf 7969786148149640167432) (lf 794657) (lf 794657)) (node (lf 3162411) (lf 127554086748192) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3408231) (lf 972878686393663536) (lf 319495)) (node (lf 55528894341157) (lf 864785690750451752) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1008926169741606998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 7231916387398939181068) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 112159514787880) (lf 1044957172628963398) (lf 1695903)) (node (lf 1351106279510409228) (lf 7379535393577343860780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5167947789) (lf 1103492970520854566) (lf 5167947789) (lf 5167947789)) (node (lf 7986798647) (lf 7969885233938512265236) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 1026920779659116598) (lf 12416458901) (lf 12416458901)) (node (lf 3959873587) (lf 1026940568519524404) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510664) (lf 6493929528659879837704) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244301) (lf 6272613645666841002010) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1026940570868416602) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 119859653066816) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024035) (lf 1044942874816839688) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 7453232293481722200100) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 1071984265669754916) (lf 548883)) (node (lf 10625756967207516225564) (lf 10469310492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027619828400288) (lf 126457259802696) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108474179749) (lf 7453151215494289850380) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 352267) (lf 3473779) (lf 1044957171152568368) (lf 352267)) (node (lf 88859811120685952419553286) (lf 1008908577555300392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286921) (lf 1103490769484300296) (lf 5973286921) (lf 5973286921)) (node (lf 15906726093) (lf 6493929535256949604372) (lf 15906726093) (lf 15906726093))) (node (node (lf 792721505079361672) (lf 918828891043889196) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8707709974640019669132) (lf 119858310889516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 134705745264708) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 8781370837496880168982) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897477251082) (lf 12886007872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 7453205256490795139080) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 891813891624452122) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1071957877524906022) (lf 1597587)) (node (lf 12953329809) (lf 981870486713958428) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 828747003226963980) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 102263641554955) (lf 127557845844056) (lf 112710479093893)) (node (lf 1333091880732491784) (lf 14630469672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1663051) (lf 1103478675661520916) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 720657308400746516) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 109960491499572) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 12214255668) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 6272523563778688778248) (lf 5839151171) (lf 5839151171)) (node (lf 2105593) (lf 7305703369191469744150) (lf 2105593) (lf 2105593))) (node (node (lf 18143888236565) (lf 13691347020) (lf 18143888236565) (lf 18143888236565)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260709) (lf 792721499508572192) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 972878685991010346) (lf 11074084997)) (node (lf 15235080355) (lf 918820091662532636) (lf 15235080355) (lf 15235080355)) (node (lf 918844288368394372) (lf 128657491050586) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266164902) (lf 7305649320498383061004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 130857453862974) (lf 1187979)) (node (lf 8633859947400709554314) (lf 837764092583641132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 134705744969760) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 864791193073483830) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766673) (lf 13690830900) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 7231790284410349322248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 8781532967083465801750) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 15704342539) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 981886979388653626) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 891813890416492552) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 8781532972581023940640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3391851) (lf 891809487940730928) (lf 1368199)) (node (lf 125905692565667) (lf 1008900880973791272) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9150593986731289870426) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 882806691430170636) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 119855827861544) (lf 1044957173836922968) (lf 1140957193)) (node (lf 103915460059301) (lf 7379562415175108132908) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1103478677137915946) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 1044953870738587668) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 12483354682) (lf 14564139157) (lf 14564139157)) (node (lf 12550824099) (lf 1117018059967332404) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 7453160220494521352200) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 7305631313796454940698) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 128655746220096) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1044943974328483848) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7969759141945038684196) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7305703377987562766374) (lf 1138821)) (node (lf 10805829789) (lf 7379472334386467536924) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 8781316788803793485836) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 3424633) (lf 15570763838) (lf 1400971)) (node (lf 127005875364007) (lf 981890277923356712) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 1103512759717183496) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906480301) (lf 6051225691885624573972) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 981879285827190828) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1103512763877933126) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 7305649325995941199894) (lf 2007229) (lf 2007229))) (node (node (lf 102814874558611) (lf 1008911878707740736) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 125356540198966) (lf 100617327796375) (lf 100617327796375)) (node (lf 794701) (lf 6272631650169745866760) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3244369) (lf 7453376409769309945894) (lf 872488965)) (node (lf 8265006124671624773776) (lf 7379517370382741323804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953832472922519257092) (lf 9150566957436944203852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 6051252709085342334988) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 123154362793995) (lf 891820483057057854) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 15704342568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1103472078725873686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909361) (lf 8781370836397368541204) (lf 909361) (lf 909361))) (node (node (lf 10537312403) (lf 425995) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 981886979388424244) (lf 1450033) (lf 1450033)) (node (lf 12470404365078690807826) (lf 7305541231908302716936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018049) (lf 101165136592918) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378261) (lf 1053954472319729740) (lf 1946378261) (lf 1946378261)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070927) (lf 6494019600652427411464) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 1044931881311010848) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 1044943976610185258) (lf 13221601413)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 128657893703776) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 828753600296828940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695889) (lf 9060122664) (lf 1044943978355015748) (lf 1695889)) (node (lf 1417261) (lf 1008900880973856812) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1103490771363348516) (lf 5167996997) (lf 5167996997)) (node (lf 1108019663920054450) (lf 891794094777942036) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860629) (lf 12214951990) (lf 14563860629) (lf 14563860629)) (node (lf 864788446912544912) (lf 15033172020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 8191020976244990836744) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 8781541974282720559126) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 16643981323) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 8043681241621995257920) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668512) (lf 127555697967112) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440941) (lf 1044953871543894048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740061023700435124228) (lf 3162479) (lf 7305793455477668479024) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 9150639026026098540640) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407546245291) (lf 891789696731430924) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731785) (lf 125351036780555) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 8412580083304722071596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1103489672657010736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 6272586621870053474326) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 1008908580172857402) (lf 14564139145) (lf 14564139145)) (node (lf 169328347856932) (lf 7379562420672666271798) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 6272586614173472079880) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7305649328194964455450) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1116998268757917760) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 1071984263790706696) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 7231916400593078714404) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p41652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3542e5877711521e941a6821a890301e4240480ba362201a3cfd1fb0f3d1efe42e880a882f1efc44c8806881f105c38d840e9073203441c51e98ed61e6645487988f87006c8f487c2a4e7046c0a45271862e49be0878360a4db044c935c3af06c149a6135910aa4cf0ccc1ae526583fe03ca931c03908b949861258280a4bf092c13f51d5a3aa0b02887c09f221d49760398057011d496e28f865881ab042428480d48efb1df406a52598aee1782916c4a3011d1eee3dd80aa8f230cd41b0478991021e223bdc06b01aa01ac3bd88990f2248b40a4525787f2084a92ac8270ebd1d4603580990ea248ea929c5770bb147f68fe821aa463108c9185189864a4622928c829106b22ac41a524f813e0cc407944d78142135a926c06b249946be06a91af02954936040800908d5136e05084daa49701dc19980f2a493124c298524383e20254921524781be03c41ae524587f2293a8cbc38d232d490e090838d2399490601f80aaa47f037c1b0523b8a0a01ac211923aa47b01ac91dc48d08d948e606a877b0ec6020a3c0c78101a948de16f835ca46b01ac0a5523381b603b41ae52318ce212fa917c3e3042548b61c382a0a4571d8c41f52298eee0352142c2850525224e45688930d91489e2128456a44b01ac156804300fd488e8d38086a443079406d80ed07e6487e1fb8360a32f01ac8da885d0f860a4400a8007232d46d603587670f2a46d2404c8811011466606a91990435487616f8358a33f006c06a919f0e8d1f5e42e87d6903f226440f521b849a0c52418c80d10614866405885d0f411eee3dd80d4a42f017417c9215849a09ea3bcc77901a9446e06a853122361dda909d1eb07fd48468e78212a41f01ac07b80a7010248363b1876ea41704840a442bd877a0af2445c077111547e607691f8a413025c15e5207856648163e588a28fdf22b43f7520386920ffa900c8170e0e206445347ff915a1ffa8ffc06b01fe07a4109814923fb46c43d451fb91021f528fcc0db06c147de1b4917ca3eb04541b051f3908620343ba51f18fae21743b951ef86660d828e2c09b021e0c0c8e251ed847617828f5c89f102547a642e874ea3cf0ccc15051e58fe61f2e44687caa30f03548c3808091170ccc44551e3869e0fea8f0c3af074d227e450889e8eff1dfc06a51df875e104a8eec36907011ff61fd875d8eba1ff28edc235082947661b4837e8f0b1e1445587608eab042c3aa51d7849609ea8eac0d5233e1f423e7c8a90f9d474e12386290531474644c87bea39f1ea43b1c8990ec5471e03782af238d473603680d5235e05428e5c8af0ff947268bd8702a38f010403f47ef8fde0dfa3b6c8ab0ed94636364918d10c5471602e80bca373025c037824723720afc8e1c7bd238322ac3e851bf80de46e28d6c1e70372035405487bb8eee22a43b547558136014c05e4751906203543aa87808e8b1eec3e187450ea21d7c41791aca37b1dec06a51ada35a020a8ddc0d508da1dec415c899105546e61238292a36f04843a651b580fe00140a447e791561f9a8d9d1af01a91d363a680d4a36322643c851af8f2222643bd474d8e9a1df23f5c7510fd546b6004846c8f1b22a43c651ab80da010c07f91a980fe469e06a9187a30e1d7a3f2c8810f3d1e4e3f283528e9b1d343c98148a327464c3dd51a583de05228d1c65d0501468645487ba8f3722ac3cd48279152209a8cfc8ab0ef146763d28214a33703548ccd1870f4906be04e81ae8f831e4c44087c0a32f052403f91958f1a464e454875ea3231e9c8c7c8ab0f0946364578890a2670284899518b8ea21f0a43bc8ad10ed0a163e180d50ea21dfa13ec27d00460a120d9c09d036546261238290836704ac0d9518791521dda445c24b05411d663ac888aa30b169c2ef518380f2109423e5181804a00e413d47fb813a06ca3adc75b0ff5095e12a82570dbd45861ee916086fb04dc12f837ca2ff02c4280516ba2d61ff28bec38122f722748bcc8ad0fdd1d5e44f875710260fea8bbc6ed08ca156a8bac6f70dc21cfc1d88712901f44dc01d475d8eba203a8b9c3fd072245c640787f7915e1fda8b7c20f07f9225644a86c8a2db1bcc397516b915e226a8b4c2350bc1211e4578846a2cf0f341e7837705ad1fc645087f0a2cb02c411981dea2c7096c19c82d6a2c308c405881dea2bf1b34888515d866e0b5a8adc53d22b310fc00d881b11521d0a8abc697099613e28aac7370e21454e010803708ad44662169118a2a3028428c842d09b51f963dd88a90fc9453e1eb83d0a29b036c06f85c2a297081c2e148039152200a8a4c73b228f0f6c3915145891637da23cc07908f1450e00480050002141c245854f08d6052c8a0c82d227f22043c9513d88f644ee318863b0dbd44e607280eb007544de12782510dbd44d603c851908f144ce28d84daa26301e438786f5090144be0948544a25b08042e1512b8dea1c52894c0370285215e4548856a24f1b843798712a24b03b411f512380e6044c047512180e612a4047511f822a101c1b0511d8a62209c88dc8a910754466050851909a5445e3a08722a22b0f7c39151138d9e44461ee8722a21f0ce416c510d84a60b52885c7030c12442644e8865915a2192883c69f0e454416094813303b9440e09981aca2031bac38250ff86de0f8c1df50fd869a0ba287dc28f0565) (ReplayFast.packedGroup 6 0x8413d53358e4213e2999c425093211e2364c62d10be1b22998c21325a2029a997c05f017d4cb61de83f49f3b135c26d84270a013d3603082809e0f3c1c0f78f4c9e0f3c1c78181f71f393c1e0fa81f103f23c1a7a6c1f303e23d32995c76d10514ca62369255010539b6191832f1cd94c9e023806d01f24c8c44693258f1a1daa991c1c1014d4c8619083f907e14c7e3718280a63b17e4345531b808a12242369319a4aa020298bc053017d4c5604e85bb0b7203cc01481aca627080c09581aaa6231a7c27f51038b16440a987c5770bb54c3605392d104294c2e089912180b24482984c1f5071a0522983c61708b94c1607e804b09d602aa965c69525954c0e0d581af02661642980c0570956023a3e1c7c305254bfe0218082a4f3180493c52fd8afe170a323c037024e04a424086418c82191c36f4431886210bc36f51d5812e0c9c1de91d4a5f7464c1494405881a101439152f98486489497bd19305214bd624d847aa5e7142443052f18c2e19b2977c4010e454bb601f849309d60204975d20d01514ba634b8690a2e345c41fd52e78d6a1cb2972c5f30c354b8e19a835ca4cb01d493252e1865246f296fc3bd064e1e643e792dd002a0b0296ec3bd03e2064a3dac245057e1ed413a52db8ba214c296cc41d08d54b5e34c8316a5ab00dc23c52d3842a02a4968c76d0f4d4b3e28f8480a59b147c23f52cb8be61a42964c7870edd4b1e24b85d1010e4b168e78214a5871094960c51f08f14afe3cc8194a41f0b9490752bd8c1e1b7a8f8c03f01ee47c295dc369077d4ae63128666a56f13ac05452b58d3613f2959c37f22f220441fd52b18ba20852957c49b08f14ab631b8480a557185c93947c182961f0414c52a9829644fc3a552a78c2e1c34336430d861a0c2c39152a5884a11e2951c7b309ba1102950c55702a14676430919ca53f06d40a1529d82764a6e3c4874aa53310942405297805609ea8dcd1d123714a563128480a5270ee40c95291a26e0a0a947c76301054a36290928b884a11ea944c7530fd90c4e20e846c861f0c4c390830e84a309ec1288690a4e71094924c49b08b5490e41d8530a4830174086830b03ae02f291ec6970e4548d630b845aa2b7029c8ad876ea4631d8c043522d884a116a914c6990629483e024824523e3029c8f882be885710ac21486dea3a7017418684f7018146e60f98509237946b60f98860a3571c2c1db51278e6e449a8adc76300fd1ed63da87d2a28b128c92e43ab8e1a19aa1d1c3a30dae0eaa89ec763100d1dee03b877a81ab042406a5129804a44a23ddc0930f750a160378284a26303e48d648af8a76456a456c07922791d4628687508e8b01c43a248ab83d246aa15ec097057922a608192489143026491848998656490a44bc07123a52256049920e91231b84898488d83d249ca441c079245922060f4923490ff141c91e487b8126490243ac325237121ce24b9144810701ac041407f80d601fa042c06b010902060358080810f01ac0434193812a064a148c06f052102ae04980aa857f025c15f4195812a06520ccc095033111b6038846c814f024c05344bd813212f2235c07108d511c6038847088df01c42374197812a065a14ac06f05290a660378298852701bc149429780de0a5a0a8c06d02a1052e036814a829b01b40a6414f80da053a0a4c06d029112ee04c84ba8153024c05440ad812602b2160c097058112fe04c84be90e3228444a486d914221c23e4c8a10f91219e45088668fbb22b43ee474991321d22426c89910991ed644c87b48f0f22643c34861915248a23a1c8a90e8520ce454887e903322a441948179032205a3fac8190fe91f8e40c87e28f9b20643e641fb90c207ea434c88d10f5217e446887290bb22344344753915e1d4a42dc8af10e92156457886c901b203442f4853901a214a421c80d108520964068824909f217444147b990ba1ee229fc8810a7d2116440885a903b220442747ab91021eaa3a3c8ab0e8d1ece455881c8f4722ac3d946c9912e1b223a9c8910d91169642a85a48a7f211429f41fb8f4607ea00dc75300351d3e3a7801a8e971d2c00d47498e92006a3a3c74700351d0e3a1801aa42303fc0359210a50f0ef40f8832707e146260379188a50b04848d2c06d234949ee0f3927aa3cf01dc8f35163813e458a8aec09f22b945563709154a2571b84895528380ca4482269c0a109a5031604d80c48183026c060461d8dc61872150c0770541135605084d489b3028426c42a980ee0aa2152c07705490a8e03b82a2854f01dc15342dd813e0b7216ac09f05a90b5e04f82d685b3027c16c510d813e443216dc09f05b51c3e370870e88f701e423d415780ea055a05fc09b017d02f604d80bc8187026c061461b8dc6186a311c6e30c45187e371861e8c431b8c310408f80e6023a388c6e10e211c5637087148e271b843895103813a440a0d6c09d035906ae04e81aa836302740d8447d80f211f223fc07908fd44d62169134a503015c891527f8e721c8a93ec69b0e454846908807ea4f7025408e81b7032549e62ff803aa4ef1fcc3f0c88d0fc1471e08091c6a4eb102c391869b04fd3af634f83109c9b39340dc81b71c2d393672681bd1d791f9e190810507f20d4a3e8c7e70fa1441e3a083db220d482e34f84f8a3f707c4037838d24151dde30b845881ab)) (q (ReplayFast.packedGroup 6 0x2ec18a4eb38162459439084fc9d4b1124228803a9d27017c06249bf87b626fa732d019205e19c481b4e5d90ce222272ac73f0e21394e3f8837e9c9b4bec0414e49a0b239f417190709c87211c2ae4e358cba186a719c32510c1389601882a09c47028404d89e1094a13ea4f0c0a1013600cc00f89e11c43028404d92b493c3116c27d498786f61b7a46dc5790e25106611d841891a3236c9f788d1139a167475189c892fb028404d869709f9257e351873291b716849f788d09193170c39948c59d6a3a940dc8e0e91834fac1da89e111822324462891c91af0e04465c7f5114e1c12462c95f130e038c01882a1080e388446293ed1e9a25f2462ce230d3e1a6446593dd1189232e37588d71196236c38185e7113a219427486069c470f6c04d801f013e00c414083169c43261c2048d7f87b6276637189bf8d3a1c8a462ce431c920ef4462498787b6260604d809f062a0c3c34e93d292ab1824499c85d0fe523261da89e112aa1bac4648911913a1c0a464c8c1122226049f583b513c2255449988c907b61bac071809b013e00c404e8865054223a438188a30f961d644df825f130e0c5419f840705663924462838d1d2606dc0de8e22930f1a6434e898f27c6261a4dfc93311920f6c050809b013e0c3c18b833f080e1a6472188c5131e393433886c093030ed44f089551182244449993dc929f0d9c1c0493392da4fb44c0825f12fa04dc499836707061fd4453894e92fb0f6c49cc09b013a0782460c3b513c2230449c895492db0f7404d809d1ef9253e880856512f924e647486eb1266240613288ef86ce47241bf48e58fe24762470ceaf0372381a462c09b013a388472448c1a7d64fbc16f80a1003e027c01888c5080e05e446088e5057624e47bd827f263e2382472c0e300620a8404f809d1dfe3e047c38f891afe0e3447248c1a7de08ec46048e5855e2392470d2cb11b6100c050801f013e00c413f92752596168c4df48c18806102c20380e300620a8416f80a10136007c04f827b118225b447783bd129e4b2c470890092db16844b648ef85be007c018827b0136027c78d88e10dc61c8c34d88ef014a3974712838d1cc923169f593ef118a0b7c07180d706ba231a4a7c2bb13b1231e39d8414918b026c04f809d0802231c4628e331273026c04e82e505c238d2462c40111824f744628e42918f100446082df003e00c413d8f7b1ca64f74462c3bd1c91230616f801f006209ec07182a10136027c46388c1118a09947bd8f1b077a240672a82e31ff92386470826504de2402470c8e104d2253a477c8ef04ca24e2751c0a1013a16e42ca4e43813e3a8c72181b9037a3aca721cea30136027c70581b71c85394e04d809f1ca606e47d44f7d846a077a78dcff51e360e347f34e95857619da749ce931c0206e474a4e339c660b9c7c34f7b8136027c04e8e2f1ef60b8c7be53ef87ba026c04e822d03bd4fb61ee809b013e0274187840703bd4f9e00f803104f538869f3838d1d263bf40e08e20a7d703840178156a7d31cec398462f8c5e1b7a9f3c09b013a3db475081c11c614f961ed809b003e027c01891491edf4c7c18b480185760f0c33b886910013a8e04d809f013a38cc7b781c11d454f7e07193dea7c7179c30453df81ae0d829e9c01f00620a023adc3910eb61c0a724c09b013a38e67248e389d6f1bac9ef4e49a7a63adc0de8e489c7338e47ba53e1813602747b98e3703823a929efc3910e0a1d6e3ad88a6a7bb00bc00f8142a7b700fc040920d10f54f661168412a7af026c04e93d5845e077a753c0e301ae0d7271ccea7038238e29e9c1b7037238429e8c33704a60a8a9e7d19502914f3619993c2a797017c06053c984b2096c36f53c78e361c5c1bb86df04b60f429e2c097063a1dfa9e1c24b05454f0603782430e854bd621292f4a77f02642878860a77b0cac0fc91bca1c7171c2da4fd5a1c6171c2e88fd4a1c7438c2e58fd2a777043c17980c0a77304549dbc20101e54ed6290847ea7670cc41ae53b1849a0b529d7ce7d008e3b729d6c60b2757442438153a989c6137c70953a7a68219da9d2c6c10eb2228a98cd31908d54e8e349869709a54e8604991aea73f00fc9cec4e301514e6e0f7812103254e66027813aa72f1a5c3465395892a4e4e3c28080a723046c0908e028f0b1e1409d538f82621fea8d7c06d235d4e36032938b8c2e0a029c4c06500754e1e39c872ca70b17ec9c1c6fd0dbd1f4618e83530fa248229c0c31d048a0b8415f537f81e2037c1518023011d4df6101812b02ad117e28c845ea36707a48d9814ea6f70c241b1c10f01810d6e1b180dd06b5204e3f88812a6f30dc41e553778176078a9bac5e50c114dce39f8722a6e30ed4389445f885a11ea22ac455004a117a9b7c05f09e64db62138456a6d7024c04b934ea6d302ec0d181e0a6cf1d042ec53658db2187430d80650852115a9b1c5f30d154d8611a8412a6bf132c2c8535d8346164a9adc5f700754d662268500a6af1b8c93e53558bee17d401d53538daa164233cc099012e19e29a8c3d70e4508ce8f583fc844708cc11180f2a69f0d34175534d859a1a329a5c17703b94d2616683caa68f0da41e15345849a0b5a9a1c099012e4cfa9a0c89f10f14cfe2f3867aa67b01bc417882b231646f40088292a67702642888860a673026c08680f2a66f) (q (ReplayFast.packedGroup 6 0x40c6ab8cb91de201d474d80771d9214b424180d9005a00742ea85d31d7607a491a861308b63b0c39186050086090c15692250ec21d943d187ab04ea085410d82df036a0fdc1f080bd1c2a06e41728ea9078e3b2a6b0cd570906357e016801d08ad1836246860c9aab0abc47c4d51855a23e26a7c07300ee353c1958d549a9b1c043a9889a8c1b01cc6a9860d1a9605f4475c48b1ab9183603980771a9e357c03a848300f200b400e8209030651dc6ab8d6108b618344758d630c52274c642c6f90cb123ae0398c8500ea08240c185d31aae120c6b086130e4648d46a6802d003a116c30681070a0e15e46a980291aa211944e988eb0b7215126a8c07300ee353c03a8d4700d222f4a3d8d5491d701cc03b8d4f190a03a406c86350dbe51a41d783611aaa35441fc82ab11d5523e416882b227e46f4007814aa91b17c430e544da89a36f2a45c66d0cd617c4310548981d20364336869d06b944c604a91308c0f179430354878656465aa42c6171e99195e8bc83848ca7195c3698652a46b00b400e9234a90700a400e81cf0285520630b9434a8ff185c181827e8517024c01f80a90ede1dac3b191b110c201fc14581489eef07049644e3b9c763ddc0de8e4a9c7707040db8e3aa8fb132c3454307860e0d62a3dc38d065646caa3cc69f01761402a3bc4830ade15f2a38c423097551a6014802b06f60f541db54618fde2272a2fc26b23b147de8fb87069a9334bc6a58d2b03723522697cd2f1a6206f46be4d2f838206dc69752c981524b2409d48bb80e6024c04c88bb1a7613cc6ec545d917a46baa29c0731bbd35860398d60a653006400393289af701d40398d7aa8a301cc6ce456fa63615ba8aac6f322a915bea28856ea8970f64a2549a3876a1cfc4d186f30e2150fe022808108821ecc3b0531b8a5a272a4d1d31b0ade15ec03c802d003a268c32d845b1402269a4d1c56f2636514c2bd8079005a0074a1989a308b62804a1f54538ade15ec03c8077205a12344d3531b8ade15ec4d3807700e600b400e931b1b62375422d943313454c6e03c8073090a375a6abc0791aae12342498ee69aaf01e40398d59090a355a72ad45d11e1280624684932145268e4d18a0111f1184e016801d0c26116a4c8c6f7076239522b7c56f224e1bcc1da83b30e6e1c3c4c888f09403198429688ec932301e403b801d00562644500848d2082268c15682812021280607480d900ee01cc00e802b1b76268c140931a932303a406c807700e600740158991050228046dd931b9b560aaca2f499181d2036403b89a30cc226441b0834f2045280607480d900ee0074015828114023fc41589460940303a406c82ad055e0d84802456f91e215bc1da91268adf15bc4abc6f707661cdc389456f80f201cc00e802b0ade4c6c25986610cbe0a04a348a0112ae09ac06c80e906c201e403a90011e3a153ca2952b386ce4aca98dc56f01d2036403c8073003a00ac98d828128e2122c24b8da705560d846e55471a636264449a89ab12b226b42e8836704d60dfc8bc881128b70d3c1ff531b80f201cc4d1887312b20a3c4d786f52871268e32d89a30a5a516a78cc54f1e31267620e931a8adf1bfc07480d900f201dc03a8073003a00aca3884b30cc20a041b094750ade35ac6d7854f133915bea3a850728de01dc03a810328ee3c642a7856f103a4932a3bc07700ea0ac40218f230102153c3b2881d0add51d603c807700e636dca39cfed0562407aa38c9a728df01e403b807328db122c24b8db6a8d709ac7f4543da5120dfa4d1c65b0cc250f24abc957051e0d3c4d14957869e255a500c96f051e2802a34c92f051e2542a33c2ab055a373aa32d37528c724cc1bf546186c2408aa2fc3611b9d51764e9828f12b9516e4b4828f13ed51663d9843ea8af25a44fb828f11f126761a7899ca8ab1984140545393d6258414788f4a8a315ec4d3544f87ee511aa26c2ab1ba14dde1ef9376a897068c0ee543ba78250ec430544988ca23d2a23c0e901b20d82a22c3d50829510e03b807506e20eb2a20c2af055a3feaa1fc8ed287b256414789aea8770fa41c7543980f201dca1bc5f10ca950d600e802b050150ce03b807507453dbe38f8f6ea863008c150524d8eca20b4246924ca85f1a1c344864ea64307ac990542d8e8a0a4a8b9c1ef03e245caa15c6d90dba0972a14c37128230f5c1e651e981fa07cc0de8587256e47a4a085427883a121c23554258486508e1968292a51f14c4947883ea843207c41b541f8a4211eaa0ec5f90d25506e31f93c2a8331acc2fc864ea82f0cdc17a835ca82b13cca09c42709a5504608e81bd0329503e37d872ea81b162c3fd540b84ae0a82a04c0bd280f0f6439154058b0e0662a01c1f9065e0fd2a00c4350dbd4ffe06c80d7084e018c01d53fd8b1a44629fdc32505314fe6085808ea7ef018431053f584661c1a9f9c3df27e3077c0f181250ff54fbe28e8683086a13529f6c2230bbd4fae42d87eca7bb06341e052fb87aa4de295ac077054600c40795275913a219430351db87aa1c8a8b2c6f90e59451e37387009feb1d048a34fe78bce181a7d4c6fb27d13e2621e86069f0f3e1c42e86090d861b1c381917b07053e1e3f988a307063e0636287029efb1c8438c91da9ef7132c27f4e358be238d278dc5f3058e1a3277fc6a50bda19d275ac3df0d3e) (ReplayFast.packedGroup 6 0x76c71d8de58a5a2352183c71f0e361c8469f90db0a5a23e4920860d060d355669f807900ee3cac6f28e610a5a395c6aa8e709caf01dc03c8e610e3e1c8407480d90c1a23e41ac82ad0602395a764c0d5026e01d403981809bcb03540e08f2b1bca34fc020852d1d914b4e3b680a69d9307a407f80e901b24c3446a8ec905be0f7494bc3591bea49026f2c0d500f201d47a08e290a5a3792795c0e701b200a400e81d1293e02f26f2c72101d201e403a802b038223541ec83df05aa248479582e305ca1c7c03c8df51bca4002183c0e901b20c1a920d4a900f251d4776c2ad200137d600e92969bcb03a406c860d06b134fe69f89c29aeb07046ba4dd781b2007417c80bc9aeb03e40544d3f81aa01cc03c80751aea046c03b8db7192e04dc24180e701b200b4014801d1dda375c6f9854b092237d46f494850bc24b4c3908de526121e3c8c794a11a7e360c76c81ab0b1a0f5ca048dc589fa115a69fc07300f201d46ba811b00ee36dc984878f231e52848e0832b01b20074a528d3f248202f417e8da705be371412182bca94b011c0de813aa94301cc03c80751aea046c0da81d70276011c69f52d380f201cc64b92d2a90b01d403985d703054b4ea4b87229baf01cc03c8dd702fa521496951e9809e47a2a42c7391dd94b4e06a807300f23bb42e28d95020e4b4c64b848301b2007439194971bd252140da81c11a7e02fc34f80bca90b0354027807300f2041c03a8d7503d23bb42e2811b25df08543d4878702754b4e039807900ea35d40f4811b00ee36dc96982150f5246c49848de4a5a701e403981c11a7e039c06c807900e600a400e81b5036e528405e52c583824b4a86dc01d00560c3413d4f77808e03e47bb4eed80f201cc77694771be53bb62b185671dbf15bc4ff4d9380f201cc6c984851b293a6e03c80731b9337dc2428dee9a7b121469e48eb890a372206ace9b01aa01e403988eb1bae12146ea4d5780ea01cc2428d7291d7035447581771aad3b26962807e9d37124c74d4ec385ce02aa74dc07901aa123485188eb02ee3b9a6b0c5f10c35356e45187069aa716c4406879681ab120c016801d08ae354c475817701a9356603b8073020e362a6a7c82d108a16d26a5d4891a8f511c306c40925dd035630680d50a26354c475807500e612346a385571a9e172c0be8d4a9a9f01cc6ac852f1a9d356604980991a5613cc6ad4d4f80e6353c03a8d4703ee01a43c0880d0b6903566a988eb0c1a436c29680791de6120c0be8ebb1ac201e403a8e9b00e6356476f81f7020601dc764806909ba035470a84f31dda4efc3af9235244a3b0a06ac07900ea3a6c0398d591dbe07dc284810300d2024c01f877d0f761eac06a821b289e3b4aa41c24305213b7e03b80791d920cac76f50db9aa605dc4755009857643fa76cc0e700521fec6c7c3d90359354e3068ed900e623ac2d3848d1aa605c46c785cb20121ce42ef500980e601d4a538d709db323ac30680791db205c47e185cb00e601e46eb90091f853666374870491d718342d39483294623ac86d9485294a3664a57c7390bb136660b78d98a94b122ca42c07900e6169c03a8df31aea171c2a594a513cd436ea51848d092e01e43098d510b4e01d401590891eb6124c28482af063e436ca428cb9294a05bc7ec85cb117e22aaa52c16f0bb545f68be8702a907520c475c07911d6123424b8eee91d701e403988eb1ab1520ea4194a308031004a235483a906528e03c94a3091a125c85554838c1a520c2049446a907120c03c94a51b02520c24694ad89263452a52c5a70e4605bc2ee9447294a12342458d9980ea01cc6cc8d790b96529e2ab89e6a94b120c03c94a50c260ed4a4454a580f201d40398d951be617446ba854b13cd1836a53848d0c194c6e1238284940324cc305460d8c1a4c6c50094a70e72125c03c94a5215546fe19291bea9570ab497c54a9867e0abca3a54a794024c6c30694a30e7252960b785e0a94701e40398dd70916376aa50cd83293f0f5c0d5548380f201cc64d8c97090e3252a21c6f30e1d47260f4821a9bd747244a74da58d621cba6c0c02d003a1b8c22d4a01940218340398d8102ee37726c0c60d26362804a21852d090601dc03a80730baa174c24281771b6235c46498dd51b1e525c39194831b0204846d2832b1ba5369624280731baa120c016801d08ae137445d80771b62377c91a8da30486041c03a8d7103d2141c07480d900d221848d787a508ca086c14283f705560d846e346158a0e01cc034949f1b86025c19288610ed6528433680eb01b201cc016801d0d361a7430a80c109aa369469e8deb05ca138c055549f81d200aca4f82d729431a54336549f8d3a19b2a4ec0e901b20d72a4dc69909a952560d1949386e20f32a21ca010c1a01e403981771bad4a7e37d944294034c6c306852d00f2524c2ea949502ee2804804c01d090603fc03c807700ea00a42468f41215e40b40f49235201248943b287ab253e0852a4cc8cb23b9525e016801d08b61a6c22b549580f205dc2468fc2a92701e42468177215952469629224a8df09ac4a454699be63bc624990da9d970f7c4904d63913a45e44a74d5180f201dca3790409973125c8084613892e43aa306c52d0c1a184c03c80731ab23bcc6ab80771d92120c91a8d511d85184e306807900e6356477984971dde)))) (q (q (ReplayFast.packedGroup 6 0x34fe90487d7278934ee1058773197201cc66988eb063e22d4202817d1b2604140f480d5023601a404981c108c614b410a44638f521e948d8886108c6052a669c773116a10140be820b01aa120c0398d931d3607a43869489293a511ca4582df07ee0c0c69e8047199b0704662c0f9266132e603b8073090a36d245dc5450dbd22d6105848d0416122c06a813700ea01cc0c18405041603542418073090a141c6f688bb197222d466281f51bcd331608d807300d21d3404980991a8237e42798d5e916b01cc0748109116932e603980771b760e346f348bb80ee01cc6dd80e9063e22d688f8dce880b082c06a807500e6007401587731ae2046c242850728a6375465c81f70aae33146e38405008e013469d947f1b45101666684dd117601cc3b9848301aa01d46b8811b0416141c2428dd5197207dc2ab8cc51b8e22d43c7876d1d92514c03b8db1192603a406c8069292e48d46d182430e8e108c6ec84f3080a34ec07e921d0155333603987730906082c2428d5f1ba922ee3b98073041612146ea8483117613746af4cc580e601d46b880771b620c7c084945c99733b243b98073294601dc03a8ddd0baa14b465c807300ea35c403b8db1071a374a45ac77300e6035403a8d71023601dc6d893091ba51dce246820a861301d40c3430783ee155c0a5420b860e34fc06a807500f23d0408d820b0612040c3b985d5215a07dc284807500f23d0403b902d00d20e8c84d832b071a22d43a64773860e01e403a8f4100ee40b42968773071a32e61d189688ee701e484d430981aa01d41838073026e061a183c20b1a7e01e41838cc50612125c8444309998a120c1848d810416035469f804100f20364016801d02021dcc6668d51055e0c7c8e387610f46520465c824325f20e1c6af84f708b6181413a82df017a075c391840b2355333603c86128ee701e430981010082120c03c8d51055e471c3af87610f1a1db43d1948119721dcc24b8e888ee7090c016801d0ee60b9c26e82750c0a11623b9cec30ee533160be820a8eef0b9c053477380f201d478f900f02364c22184cd3f00f2082c0be830888770d341ff43f18926437a184c4971de10c1e20394468517075c391420b9a7e035403c820b1f860a2c7dd8307293a0c2403c8cd31a8d0c1e03c80751e26046c03b8fb30082120c034802d003a392c04980f7060e0fc43b780a701520b7c26e8df51f5a489412187610e8e10ec22b8fd087e301e472580f700ee3ecc2418763244a3eb47ed923509263f42183c0791c9603dc03a8f13023601dc7d9804101d2039c06c8029036a38ec0d583b91f9607d4195838d2612465c3ca82ad0f7e3eb41f883f706b20b7c1788fb500ee01e47d98247064a03dc049848300d200b400e92090fa61f5c3b187490ee6489443d8fad09ba10ec7ed87771fa10a2e06a807900ea082c789811b00ee3ecc69f91c70ebe1e349848fca85131cdc391420b81aa34fc020848300f201dc03a80ff04160a2414581e91e4e3cdc249852d238e0abc7a98f5d0ec21d943d187ab043a01d403c80771e4e00b400e923508b63c7c3028243069a09d2145cd3f01aa03fc020848300f201dc249852d042a1ea43b1807f24820a2c8e3903d246a410a145c07920fe48d484542899d92120c06a8d3f0416124c14584970512046ca278306851701e4241807705163542144c07900ea33147ad82891eb90c1e020807903d247fc908838d055a42fc8649235201d0a2e676904305131c346a5420b81aa07040da8d3f01fe01e424180d900ee01d4034801d0926125c1448cc51e823c9c7148f531eb63d7405f80bd0e1a13cc16f8d4b1eb23cdc66680990a0a471c157875f0ece21843f5820b06a50a260da80d51a7e124c0e0828b00f2120c06c8077003a0a246a88ced205a398481e90430e1a02fc05e8d4b09e613dc80f903f013214141838dd724823fb481c832111550c1e03c807719da1c346a592f106210a260f480d5036a34fc2498307092e070407f807909060a2473c8e8b195a3a243868d4b1ce2333415791971cfd0a261458d3f00e6035409b80d900ea007405f80bd0d3e0a240c084831aaa36046a34d5580f252b46a342899aaa333406c801d017e02f434f80e7005206b40d583b9092601e4279858d295a437439185cb0a120a2439c88be9aab3334073802903d206ac1dc80ff00f2355429382889aab026484382af232e4312666c079063e0cac83b428981b2007405e82df03d2046c07f804100f201a443087790e9a1d7c8e0807f238e49041448dd72412413a183c1b7036a03fc03c80d900ee01d4034801d199a38ec7c28f971e0a3e7c05f81e909e613dc7d08d47013214147c991c7063e469a145cd3f01aa01e424180d900ee01d400e87210e361c7c18385df051637140da81b70926355471d8f851f3e02fc05e84f305fa0c2c7d08f971a8e3e2c7bf80990a0a3c1492083251155371669f80d5060e1c6c2ef88cd0516171407f8041090601e403a84931aaa371403f87650f5608540f481e71e0937161ee83df01d2036494b4d558e4201e4016801d1db23cac2c68dc51d050a2e38d83070bbe1c8469f80d5026e120c073802d0052007405181c1119a0f640ed87fb0b1a13f42498457038203fc03c807700ea01a481e8f5321b2046c0f484e30a0a0a2a183cec91aaa035409b8079060e) (q (ReplayFast.packedGroup 6 0x3544d350038ac631327f6c253066e0b727e8c7330e621be46b84fc38de61cc27dac12502853ece1db8d0c9f5b040c9474fa180ca4c1a7cfc0f926193e5e10381569f17040c9634f7f83e247527b7c04f02791dde08287768ab303e42ac4f598e3a3dba7a9c10324993cae03793bc9e4f14248714f1f864e4cb278dc2052629191e29086468ea3040c3a848d58d322352782c11d29493b0e0248ec29de307cca024eed81fa4ada76cc04726453b2e1ec93689d9303f497642bd864e0af2450c50d1141225e1948896912b00fc44a4d8d84aa36326a0c0651a8134be2828d2e9d37081469d4773821e1dca6bac0471ae93a0e34c8f1a911b01b444648838226220a43dc0f710f539fe1ea83cc9cc31ceca074e578d2a4d8a6a3c2051a8d1f0e31987c29c971cdca214e2980a64fe26fdc205220537d634291629bcf1cdc8b64de5866e44326f1c6291ad937760d185949baf025404b93469bab147c0794dcd8a460ce40794da99b9a36a415790029b9b0aac1568dcc9ba7147c9994dc58dae0f2a6e1c26f05d936f66de89250d2a24a26dec69d0d3228126dac2350bbd36ce12582a09b5f0dc41d24d9b84d618226cbc26926e9364e19982a69b2300d401082809b1b0e541524d8984960a926c2d3410e0936062f986950c3935f69d1868c9af704046b64d77a32a02026b9c05723ad1f9e17087e69ae3147419c86870d7935b6994942c9acb091c9fd4d5f8e721cc26acc0610285355e85990bd0ce241621f8c48d07e1355637e85f10c9d21ce08983608c27184c4398dfc8c2712343094a1b807e286a6a8c60b1a9739743604d47826650326a1c10b262d3506178861704ff093413f4d3d8dbe10ac698c5fd007534be20f84df097532e631b941e944f094c8ae4a1b81ee456a50cd473055e3bb2508c6970bfe13243454a0f941e284450d826b144d284613282691475283e5078a1904de28424f6c0a100ea0e841cf82570dbe10d401d492b97e215945fc48d5859a0c4245ec22d07ba22d639d84128f871b4c36686d904ae1ec619982a28ee70bcc231c05f0179101604a812103de467a200c6e70bca49d4381420b939615944e141d78c52508a06ac0d508c6082c246807500e6122c6bc40d580ea01cc231840504160354246817d1acd0356105848d01aa118c03a8073080234b40e0820903ae1dcc09b81e31bc91006039846300ea321c3b984050416035424187c31af614b43868d4b1ade1ec420081c311a91ec66bd807300ea01dc6b58483005a007422c86171ad20aac47c440180e6118c03a8483190e10143b98d7b0e1a352c6b7852d017624841a588f883af118c10581d7087212246ab41d7880a1dcc0be807500e6118c105848d1ace35cc039846300ea01dc6b58405041603542838d7b0a5a041ca408d69009a090c2008d6f063e1ec46968f2b03ae35941ef81b711a91ec629680d503820b9c7658de48eef07043bb41d78f62036403a807300d2007479580c1017a359427981d7023a35dc6b3842303ce467a3d8c0e900ea01cc0158097012602546b68d2d1aca0bf41e382d48ee7118c3b9840504161f0c06a8d7b090636042e2807500e600b400e817d1ace116c22b9497246a181426e8d690f62351c6b747b180e601d403b8d6b04860c7c15588b500e601d403b8d6b0556090c026810701b200743b587a50f6235d413a8d2d05be0d3405e81b5043922d68d0944905251f0e2468d568c2b072c05f4559808e4b12231ccb90c2a118c0518483005a007422b949709f9118e10580d5080a22d43b986151972120c6c0817d00ee01cc2ac8d591b7236f429680990e1a118c6a58dae88c701cc03b817d1b16118c1908db288c707a408d807700e601a4231821b07f236ca2acc0d50416101445a87730c2a32e42418d8102fa046c0398069292e15646cb94511a62026421192351a8e11946c48d8d009a090c155831f0f8515662418615005a007445a8d2f08ae035410587731972525c27e85790b8a141c6c08561023601cc45e85570ab224ac04c80951bf636142e98f2b0e4524ae08381e9023601a423188dd838608522acc20b01aa046c45a8561080a18542838d2f0af2120c016801d08ae22f42ac817d063e0cb419280d513da04dc36088870fba070c17588dd26ee24aa4f6d3a50e0122f608381e90b8a01a445e89ed029646c4a3d91af0f520c7c10d8d358eae1c1a698c483292e141c6c0811b00e6365c04c8d471b1a042418f91af03ea3642697d4771169334e26e845699731854241802d003a115c24186151b0210142788d470c2a13cc241877300ee01cc65c80931a6a34e46a292351a660aac4594cb98c2a13cc26e88b50ee610140be820b01aa04dc0738073005232e46c68d310a0e51440848cd303ee07bc6cd8d7d0b1a3b640f181ac99a7011c03980771b160c7c03487bb05ce52046c44cb98c2a13cc26e88b50ee610140be80d50236082c073807700e601a401481e919a634d469c8507020e14b418f8cb908c6155c10a8d43036a34bc69dc58d0359334e0f480d5008e03e429692c4997307a408291ae91d709ec310461584161dcc65c807319a623ac18f88b5080a05f46c981051d361c340f480d50236120c0348d3b1a7a3504242852d0436118c04b80031b86185490b948a9a8301cc3b98cd3041623ac45a840502fa364c1fc84851bc5) (ReplayFast.packedGroup 6 0xf642cf8b0d17ca2e4c1a683670dd651fa475c3d92a6a068c167953d218a272c4e688eb0e320f3c1e6950522cd23ae1ec95390282546c22488eaa8ff1c1446b88a7026e205ca3f81dcaa7b54dca9dcc130a5230baa9cd4f303c2017402f8620aa6f14b49fb5535859e5222a99c8a310be18b2a98c6a30e5954b687e952384ca2b3aa83c24d2a0d54762f8861ea9e707740f0810d018153be011803908ad530697d8a270df65312a44d4ef0b3e166461653838dc617c49c153f79812167c60953a7a74e1c0a9d0c6eb0dce2e8281ec69b016e40f28b6c34b298144be1a582e8a1b30d9c375838ea18b1b6c1e650b5956e166455c402787b20f341e7802706ee547276dc34907f534f67148180859f1a6c1ec82cf034652241e683cf0dba1b6c1bc809f0b2e431405b845327ee0782167c69b0dc64364225844d08a60b3c897835f134e5444a8a8309006a48d469e866a86bf026c05084fc859f436422689a7059e0f6449c94f10e764364229844b2a2a53f437d83b686130f64a9542cfa1b211342be82cf00e60c22167c3d90896114c49c916d29e21cec22685630afa5444a8a803529fa1be4393872508fa546c1e594f303360b3ca9181e304560d7c07985031db63d0c837909d216a42ac73d811b03ee03f419085572741548e058936f0a4a03ca8b6c6fb2a5a36ba013c09d004e546a2b1d52322da158aa97cfdf0b9643daa7ec0350a8a53f2a96c077144e54aea8883caaa5300ac12e82cf01e5549e2cc8c58aa3b5474a8a5523988e31842b38c12a56f02741e650d98d364adc47590d8a9e74df4a798156a1b31a6c1ec85012a46026c05b86d721b20f2aa91c69b0a02548c04d80b729fa54522b1cc4f0ac6306aa92d1810c414ade95b84f8a1b3436407482cf2a29548e1ec86dd2a261512475c039004a17d447555218a361474a3d551f8bda1a9433b4b398dd61ba459c551d81d20b5aa8dc3cd079e027ca885519813a027c1e755178a4644b2a8ac3d92a2200eca89c19f0799520637d95010796058ca40551186ee0de401d550f8456078c0858182aa1b17dc12e550b865652aa5c1c6eb0dd22e0aa81c3cf079a027c36b9502a81350249f45509869a0feaa83c33105ad541636b93c6aa071cec8b383cf278f0ce43974ba98dd21bac5d450c583460f64a7884c70e4e4f1c8629166aa030dc437d8b6d075953fe38c872e9beb0f2c6fa86dea9fb1b8c1bb85f70dbd46de03691b6a9f708c420a54f984ca0dfaa7bc6550ca253d62908478a9e703b48b351ff8d3647faa78c6e30d36501aa77cc510b3630baa71c6f706e20f64a7154ed85724de2a75c57b225553a61329472a9cb539462f54e78d461b02a72c5a114c9538e1e58a2729a9538662f94df8b32315a69ec6f91a79537621384d8a8f71cdca3d4fd187aa3f4439d8dc48fdf442c44e86c70fdd536e3629462a9b3016c05e54d792664dd2a6ac3b31b5d534e137826b14ed32062f68c8098ef31dc2cd8599188131de63b859f187d3006137826b14f92db651383ca9473300451c859d16d930062cc85a1146d2fa6a698be90b363002a69c5990b3e2f9aa68c26f14e9456e107915aa99f1b6c1e554cda2121c02a65c137129d2b461328ad0a99331542cd8c32a1b3436416b54c7973616645ce54c5875e36baa61cb170b322c62a60c26505d152fe29a8b14a97b09bca5454bba97616642ce8a5ea97731442d08a5c8eaf1d5c38154b986e20f4a9d5d3ab1fcd52de19f947ea96b14d46274a6f84de09ac53750d98bee4362a59c06508b535361b38d4ca963043405e54ad8d961b3432754a984ca2aea315c4650ace18aa0d3c1a70b26529e36a87308c5718ac38254a590aa226a315c8a310be18aaa51c26f29431794373910aa93f0d9c3778752a6b7188c30e845326b552761358a72a92f51cc5d152eda5da316aa44c3d90346164c36e83cca90b09bc9ded3bd220152065138daea8ff08241ff547b8de61cb2a3bc6e70e0551d6137947386ce0dfaa00c433280151863678722a8bb1474079545387aa524aa28d44f14aa167c52f544f8b42168c617544997ca168c52854438aca296aa16c5651855508e19f8310a83f4fac33d540d84be0dfaa04c6d71cfd501637d8730a7f70dc49c253f9885a146426a4dc59b8a1cc29e2c3b703014ef61b39460a74700dc26d537387b643729b4c7371f854d8e06a89b0a663522c311532d86620b72991c035006e0b7407884daa40303b40779200a62f06349a353158b322fc2986c1e1026e0e0295bc02d256d4c1e370873d0e454be619f83fea427484c38252ed8aca3122963c85b11094b1610f80f2a56f03ac26d5297886a136a947c73b0e5949d637d8734a49b1be42f88658a48310d4213861aa46b096c126861ca43b1a8ca07520185ba00e426d4d858dce361477f51ff889a38d28f5c203025606b28ebc25f0c414756a308706a367196c2f891b29ac3196c6b051c78bce366a8d9c6f50c9d46ae3f6837ea2db15942b48c0ea2c748041ff515d90260ffa8adc3ff23d61c0a886c0250501440e36587229f0f09ac7c350e386ae0c627e8c73b1fa143763709372a1b7119431550d9849a1882862c0e9007542fe32f8650a15b1134310509b889e1402843cd632201410e1199100a07f114c13c8620a07b114c280503980da46ca49ac0d51269403e1988360934f))) (q (ReplayFast.packedGroup 6 0x227443b957f0d461cbc39986cb0b761c8ca9485e110da1a82130c0e516da0dc486d80e516da0984368802707b21a8493f42618dba0d941b884dd27aa179c013888504c22c5c56d8ae9297e3532130d49722ce179c49f893b166e0d3437591012b0e4eac44e88a3114e09c413088930eb2205c29d853d115e1b041fd87470a4e14bc35483eb0ef1525e5ae948517354f565a38af9290a2e0286dcb65163e52145d14b6daaee039486d8b6d16ca2c7c13791d50d8e31425b6c5e727aa2c5c56d94bf1a9a2ba437d8b6ca7ab179c1a693d504de31429eac0270e722d6c374870111461d6436086a30d4a555c5b150db81ca2d1c5fb8af904de2ea2378c6e90ead0e2637e865081cb0e2437883710dba009c4428b67189e2c846368ba518b214d407246f18de2559a389c26f29391bc6378802706e21b5c9b88bf7163e2d941a694970fe61d6438946f1804e1b5c9b886f0910b16e49ae46f186e20d949ea85e7110a2c5ca5f8b1515b62ba4378875310c6366c53949558d4a436a442c5e72a0225545ad8b47166e0d3429a86f10ea6221438955018bce25545ae53d5804e0f6498386dd0346165c27a93d4a9c71bd439e85752983197c38754818e7a15d42f053718e7a15e49b84389aaee0e24ab3947f98b2166c61b4389a9f6009c39c83d9256e51fc1c48235082610541e5833105ae00ac6da85e10b7603cc436c0b102ee078a1c4c86d296a2c846368bf90bce520437286fb0df22e941c48c6aa90352045b3486daaee31621c4c34d0d4a1b044438889111e224c43688170c5a0e241fd547faaee009ca7183d9256e1b841e6947f07b2009c39c86e10de65302072c5e701c946368c69374a9f70f640cd83cca903313c5908c6d16da179c0728ba496db009c39c83d92a0252045b6816b0bc1537e11785e0a9b708bc92c54c19bea1cbaa3fc19b0e720f6436a8545005a10ac219947f278f4f1c1e5547f8e7213ec0e580b10bbe16ec079543da9b61822698c5fb1a6131466288608a513159458a4e439c86226a167c34d0b9e0ffa072c26f06ce4a22013c2cf004e316c167802707b20394a8181a32ac503960728027059e0f645f98b1b2ac6068ca498c49173e1ba42b28b6106ce0d34a3f40e5804e03941678c669ab747cc2984d3faaf243f2628c85d1ab52ea6a7d870692570c7469f402787b2009ca8181a3125653040728c5f18c22c646238c51173a179c5d48535287a2d7a6a6c6eb1a992a8615c86a30ced272e28884ba9257009c1ec9503034624ac550956d1396537aab6c5991889272e37485652b125602495c3d92a060394ac74027804e039462f8c6116322d7c4e58c46804f0394495958d004e166455094df298631144e5c26f0bce1ba4885402781ca24acac683d90346524c4e595770dba165c263956d004d272e4e59538aaef068cabb558d87b22c845b3826f2b1e0d34ac6558f8346549aac6d493174a51cc3f983cf0fc2562e15c82e892572fe45f68b4715f22fdc49586e92b1309bcac3c70129f744249f14377a9f603ca072c37701ca0b3c62d55678dc2559a1bbc0e506ee317aab3c3d90e6e559a5b6c37116da36ba6a5c34f1a964f8aa89c865110e1c4aa1ec26f06ce50f2a71c3d92a254a26378928928e50dde07285e706ee538c6288b5f188e2e74ac385350de20d9c9445587963251d45ce54d184d65342438c3670de221c2ac2c5e51125560e137834905d156062cc8b16aaff179c33b557d84d624caabcd3e30fc621aaab6c141016e0782a73c59918210396072837729cd558e2cc8c52a9cf16642968c1086ef0f640d1957706ee0f3a499d47312664f8aa31c36722cf09bc7e1d46327c51c4ea738de686ef0ddcab140e5aada15ec07281a30336392c32f91671f8655e2072c57b1c96197c37987370e261b840729406aaf717b437786a52aeb0a3c31651678e6e03c4abe4fc38e6e379c2918fc281cb55d4abb916701c2038c0729578a2cf1cdc1ec957b22ce03b4abec5c31f8555ee1bc83772a4255ec223844f227155ee07586db0dba13ec05b951108e610daabcc5c30d7a51eaabac3d92aea55dc36e8597098e13c427a8481095a05e40ef557787b20f32abac5bf09861652ab9c51b0b8555c628e940109b555b6ab682cf2adf167c618556d8b3e30d42cf85e72a72538c5c98b0d06ce2556137895506fd525e1379496aad751d4586556984d60d9ca3255678d421c8aab2c4310901558e6f3833905ad558630d806504f5557e2bd955d8cc2392aaadc0f106722322aacc5230b85232639d88c8aaaf1be439755558d46379aaa9c34d06962a6aaa8c34f15ed553e1a6834b153d553628d84d6aa6f0d2c36054fda31e20a29a5cb5f154316645ae42cf859e0f6455081a329fa45549a58e4aa9fb53f4167873729e21984a9b554b869e29ca550c2cf0e6e2a82aa4c34f14e9551e02f81e0aa8b3a9430d5543869e1b02aa0c34d0d8154fe1a7906eaa7b00d401c8544aa77114430f54fd859e53f472591550e6e53c41ec948903464d2e0be934aa9fb1cdc33094f12a75215642a8884a18b00e4a7e48eb869a23aa550d4f1291123ae1a58aa0859f23ac16790c52a73167c5ab5535aa7a3182862d53507b2068ca8190c52a720b3ca9ec59f186d54e68628c60aa0b146c26a50c5aa6a068c16783d9292623ac4e5c9cb0aca167c61549cb8346) (q (ReplayFast.packedGroup 6 0x51cc4b4455393ee0a3435186e70e06228c3ac85532a86267a2a9c28d01d603a435e89f70dce1c0c451885f0d4622748bc838b28ae18b42f289f50d2a1b8c39d89490aa6476c4bf45538dc656b48a4892087170ebca19428d9dbe0a3407580e700ee1bfc32989f70dce1c0c44e88a31136217c3fb8e610e7625a4a2b90990d4a27ec1c5838f06ca0dbc4bf8e7f119240ec399858d1cae19921c5c6a513f60a3473089690e761cbc36589e72a5203a406c807900ee01d41ae89210696407c79186270aa60e2c44950999cc2515c39d89f701d603a40738077005641243168cf50cca178c2f689fb1cae1a5439788c90e661a3436b858d1cfe452416a5027917e0b34a6748bf8d324d32329c0d5135601dc03c86530cba27d41468c851cc2178c4b486eb2c2d0a3603b8079051a49344fa865301aa26ac32f89ff04165864a378968851b267c1a780d901d20d8445f89f72132409c2b789ff0cd61b9c38188a30eb2082c14650279dbe27dc06c80e906c201dc4cf834f204e1a944fd8079203e01d479191870a9e279a8c3c99f13ee1b9c38188a30eb21f2c06a89ab01b203a41b0834f213222fc03b961b13ea17cc34a828d20460acc25291d6851b03541a7909900f201d40398069051a5874844906b1b963cdc846817d094a1aac7dd907f020607a40229186ac3b18a4360509980f201dc84c908b0c524092b0dc6ff00f201cc30284010cca10e42575619933e0d3c06c80e906c2181437f8077070e58644fd961b28ae1994812561b80f201dc2fc8c84ac331bac2f39617a4d22522a37c07900ee01d437e946f0cb2585636d83aca8df1ac44fd85e728de3142b09c20b13b9578632595a68eef011c3bb4f1f83e23c7a988c0bb262136d63a08db4a07f1a7c81f48d587ae2352761c0fb1d853dee34b8f7a9db303e476c54918d3a578246dc6f70e7a0ecc46d5221865e48823a6c06d0e9945ce0f39172a91f03fca48531980da523a7a9c493008a0202440cf53091a44fc4408017000a4c62b08c057101d45768ae91dcac1f0d5c1aa80f2abfb1ce4afe560d8df21aec397560b8e721bcc46d560980c6115ab03c5bd0bbd58163978339278e0f3c09881ac846708cc381560389861642b00c335277157fe39c872f066a3df2afec5b90bbd57ee1ea8412abf30c6418b835505b9438e05790e2abef1a346f28658abeb572c1ae55f3813a02842cb55f182160302af7c17b03c5574eae98beeabdb188c30e85f508ad57ae36d86d3074d57a63cd8760998b011c0f58cc4abcf192436f55e587ba08d40f155e38dfa1952adfd5bf174957862fb82770c3948d691a82dcabbf068409f81e0abbb0dd43fd5599a616376c8059599055a40c2aedd0151bfa0ab48234e958bda3a52aecc2bb05d1575e8068e7d05ca4162aeacb5d0b362d5aae9c59b17c94fae9f586769027099440955c785c20feaadec2b92b793fde38d81e29ccf0284ae34e599cb2414473982e52009396672c82e105ce399a72cce5905c63fdaae8c59f17c9573e06c80e906b155b60d0956cab9b0cc416c55cb86620cd434655a98be61874ad495c980ca186a776c04b1dd9558636d824f2ac14cde01a9336ab8f109c01d55c58236052aae1c671057d570621984d2ab7f2e742b48b88ab7b1a8c34652dd874a05ac1d65219839607340c54edb823a4b7490c8f1e90273b6c40991d8ab77131c27c55b98a860684adc95050b2d56e62c8859309aa068489c54b5a96a3162adbc19d0b2556d6314899cab671b54a7b55b18dfa568c36f559380820202a20c85b0ced368eac98da328823faaad7c265056556b613291d887530ea409786deab57568c1d255a98be61a4490a861cab470dccad45593ab46564aad4c3750075569e19d82a2ab4b40c480582ad1bb5568e15882ab1b6156860ce821f03b9567e6ef907121ab0abc81a5097a12e43541fc8fe2ab3b078c0f0821f0ff5566e05d84fcab33376c50d8e7aab2f1b741d25595845e176a7e2d09d20de0fe47e25593a03651046e35591833a165aac7c12702521b7aac6c57b0e1d562632d86f50ca94b1611592c4ab03077c0b881e0aaef0ecc1d253f3848e3dfa111c22301e602bc9f9556d8a86164aab3c3e3256514ee1ef82cd0a76068c1e7453b8a76559ca44453baace14ec34c83df260e51faab3d5670be61a64166869101421a341ef80bb207e3ad42648317066a09dc1b080d9022a00ec0cf81deaa031f3c3d2453b8d3217cc16686910d1a147426984272ace1bfc30d802d22321a8c1ef950101ba02bc18a833f10e61ac433584ad0ac214eaa80c5f30d320b3434686910a3a02841ef86b72a0203caab3c6e32a531a648a4550183360f3aa5fd35d1bba150426a51698e8245a2a4ec3350e5d525e1a683ff041217829eac51f0965130627e8f9d098244ca8efc6e91351436e58a856716093e2660c856718992db65ee856717d924ee62285671821039607280270e721584a6f48af94020dfa442c5e71f1121b685e86bf20e109c615c82708e8f068c2cb453d85ce286a138c4b70cf5098639c85d90bc216ec111425b8bce19d2072c26104e2096c86d80e484b7009c13083d904b61b5c11a80e50e821054397833f0d4614ee9d2870684e3009c3a0823507b2477a12dc02704c225b43a0823501ca0f64a7d83cb082a104c15c8a2706620b5c383825b049a) (ReplayFast.packedGroup 6 0xc22977c11b03d24bba57ac41f097a50842204ad780a657c2536caf515ae09ac536543d8dd61c0a7b9c699059a0f3c1e586db02623a6c3484e37a87a3dcc71b546f8d36188aa2bc1250252164aa1ec1c11c6d38c60e081b71c6150ee36a95969f1b025c04a8f8c9bc714546f1542781ee020a9eec1eb020e1e029e2c6bd0a461cc2758c33905b93aa6377828f071d332e87f83e30ff932968069071055640d2651cca5199607046514ca5837a06dc6524ea19d423852723ce471c113a8675d81b91d51391e75081b91d6138de72381b71c6d3dce0de8f72a7832b54546826f14f92dde132826916ed4b4607c81c11aea4b4410e4e259c4a03ca8ebc04323ad4e5602180808fd31eac3f4534d8242052a7a6d1371e994d260908194a64b0f740ef52dba7920b52958c51b0b1a504a950c51b2825498e1298639054549362bf81aca473185c4d551fd8dfe19b28ccc32123313c0e0f58f02a3af0ac403f51cf865621828c3c4230a1a11b28b7c03f01010f061b783c0a13b08140d5509983d247f40a44775904a1dd2822c057050209ec81dc69d0c353d8e1ef8699260d3b7e39e85e09b2b041c9584d8b8be2196c30e4d7b84a60cdc1504d67822647ba696c519085a1202628c01300320a124ffc4ed05dd27ee24592da875712941d549f7884e54122adc6950ab527d628b86ae93e301b4037839293df132c2cb49e78b72164a4ddc33b054d16de2db85d88fdf1fbc4dcc6c328791fbe3f7870293670194931828293570194141499f853a09ea4c5c6d90b26165c21a95049313146c26949838d2e43724bac4d10b2125c63fa91d892df09b48ec49698aee5652329c5e710ba21a4329860892cb0194733495b863e35ea4a4c1fd0355251634f835a926301ac91c492f8c7e4bd248fc041023a06dc07f81952bd2020248bcd8d0902559401c839b0549243e0fb854b2b8923de289942691af141c2a79426919b04442f048c38a1a108c23548b9823a079c0ca48b182563a6a452c041272919f60fb92a08b571074243843e8abb35d4992888c8ab717cc34644698cfa2042233d031071a4272108c10101050836135946483f70f941fd40eb81fe22340208d76815b17e445f402d8de6584c2b789dd005a265c1468599015a07ec37d86e50e0a229c40b889d22f21bfc016896506ce51cc46b825f026e0edc03b807500e6060410483ff067e368c47b40ad83f61b9401680ad01d60d9c46b8137070e082437f807500e64f12075c6fb12b902b636a80eb0b4e164c14681fb0dca1c1444e87ff041a00b414686e50e0a229c40b83ff069e02b42d588f4815b0a3438288a7102e0ffc1a8834f0876167c2d083fd064207e444e917901aa01a43be877910121db4056821123ba235c1b383f4842301a40fc88610ebe1dfc8c5877d227e1e2403b807500e608440028007009a0104a39874d052235aa108c1f900f201dc03a8073010608446b38d951b160e3408d92a084230a342d080e701b201d4039823f039634b408d813a841b168445841fb81d6169c14686d50df624bc880889d114e1ffc40b89410b5225140fd83e312624d742d088c283f707ec9ae89310b260dbc9ee41fba2de230a075c6fb0df20a343728705114a245c2d089c31136211c3fb889d22f20354075893512b226bc45c836728e6235c23481fb08ce229c40b821102120ffa0fdc20d028e0fac8b981fa88d3046c29c855c88cf013406a807900ee01cc034813b0f061e243b2808108ce156c6db85372781119e2348467287503ae49e895d0dca245c0168705123e22748bc947304be04dc45388170dfe01d403980eb278a01dc039820902fa0ffc19f84f19b4623c2075c28d0b42233436586d501d6039c03c807500e6060c104904307c6243c2cf89770b861c9c4d984ad0e8e13c4a03491f91ae0d9c4ae4917805a265a487c07700ea41141c68f62921b1a1c26a467d8ffe267a016c67d051a25a449e820b01ce03ac2e1802d11a71684466402d8dca1be437d8705113a219439d86cb07ba1c8c016897111a624342cf895b0d3625bc137937491a71a7c2cf895a805b1b2c1ee873b0e461cac37286f90e0a22748bc86d70daa00b42cb8747031a234c487869f122d243e487948513061a6c48bc59f12e9234e3ff86d3268e0ae42cf869311a6247c4dd82bb122d247e34d8919290a0aec50148d38d3e26ca016c3dd01d60364016801d096e163473f88d323ba04dc0f084f529360302469c91f131119f6146893d0df21cec36586d511a616442c989490cfa1cca48fcd8513161a6434a890f290a260a469c91f07ba16642d088d2923f1bec39d86cb0b32167c391896513720d9c34b869b0d3e27c44f79167123d22de36a8fd10b2122c64588dd726ba22da4cfc369078119f607580e90cfa1af24bfc0ff0426473c04049698de627724a4c0e70052476c39183dd035523e61b48752851b0a3447c438f86de0f8c1c74653aafe097c15c83108aa701e403b80750dfa5854af1428d8aa6252406a89ab0ade27fc4cf86530cba27d4135828d13f6179c9f1926910d61bac3fa896923b24a7c4bf428d8aa61ac4146499f8df2154a490c3d72691194e2b789ff1292154c03c80770caa50e42f189f504d6082c62846278be201e403b95888aa7154c4ff89f701aa26ac4a4955f13ea17941358d9b10d61fd48ec897f253e))))) (q (q (q (ReplayFast.packedGroup 6 0x56ac1c3806b00f603d40c58399075e3824708832b03d62184a5580971c0e382c178835aadff06d40d556fd822a381407a80df01b6384c9d48f5309261d7c3b48819108634bc298857f0b8a172c2e18e1aadf707ac1908860adeb025c19391bcab5756acb7b96f52df3058c70756f782d6383aad5c16700ea141c282850b1c2a385c70f80a1085a34b489a86fd0c96022cad556f58a0632840c5839d072e3874283850b1c2a387c31b9564ade70a448c98086ade30ab4b77ce0f073238229c4c42b27115bae03b8ca123ae01fc703803d0496011401d842b1c255b26b65810700e2141404c96eb1c1a498cb6496ed23795baeb7596ed83d63842b75d30b2752044cb5f810700e2141404c85d113f620ec42088610f560c6c90fd21f04355b26b6481e92d623802b64d26300e20264282810710c220ec211882b08da189446196bd020e141470c89fb0a9e4ea470084a90cd6059c893526386360c7418f83231c1638249318e1ead8f0c7c28380710212148c28e8e1b1c2e0264b638e0503da46f441596c92d97122cb5f56c99186155c2a48e0102d23862b63c0990a0e01c4b6596c9105646f40fb96c6add35b2c70681090562010c041875f104e5b9470f85230a3a386c70b88c30aae152470096e782ca3862b72c6bf1c195b8e0888d2b2d960ac40218084adc3095412996df87ae0f2ab6ec1571c015b6e2858e1eadaf5b5c01196d9011d5b5e06f96d72db3128c70e56d7807211e2b6ac47901be023ab69d1f52da3101c70756cf8d7e387ab64c8c32d8e153cb6456cd82f2383ab65c48d091634acb64c17b1c315b1e0b08e00ad8b0e647075431a862023ab61c51b2c2d5b0624e916aa637025c98d56bf9c325af60bf8e0ead77042419682af1bc712346f156b98b1a4542726c003002239328cbd1971c015aceb598e0ead6f4f4470556b582ce05ac695848f1c315ace0b18e0503ce4df470156b182ce383a317c6350c5d5abe32e869d29155ab624d8cb89c6f0f7c05781e29bdb12142468dec918b38dc46256ab81fe084ab54c4eb09be385ab53c4df15e932fe6708cbf2d36337ab52cc952c823262af0c5212bc15a8e3719260abc35784325803909015a860f4854f029d5a7e08d874ca29f025c8a747b78f121edab4ec1d32d2d5a6e2a78c4ead33019422e53db81ee4f6ab4bc05b0285590602f86e32c815a5641e883509795a4e0318142ac83109cb204fb38dc23ecab27cc4f0dc25a4cb27856516cd5a4eb2786e30dc215945b956918a421202b47d3d1279a0c5ab46c6e1076e343ab1bc05f2c6d5a2e8d793192d13005c23556878af21c3ab42c2270bb55586ab0827cad07168450b5441826206aa917ca7f14de2a8a0c9c1210ede1dac3b891b10f321eac942922f03255076089916b80b2023a4d5c45b007226aa4e6c5a3186527164e285651399440636e8596939344048b590fe936f27242cd89b6a56f026c04f87190e360c5a8a7c3270e9944561ea92b69ed71a7c88a4eaf8066120274fc0a1013e50723edd5d9057651043ed48e191c23a7a71fce3f1ed606f47574ea186e24ada720c09f013a0dc48a74e3b837a390269cc3b322a934de71d8ea09a6734dcb418d3305c234e2b41c2e305ca3682b40c1b9042959fe415846cacfb20c49ee567b813e02746cf4dbf813e02741eb83ce9b3f0f541e74d379a6e367c1738dbeabd31be42fc95e8acf30d84187535b8d364d6ab3bc45f09f959d601c803706f559ce34d861aac3717c4b0d5671949659be2d08bccacdb00dc2a0909d8b2e42742c8566b97e216845285669a99a3f9ab33c5a114c10dde1ef8376accb2f2c2ce8a4aacc7027c05092caacc30b341eb88d52cbf0c5c08780be82730db409c8380a4e71b8c67f92731a01596eb2d8c9cac9312342499648acbb13143455649ac923472b2dc48d1a39595e0b283a6a25b163489654d382360532124c24304920dfa14ac243055a0a525b9cc6704d62b02597c51b0a461a2a477c6eb11dd2a265448b7304d22b7a568d4d315a22cbab28c6c706fd313eb2b8c4ea97b52f4371965114e552f637194bc989f2d6c3718c490dc21fbc62756598dc61b8433656578dc62ad4624826b16b5595637180570502093413e871f0e3a38a49408314aca7209c424565184d62c6ab27c6e318b62ae41358b5eac9b068ca294377ac1e0ddab25c81b0885592668b80652c6d591e1218293863e0a4ab22c76d1ae9590e413881aac8313cc22e563f8eda02a2b1ecc9d09363252b1dc1f52b8958e60818f5284671bac11956378dc648b2b1ac145030d58ce38b9631847217822d5c04f0b5558be3ca838d2c5b1efc1f9562b8dfa0eb2b14c36905760f0ab13c6990bf21a32abacfa9289a3982377c6ef2ae9490692084d4ac4b40d47a2838d213d4e9e2f686a5274d47968f295aea81308040fe9408ac4717e4b10c6b10d19508e15c9422aaf355e4aec561f867e194ab0ec34d2a2534fe15d8d3eac3735ec32c561984d24f8ab0bc4330b12136ab0ad58f0075584e351872eac0309bc3f755f18592453aaf4c6b10c9d565e13587eeab2b1ac473055898d3a1872a26c5232c01409610283cc9fe71be435886509b5b3fcca268dac9fe73fcc15782ad200d3fce7f982b1204954a6283850b2119526e2e58218a90b01ac080831d0ef9508639081de861300e4018802b0046) (q (ReplayFast.packedGroup 6 0x204004846c9adb01f470488531c02384419581e50406380c04a81ff1c0a041c03788991a56123428391bd10563c9c96b8d6d08da0ab420e8e071c1e38749538e12a5af214c70082070c4a38749b4866a8b6b01f470488531c02384419581e50406380c04a81ff1c0a041c1038e1b00de141c3be88450b9616d244cc8531c0222640b48f26a443121496c4f2790a638040ff8e05040e386c2e58e190bb6122c2a48c1c9133141c4298e010406380c04a81e500fa382403781ff1c0a041c708832b0efa21141038e1b244238642a48f2690a7141c03e8e0903ca2264702810710a6155c70d8205246f3844701939106560e34ba1522189563872429c8991c0a141c08388811a56214cb5f48998a0e01f470496cd03fa08046958e031c36384408185571131214e283807d1c12153c4298e052d9a07f46958e031c22040c44c48538a9e122c2e892210f2e214c2b6522180fa38243f396a0a0735ac469545178a26385428b850f1c3e385c2168cb8958b4ccc70947eb80fa382403781e52352025470182030fd52a4e9e482dc915717e434386508fd7465c70847e7871a38420aac1050202039e70296cd1a55038608091d680fb22ac03e8d2b2d8a5b5a03ec0e1115607fc70280ff0406380c708807d01b603b403f875f0ece1f3c3f580e7054235ec120824b1c16381c3f382bd246e3832073d6c51155038645580ed01ce03846508043008a381c709824b05460a8437e839f02aa4e22455ca931155284e31f82a29157380469588ab14252a4eb5e8a929427381470882011c3607f470180ed14260a84ba683871c3e4a1428b832f0f2a5cdc3df81012441284e7028e1103fa380c03e80ef01da039c070825504a6382c1e983bd044e4b1454b85a1142522ae695807d01fe22ac70f974d0496094c7038e0b008601fc3b387eb1c221f9c96b48ab9a56142c45580432e7e381a455c07d115603fc0f28ac500fe003c9e74ac580d601f40f280ff2ea246a2549d6d72d9a32840c2839507362a4c218970695275b340c28e191c02381403e8e150a9e2a4c70d85c92d0a2b12549ce152dae0e5403e8a9304a65d3481c8e1e952708147018e111526382ab6bc07d01da0a846bd82552dae382c70a97451c02383c0bf8e190a9e5d2c1028e111c062a4e1e983bd15255d2e03e8d7b01da0a8412a96d71c2a5d147008e0f02fe38642a796cd1c0a386c2e485db15895d167058203040e05a47088e0307a6386c70c83bd0a922a4a03ed7451c025ac403e5745ae965d1403e57538f2e20c4237574b81da0a8401c807d2e965c1eb838e1cae9703b4150802301b601f404784832d9a38146bd8e0b012e079470a8e0f02fe38642a781070a0e5a2c1938e10ae8b5d1470e86390c7e387c70a9039870e5b34702810720723842ba2c0db01da0a8c153802300720e1c0478e1d2d9a381425591212e0e38647098e152d425c4e8a088d680fb07940768d2b00fa4f0c9e882a71c0e5d2c70583872de2387c04b83291c025d147029713020607f49c8874c80fb3874695806b03ca036c07686250c7218fc31e8e1f1c2a145403e8e01040607fc7088e031c0a0cbc04a80ff133a1de470991c12ea60a846bd82411c160af416f834b06ba3832ba9c0e701c2328414e96f1073e05549c48e0680fb387431c8e1f0c7e385428a8d2b2eaa01f470d82012ea55d5669580db01da0a841258e07056238341b08d2b1c1e0ac470684072ea75d14702407d9c2a155c70f862503ca0e1c0a7879710625d24238807d0026005c3a69751865e3842ba7d141029d5d360769709ae120a8aba5ce0705624b5e70e92d71c19353e2a48d4f11ed48869108e0cae93155c23757479e3e382a455c3871af6382c194809701da0a841258e0700460a9c0f280db1c1e22ac04796d702fe120c70a8e190a2a153c083968a915734ac4558e1d0a2a18fc70a57459c3a34ac07f8e1103ca03b40359745070e36cc6bd82a71c0e382c31f86391c2a387c28a96f50ec612349ca57459c3a34ac07f8e1101de3284b9f8e070562383470792d71c3e40e470a863f122d4b5e07780db01da18e497183610d7a4f441ed92d6a073079419785152072155c70d82051c064e44ba1c0950e9940e698c9039012e5d060098e0b08e218949e8573f9c3a34ac07f80ed0496506c9e18e150c4a18e470f8515133a4e34709573d8102002443f573b9af6025c705573985e20d72b9bc121012a0794076877aae6b0e1c1505733820624c2b98c63f1c39585e2c48d7d2c2d5cbe0fa96f4a4d7044c199926b1c1d5cb6125938aae570ccc9e682a72de2381ab94c11524c95c9e1cf86df085604bc2a257258a0a107c25e5723884611b2b90c00f02915c7e1fc821aae3b0ccc706971b86765b3ab8cc3bd03315c5e0fa806d071a1f048de91cd23a2005414c47c1801e00443e0571587f221843d2877f0f7e0e1c1cc9321250e38041dc8e030e9a5aac08c96fea327464c041570fae2603d40898d2b022a3814b878e0901ba5c5c70a971505455c5e08a8e05022634ac0f4806b01ea12349ca87632dea3842b8ac03901be1202b89c5050a0e5c4670b8d2d1c295c3e0f482ad290e3842b86c5572db95c2e0fb81ed1c0238140b096e91a555c2631c8e1cae0f128c31f937f08f55c1600f80a101ae385c70e808f09465b2470a570380e6044c07957019c0a) (ReplayFast.packedGroup 6 0x3874696847d1c2e126c2c38d2f1c254c6eb8489f50cde4c6ab9fd711006e4b3c70a8e0f2e563824314806f0256380c04a970903e246f43b1882b02ce5ad47938d2aae2314542889710ae7b1be4b9f531b8256380c0f8972b1c1201bc0969709006a50447058247077a5cf415e8e0f05be059c695850b26360ab499b8e06ae7f387c0958e0303e25cac704806f012a04bc0969709023200dc01a8ca10dbe17e4a088e0b048e0ef4b9e82c10ce2385c285877d0fca06642bf91330e695cf604a970902321f548e087e50ef2066428a85110afe38548a88e16a8230b74a0882d6ae575b14b9557378c8a193436f572b806a0a82b84d7092ea2387a0a8c1512282230ab65c48d2d9634aab8bc37502565c5ab84cd6d063600d4b8455e78c86579ab8bd411144e0f4ab4acca10c5f18bc70e52d780d6142407392d6a75300e42408d2d2d2211f4281851f1c2e387c70d97171c12094c70586711c3a127c251849b1c3234ac70993a90b8e107cb4a88a8ae2f147c70d85031c3a120c24f84a3093638646958e132752171c20f804511523eb441e82ad106a381c25e824d0ce2382a924c6a3048200e401186250bfa5c5c1c386fd053a19447048883065a0a6469591a10ebe039c7a992251c26381c30b9248ae2f00d403e8156ad6f199470e5391866a03cc1b085231f5148460f48119000a4e44b7f9210abc307d403680e72e2e5c843af8763104e1e340a4800f002e5c3c70f95e11c2a141c43f96f50c4a5adab90c0e719423d4c709842b0102120c2468e151c3a18fc23e571783ea01b407380030012001402181491c0e1e5c8d893cd1062189443f8e150c96387cb87c50b065e46f2b83c06f1c16025c3af88612da7383cb3fce1103ea38040f5961782c63812adac2af0421353e2e581ed1c2a141c70e84ab1a9e38624f6ce131c2a107428380710142120c073807d0a365b4c70f95b51c0a27b403981132496493c7048e0b1c2218a40f5967f2de927b6050851b2da6387c70a8e1300fa328469584af2e0e18943148e09279a0ccc92587c31c0e019c9e88d930546382c01a80392e1e585c4f68e00ae0f141c073899cab6b38542838e1301ce01f4b6681151a56492cada8e08ada7385470983352e0e5b4c702570780fa146c19a97031a56141c07397070c4a2672b83c50700e2039c6b88e0b1c22025c0f5832725ad5bc64188e130906174407396f11c2a01c4283841d0d7e11b470f86251ae2382c708809703d646661fc9198ade31afc70e8e1f2db318dc69656d781ce385cb5485050a615af6290807d066a5c0c00f88831c39570eb7a8e0aa63303fc04052a7a54e4c260fc8e10a54f1234073851500e20ca404b877d10c21e0489f875f10624a9c98486291c124f346c98e07070e010c041972b1c02155cb44867ca613025c194851500e2039c3c0883110c21d7c246973ca54f01c40738781106221843af848d0c4a5cf291bc33306ba141c28d8ac51c2e48ec417884f246e382c19486af8ce21aba91bc51b1c2e48ec4188769091a039c1788d7b1c0e010c0418e112de20cbc70081f50ea13dfe19495c2958b18945628e090666364c1b0835d07b65a3c34e86650762383a562c6250a0e039c038807d0c52387c29183350d7a19bc7088809249e03cc705809d048e3dfc7014809865601d470081f5071a511c1fb83f3100e20248d897210ef9269698c846a8fd74b0470e85b5804a220c70696cd1c0a04142168e170132109470984fb2d521414b5e8e190ba2124429889a510765bec70840cd80fa0c6c19197031c1901f60668d2b00fa120c06d8e0f02fe38648b584911c25033603e85b51c2a03bc24b8493158a386203ec0e70b6a385403e8e09019a142c28485051c3e386c70b8207040a10b47008e111c060e343f58d2b250a44fc70e87652d5a42667a98e128fd703342828e170b6a38543f58e191aef128489a47eb80fa382406685091c3638441038e01071a080470282052722039c2e893092131033670880e70fd635dc69580cd246e381403e8e0900de0794195877d0f564a9c70082071c36172c10d930981b603b41fb83f906c23832953c07d1c1201bc07380cd03ca0cac8de91d1071a0a6400a874c819b039c2da8e1500fa38240778099012a033470b8e03085a080c1028e011c22386cb8b854b08f2128470c4d7781ce01f470492a7012a000c0078e03040638047088d7726114a9e70e807d1c1222649535685908614c2953c0ef0b6a38549538e1f0c6e4bd470980e700fa382403781e525af46f4957c7631ea54a9e07385b51c2a01f4704806f03ca03bc19691bd0ec63d4c7098425255d48de073807d1c1207940ff81fd246e3802073c103020e039a3f5c6250b6a38543f58d2b2db216d470a80ef08fd1fae3f5807d1adb382444cc32b1c211fae31285b51c2a03bc3f58e1310a74bd470e47eb80fa382403781e5008a3d4c3f5875f051e1e344308095001e380c0a482031c0116d603e8e0900de079428388531c02080c10381ff1c22380c70d8e05065602542e58107237a1df4430882b101220ec44c8d2b091a14c42da8d6d0a9238649538e1f25ae189470e84a51c260114b5489311ae20a3cba352d788da107470e84a51c254a9e44c8d2b091a01f4704806f10a638040ff8e05020e141c1018e03012a0794708832b237a1d8c41586291e4f))) (q (ReplayFast.packedGroup 6 0x5bb41c3815503320ee41b89321100e1efc3b191b52dd60e847004c519b26213e707880b870e0e641cd83951c025784708477b855e055491846af9c0207d48cb46898be61882342c55702d63802341c1eb2e3d19f619d86392569190621296ac897f1524b734471ada23812154c1ed277d066665080370c8238540cc8e03026204cc15485030a2a144c2868e1f1c36385c2c6868309b50aa607384bf1c021f9c70884bf1c020aa4704970902320e3433e84711c3e1a143a64471897e3804b8481190e9a190470a82a91c1218a435184711c3606647018037012e02644ea8e0b1c2e146c2c684db0d12321233ec2a91c1211c470d81991c06190470a803701e219f404b80991c16385c19c858d09b6387c3448629190a275233ec4bf0d5e3802154d71d01ce06647018133026212fc7009709023200d4650867d1a565b3470281e90ef6387caf3868505520e1c3a6477b806a0a8493596e48cfb12fc70080e72e12046401a867d0ef61f9e0fa8e108f83146c896467d8c82385424684711c360664701803700fa02640018e170102146c2c684d30ed2170c26e88430b8a14c2238ce110c82385408c84bf1c021f0433e8797106246c42388e0903ee155c036970901ce4734b7a97408f8311c47048387006a4c6a238c4bf1c021f9c3208e1508e2387c31484bf1c0207dc2ab97090232039c3e091cc88e311c470684bf1c0207dc3208e150aae5c2408c833501ce46bc342c1991c0600dc01a80970132382c4278e1688e312fc70081f70c8238542ab9709023205542388d2b2d9a381435f8e1f235e00d404b80991c16385c34286871d611a163208e15097e380408c83b91c220e3433e880b264111c60aa84bf1c0207dc3208e150aae06647019709006e00d415784710c52387c34280970132382c70b8339109f147434382dd0352136a342c4bf1c025c240fb86411c2a155c08c91ae88e34cf462884708333066470484bf1c0207bc04a86411c2a5c2408c80e70a0e1f9c3a64199806a066434281550f623832342c1991de200d4342884e9de319042838e148333039c3128e111c3a18cc31c81990c82385470f8515109f12fc700809503de1abe08c97090e9906663208e151c3e145425f8e0103de02540369709023200dc01a83871de238340aa82a11af61de43bf80f11c161e6c42783bd033215fc6be84db0d5e385a320c641097e380484c87e71c114266b989098a7e7037c23c531bae3a0a8284cc037090212fc70097090232140c28f85191c36385c0fb809901ce46bc07384bf1c0201b4281851f1c3607dcb8485191c2e0264430875f006e152c23e8e19093212847098f531a551906320851f1c3612fc700850303ee039c08c97090a32385c04c874c8c8300dc32084789073020400382988c83190489f8765263634ac84c8e09107238340aa8f531c2640e64978e1c907300d441c83332071426698d8d2b0c8244fc3b287952316120cb849295213238340658838a63719043cb884309065b3424e84a11c0a384c70c85d12dae5bc470688392d7a5b6a84cce1d09364262456c8ad01054a5615795b5115b001c1484641897e380445680d103de380c09881331072383401b8ca109021904b6748ad897e380408c8148907312fc700806d2e1200dc4568333066238247088e0b03ea025c41c80e7237922b625f8e012e12046401b8029005e01f465080f32e0603d408a8d2b1c0a07a40a4874d227e025400187651c0602040988133090622b470e50398a16387c32582a29de30ccc01a97349073474494a8d648d0b0e1c15244bf806e20e470f8ef12e8e12fc41c8e1f066a383419d8e09207204ac7018e110672382c1de81550d0a046470781671a565ad40b180871c0a1d7c3b283f90f321eac10d8599033140e615790389de320e470f812f025a5a5241cc685097e04ac7018095025e04b4b848ca10d7e383419988391de2387498d913b1c294c6e704806f0a2a039c3bc4ef1907212fc35f8e0d06663824037812b1c061a1404a97092e221de4b588e0f1a5603fcb0b48398256380c25f86bf1c1a38441988e0b077a0ccc70482470d0a03c4b848119006e47043cd82c1033219bc338857f09b6385a342c12b1c0607c4708462f9c2e189469644bf9c225cac704806f0256380c04a812d2e12046401a81f12636039cba287e50c5e140c29085230a3a1e0470a8e1b1c2e20e42c38ef108460ef4b9e84be8c5f4c6c097812d194218bcba287e52636039c0958e0303e25cac704812f025a046401b80352e865d343428e172e9650448998e0b0afe5c62342c03726365d34073812b1c0607c4b958e09025a04bcba197450fca046401a86852822382c1de858503311a160378ca10cde1cac36f868527e55d3698d80e70256380c04a970903e25cac704806f006e04b409797430f0220e4ba287e5023200d470d974d1c2e161c77883bd1c16504433784bf08465d1aba6ce032e96164c26d574b80de19bc34393f3a7e6382aba1d7431c36144cba3d6911c295d0e65096911c2a5d0c2868e16ae8b4c6c073812b1c0607c4b958e0900de0254097812d2e1232843be85070a0a385470b86411a595d0e35e86838d065cfe39586dea637039c98d573d8cde5044705531b9c3e5cf40958e03012a5c240f8972b1c1201bcb88878110721dfc42780372e7e386c98d86291c2a) (q (ReplayFast.packedGroup 6 0xcc07386392d9d039e0738e1500660cfc03e96e505460eec95a40e78c7e201a019c0cd1a56383470e81910066382431f8c50806738340c8807900fa0a14019850b0a0a387c70b8335014203ca019ce0d0066075c705832501ce0334695806b2da6025c8de91d11aca0e1c0cc807d0d0a3842142c1d71c16091c19280cd1a56039c706819100d603c4281851f0a32148470d8e171c3e4c2404b877f0fae16d20ebc0cd1a56075c15687ea83af039c706819100f200cc03e8511249e075c281851f0a3214847038e1b1c2e387c1218099065a4c2414245119c1e039c706819100f200cc70e80cd1a5601ac03e8e0b012e0c948df91d12316149428880f30a06147c3bf8631a612386a288ce0b0142240c2888e168a4b382c04b80e7019a34ac03583351c3e3844b3f970e8a2318c431b86931c3e19c448341d78d9238320c8c1d71c2a00cc03e85111c2e0644705809f249e492c70480751c02033469587e711321d420c8ce150066033469585111c2e48ec417918b032238241928d650a4a1d44306c3872d6638020c8c60d0572385401980cd1a56144470b923b105220d40eb8e1d00fa01dc3e183331c4a19f4925869325f6387c04e83290ce2228470187510322263a306c5111c2e385430691ef1c11183601980cd1a560c94b6987508a23385428380cd1a56039c0eb806b033201f4050924b1c1214443068e0b0f22383c70f8e112cfe5bd48e88897070e1a161c696dc8c1b01f4a23924e8a23075c03e80a12496382470a850701ce0334695806b0a22387c19a80f310123842292c507019a34ac073806b1c1e3844b3f838d0a2f5bd48e88d648a23141c0668d2b091a039c019806b065a14441568e071c1e101c7028e1103d61b2470597072dea20ac7934511819a34ac0738de288e735ec445831683af03c40eb835d0a0603c40668d2b00d6066403e82df08e61c8417a83051c16381c04b8245055a3824707911f1c0a078c70880ff03d6145c193877f23ce1f5cb7082bd0aa911ce0788361194214420ebc0331c2a03346958ca103ae4b8c3c8851d1c2e48ec418876908e2010c70383050a21075e2818e15019a34ac01980e7091a1d1499480f11942387c0eb8e0908e6385c28d8e1b254e382ca0b83610a23183470744738a06385401980cd1a56123407393290e8a387c0eb8e091c3a12dc91b852488e31234042445f89265aa420f80850d4a1d7c40c84bc806700cc8078e1d00661e4470f880b1c1218a470a862508e2117c70b80cd1a56382c23991831c2511ce3388511008a124cb548af50c0a199a238c80b1c12387401987911c3e0cb424d8e1308e201f403c924f1c161894696850b01ce03346958e172d52107c33884bd255e20da238c51f0a32386c70b80990f7100ce4058e090c4a38740668d2b00664b8c1ae8e1f01e20c6c19886291c2a4bd4709804508e2379c3354471819a34ac24180e70a165c1c98c84708067202c70486251c3a01f41aa80330d0a385403c84731c16025c19287b91c36147c75780f28f73126c70980cd1a564c2496b44739c3a126c03c80cd033201f4178924f00ce11cc9d491388d0b00cc4058e090c4a38745628e1b0d0a4da4b5b46858a0e118424180e705be38740668d2b0c0a1d9c703861705e2384c2568e0b083a025c7088f2b1056383c342846a80670d543128e1d0cd600cc70a8ac526d11d9e15682430086021413a87b90ecd00ce70e86250cd601f4019851f115a148470f48ad8d4651ea019c07901e600cc23d480b8c4a03346288d2a852b0a54021919284af095c15147eb9c1a381c364c3312e7116d61ae82df1efd033670e86c91c3e033470a84a30b6a32e2066c0cd1c1a498cb588e012d9a381407396bf0aa3141c0f4848b0a9e1544009968a8d930334b72455189161542339c4a30c7e4dfc23f40cdad9a3814b8286731c3e03347074673ad9a381403e96bd0ce63854b648e16819b5b347029705019a4c2c70996cd1c0a128c70a8d4f2d92386c4f68e16819b4c2c70996b11c0205fc70c80cd0a9e152c70a87eb1c35033670c84912d9a38142e8850b01ce5ac470081e9183a176c3f58e152d9210744d28e170a360332339c51d066a5c0a2aac1ab1c0515460f4854f13490c4e2838485062512fe70a8e09097e381c2a896ce897f0c7c03880e70a06037c0cc807d0d7e387c28e85231c2e386c04c84232d9612fc3bf8861237a462c3af882b1c3a11acb868549070e386445693011a5512fe0f681f71c0a3804b6684bf1a56230c4188769010d154618f833f0a3a385c2918e1b2d96026407385032d8e34ac02196e9126207b470243bb867e387c28e8e170a46386cb6584230132090403880e70a060a1c12582531c0e382c18e82e12e161dfc8de892b0fae20ac9c0846b08da19cc2aa85510d920eec7084807a752284a28bce0f0a2e202c7064517864e0ae404b96ed01fe0e1c03b806b033201f419f88070562383c70e8e072e2a092c28188e91de2020428b8e1300ca24ba778c50300ee066401e80451c2624be733892f1c2e143470a48e987f21d7c474880307724c8228bc4830912145c70a8e1b0c7e4b32474c19900fa1d7c3b288030f564a1cb5596ff1c05201eb7683871c1a05540cc807d1c220fe447488071c1e0e641cd83951c025bac90893ce91d33844705809d1c0652e41de88e8900f) (ReplayFast.packedGroup 6 0xbe41dd4a138c7226ea4f6c6f90b761ae439644118e76104c208944d0e5d10c6218847893cb00d401c94ef26b6116a4f1c10d0185263e3a091da81a30ebc9ec40cb8ada212442688270f5211ac06880cb042924be28985c90a9211acb29856c920f1be439849039b2a46449cc48e9823a2292471c1df00b60772456c06100ba078244cc2bb2a3d225e34c937290a704940d6484f824a07f40d6480b80b602fa404c69728f9201e36591068fd71a6416683d7062d1f9e8249017055a37fa38ac703069e481a2bdc57b0dee1c5215ac703240a0ad23edc5f10cba54ea3e1c6e918de16d62da86e50f831ce439746c987be07722dac6e90d921d142da8c6e8eff140427e842709b516d635186bb0d7216d437487390dca357c2de877f0e0e228c3ac86c1069e2b0a3bfc5610dd2278c4f2963101e516d639c86e90dd62e9c4f189e517f63ea42de80f3075e08f42da840f082629a408787211f3a13f43bf47b99b1e0f2a3bfc5a318711dee2b096308e8b1ba43738c708d931ba437386b118e11abe050807706765172342c0a10a364eda066c0cd1cea396c1708e688cfb1c6439084108c7b0814ab9463186e25772317c6d50dba0e9a306d5a70d1916d63a083dd26c115562fc85f30cc5075e03b81d68a4b1a7431045178d46156a288c699059a1a4222fc4cb25d10eee05e80dd22ae0b5a1ceca670b42318214bc0d922fe259427e42918d2e1a7c0134285aa4e318212ac69f2b3508ae36d86d30749066635285ed0fb5055628481f910c1039e1ee8414819b033482982e5200d033617382e31ff101f608392f28067017c7334011821e0bcc9d94005800a35b400280d3019a34ac70883211c1a213c0aa4005800a141c70a803301be142c70f85051c2e10b49568e1c800b01f4700803301ea037c0668d2b00d638440fa80111c1a039c704838d295638740028e0681cf004470680e71c2205560668d2b1116381c021803318a201f470081f501ea01ac8f38d7b1c3a0954705863d2dea1d8cb90401181ce0334695801105620abc0cc8e0704963822008c03301ea0334695807d1c0238440fa8011290e3822008c0e7019a34ac00880431c0e092c98d407f81ba0a82008c07d1c0238440fa80cd1a5601ac01980f52352039c708807d1c0200cc06e80970006004470581551c0e09340cc807f0ebe46841158db31c1108ae1c68290833300cc06e80cd1a560abc1508e0880ff00cc07a80cd00fe34aa0aac0e700fa380470880cd1a560ac40aa8e09071a238a0aad73b01cf38440738e0904560a147098199012e382c12980991c2e00cc06c89651c0e003c1c3807d1c0207d407a80cd1a56055414b8e0c872f17543e04297829246548eb42858456003c001838700fa38040fa803301ea03346958493279e0202115c07d1c0207d401980f501ba0334695806b10c246f43af882b02aa08ac7068e13010a0ac470e8e0728364f0c70a8625062508ae03e8e0103ea0334695806b006603d4430875f01be036406b81991942055470681171c1e0e541cd81d71c0e5b8c81c8e1483af092c9c44155819a213c69540e7870e01f47008e1103ea00cc07a80df019a34ac035948729560abc7038e1d1c1a00160738861237a1d343af91d1000a00547a980810532384c246862525ea3852073c03300fa380407a80cd1a56025c0078e0b0292350489f8e130eca3d4a03ec19900fa055cb7781551c1a039c70a819900fa055cad58387006603d40668d2b00d60a1c157831f022e12341158163010e1dec3af91a10522004437d91bd1c2236bc0f8855482ab384401981151c0a039c70a819900fa055cad5838701ea0334695806b03d60554704832b2956381c0eb86250c52387c70e82851c265bf47a98e170ec635c4ae142858c2e199cb5b84a512ad075e01980f5019a34ac19594ab1c0e045470281eb00d626747098e1d1a82145c7054155833201f4b62815681cf5bdc0cc807d02ae00cc06f80cd1942055470f80e71c1a04540c5839d072e559431b8e1c832315945f6415582aa039c7064155819a34ac70c8497033201f40ab803301ea037c06c80d7194204540c5839d072e5c04ab284310ebe492401d803d0101039e0668033067e5be408b40338322385414280330a3e18c2019c28500661f9c700403383ae064470a80790066039c704831f019a34ac157819900fa055c1c381550ebe46848c48291052e382c0038625013e34b494c80f31c2e384c19c845f1c3d05560c88e15019a34ac01980e71c120abc0aa8085010e384c24192a4850b075c0c88e150066039c704831f019a34ac1578155050a384c02284931262393404c862e850b075c0c88e150066039c704831f019a34ac157815500d6109414291bd0132385c1dd86251c9a12fe24191348777064470a80991c2e146442942858322385414284790322385401985212d9d0a160668d2b0066039c70484830ef5021602284930109075e01980e71c120c7c0aa80cd1a560abc0eb86af1c21075e0cc807d2b56055a0c8c4610066039c704831f019a34ac157815500fa5aec25f848d0a0e387c0c88e0b013e0ce407980751c021f9c45981d68323064470841d780d6488a0c8c0e71c12091c04b8507019a34ac2468033063e0abc0aa806b24460334695848d0066039c704831f055e0554b7981f50c19039e019971b1c3a)))) (q (q (ReplayFast.packedGroup 6 0x49b6224809d1d4a04ccad84e098dfa051404f91d7074d0e6e2c385c71aa506a654e84a7093a120c02b96a300e607a4704838703524f443128bff0c860e6c4468797236220c43d4926d21d636540da81c11d160be43aa526d8c4a027c2838f8d235211bc21386870a9e56c4b6190f687373bdc77985072d42153cba941a9893a129c7048209028a2a741cd81a924da06120d4c483093a129c704839b278618941c3810703d208240a28a9d00ae01cca08811b111a1e5c41881a923373e3482f90c921d214148a74f8d8a0e517a5ffc6fd093a015c6aa93cf0c9e497c34f85fb08b90e6e24e84a71c120e1c08381e90412051454e805700e60c6c19d833317fe50440d4839b023643d4875906521a214348a74e09849635ec44582a106360cec5ff839b0d7e43e21cdc10703d201b42e8855120be4324879809707f2142c8cd91c88353092c7338375084e5a8c14081850c2211341cd81a927521b7c2ad854329b92a76a0d81250232509c70481e9153a0e1c253849d0496015c0a491b10f523e348758fa30ba236547ce81b51d16042c405844d05013e3608c81e9020e04941ba80570496141ca1793d11f1a3caaa0dc0730496259402b941b28ba024404e81731c122a741c39427094e12740839447215d517607193c30c4a027c04e8e09153a0e1ca1384a7093a120c069946928b951c616f8d72a8d3517c416913f2d424a147d3545f88de5c8c2a790f4a8bb417c19390c8a88f07a428385510e9a04847d34bff97fe422aa17c12927060a02704c15b02e63d1254ed42702da129c24e824b04be0a1c03d888b054236240ad831b067605cc2078e09153a2e0e7b486bf1e752a768578b8317fe2a742a790b697ff15448494b838aa2434254ec3f9153a2ffc5c182b4a84f05b40b98fc6a8373a9414053cfa79e4f62a0bc057050150467718ef71de63b541908550a7b3015c93053cf9aaa127471a53bf8bc208042ec4aa18e421c649bc8aa10e5d4e9e37393a69f2b01741404f758472045a788c247064a0afa300c6990c020b2c3464f038aa23e5277ecefd03de07a40fa8f749dfb3bf40f381f11e213bf67818efca4530f5c16692288f731ee41e953b780ee00ec15182a10a864e0a9d4c51d2b4e504c2a195e6921b19746aa44d98a3a24320d4c0a11af64f4437e95a3285e3fb426c971703524e962a18134a6834cac9824dcd813e37328d6c0952359490e28281070552490a4adc48d12b54b461ea83caa28f451c9a0951ea1cf07b40fb8f149fc7171ca97407f80fe023a77dc07300aa5852748cefb21ee439c7f18e910ba213ac96853898b46294a9bfc669216d4d86397944d0e614d368a08f52a67b025c18e91bca6531c64a6f5251a322494446153218e76039a98dc69f0a014c2e13594d728bd4c262dc8906a4a716e492952f58df64bce2dc8d5ea5cb0b2c12e52e388621962234c18d08d145c66c0844d0cd53aa61f191711d514b5e10281aea56b1bac8be52af8d624c72955c11124b94a9eacb8a9aa5331974a465287a01641bc1559030a4d703f4903446988d20ff2931c44d0d11493e1db8184a4971474269524985464f44199830e8fd3492430d4029803a00a403987e8a4934d5413c8622a46f5244aa252318dfe0eda911cf95077a4142910c06525551fa60a1818686a704141a987e9043548468a99692a40f138c28287baa40b03e405543c187c60f028f7c3691f85475e36d83752a89474619583272031473618e87b4a36b1b6c36b86dd27923fb475886509f3b079c7ce4dff8bf237fa73acd8f1ce9247e0f3891ea353144cba44551820e1542263c4c72cd93dce1eb8f72a32f025ca425039806a40e2871c3dd21c5405e36c9016a32b1a6c9ac40e58c0a03928c9c0ed2ab546462869470a273137cb92457b876615ea896c507244116d62e285b49fe717e47f9511f81ee45ba883c03f284d42662bb963291ef152447b48b9836e22e24f6c73913d9213e0e4884ea0a71a5497241b3840606ca824c0732c210ea61ba83a8a0870f6cafc5039804256e276dc1f11db5405e2a095b2a0270f54a8141a78b82069a6a9cd532b893fe689a84fc9f5f04349974615821a185231ec58d0c79203e030880e9f3b03e4b404f5383de4d32795c2a505460e1c18d874c9e4316348994ef186721a1c9a24ded8b66215c3d24de99bd2122c6f64de9a8d2124424b8de89d8b1a6c22684f89d5f165c0e884fc9ceb009c734c69f280d162e36e86d527d2162c73f4e4d8c0a1992208c73b0821390e37a91b3286e523419d8db29c4b0cb414c4e1f896a4a642594e1d90620c4a068c3dd01a1386e14e825c9c3308bc70bc5791dbd385672187009c274e943814e11845e177a707c69f26a138361f183c1036e410a705c0b30981382632f94ea9c0f09bca324e058d36131c22584fe92930dc409889489c07132c38c86910d1e1b6439485909c03380407985c127d138062df86b5251d37fe358931d0d261a646f24de380c6116a6d7c6b11bcd36661a79070882310443984d8f8d2e501a6b6c5a114451a2634a86889a9f012c21f877501513506137886522f234aeb2886089943117c36c89ee845708ac3284c6f8aca3662628c18d2c5130e67628faf1cb63c8480984e30ab930762c684fc9103141c4404ac583d20852457c369115d0eee2f9845f0d361a247bd824d00ba) (q (ReplayFast.packedGroup 6 0x145418d81f507e60fd46039051244622842c6908e980f065c0fa84071b121bec02b824b05024f4403683f9180e415c08496f4980f015cb5181791b1a4af47ef41518a2a1814241854f0d7e054420e92d9105220b43d9913f1e1e053c0fa8ece82a341d4768904d03ea046ca6981510f2a42043df858d1e3e3e425ddc54f17765c4c861908520ba07d408480970a0e5a2a5ddd4d3029e07d47724aa7ab4e4f4484a90d31df2419c8768507021207d408d80971e5522d612584072b4e39846c448058a0a138c29891f3015515ee74790f921a23bdc87a80fd065e22d21d0c41d07410e6e1cd8fc0880f092c02b91a317fd0ad635f9088832f02441258197056a2e0c125805700e6362415181530502038c9aa9044856b065c2038d890af6092cad387b10122015c12f828700f60a04829860f02f20ebc7b482b51e2a3d3c1fc8f3a856b2fd440282b50d4a301a402c6a5154d0ad637382b48c1f57ac8224407832e2ffa1dec4dd036a350a1d0c0710a2a46ea0cbcef31b121bec1d0840704963bcc15180f101da038cad393d11b121ec404693010ce6024402b96a300e6515413d82810d3a183c71e81971b1a3ab43d641978b8a03c407680e3070e01cc31783a70b860dc4ad1857f2b76398439784371d021c6c31e83151a8606d47458bbb1db6065c35f8f0a832f07c478f83bd100a1e6c0cb4edb8d7e3cba5ddcf391e523c040c883bd17753a2e7408f2d1d163ca47808edb1e1a05b474b4e3d84963bccad387348743092c77982a301e203b407195a71b12015cb51807307420e7c0a9828126aa38f274cc53517dd101e1258ef3054603c407680e32b4e362402b96a300e60a04307840707420e7c71ecead0f831cd43d6c7c10b85101e7798d8900ae092c78482810c0a0a8c18d83872b4e4f443d886730122120c78b84071c7a1eb47988e988f5b04143d64f31820a20843d5821b0d7e07ac7a84407880e3cdc7998e971e523cd4a94810703d6013c04b841d10c2592a71ec3f91c793c5e779824b2b4e1ec479881791e1a1afc78b4f319d163cc2787c04f08853a6674c8f4b1e92013c20e84429e13092c77982a3063636241c395a70f6205b40ad81731e1e3c24796cf3f07f23cc2784ce81020e1eb60f5821b2c5a1eb2779c05715393b8e7f683149d9b1ce4b064ead8dbe38ae2a18e2a9d3b08bc3644e8b8d7e3d1a740cf331c7b1afc7a84e2b8a8200ea704d0b90d7e41ba5ffc09104962e0e02b82810be24112554cf551c563c2474e8f6723d23d8254ec24b234529f60f48148916b011c903488ba64e3b4a048c4a9012119261258d550501101e03680711e6d0e6e2a8908c83531454ba9814e829b29f41a68aa88123015c125828111160cec6d9824b2b4e190c31286490736101c241849d153a05340d4850700ae5a8c03984490c321134048809f23ae4edc93697271d3a3d8479d8f092e460424414876d064e38ac17c8ad6864f011c0de939c81231124125888b2b4e18941cd84070906127454e814d0352141c45a809d0136024474e8f611e763cb47848e2b2e46042402382e3037a4b4c414409180ae00bc19d8db30496569c31296a302c2059c1cf95e70a8a15fc82c8b831f7e424483d8107064e02425c1c109063a42cc048c09b0122027428380712e4620a44158835237a46442718e8103e238f245ac44911160cec6d9824b2b4e190c1cd8407093a05340d480572d4601cc75288b5025e56c245ad5a70c861894283807109063d8479d8f2d24da0264b918109063a3c2441591bd03e23d3a445c39b029a015c125807311162ffc15180e305023a940a98b8291170e6c2038483093a05340d4886d1b12189412582a10636141c038817902ce3c547b08f4f013259f4b9144078496015c20388b51af60a840788281084e222a45ac4270496015c5ff93d1054603c4140888b889a156c26a4407884e015c039824b1cce0284b51833b1b66568c9d4844d27b10e6e125805700e6044c9e6888b0666499c1408bff060a112422690ef00ae129c0a688b51c12222c1258281089a11240899267279a2ffc321857b06060cccb51807310e60e6c203823b02c218bc7158f612b62138c4e289c09c133f7c0b08f64916b08241cdc88b0226499c180833310e60ebc45a41a99eba059c857414d953a129c24e8483035205346bd888b1b120e6c7ed8179215d0e6e312806d0a0e0e6c745854f08de20ac7568ecd1daa38247714eadac763f3c0bc909e9d173f7c0bc90b68737141c3cb91b110623a2c2a7846e829b0e1c253849d0906092c02b807307361ec49e882a32b4e038c0788281089211342ad8ea509aa04640a690f32116417c864850b021207d48a7414d9d5a05340a4854f03ea4342756c50700da1e5c8d888311d16153c4619063212238248674e8b80da424c83290d11c130424b97439b8352129c24180730c4a0a7c1cd85071c121e5c4188f8d235211bc2a78fdf21ee04443424e0997fe190c1c38a9d094e015cb51824b00e64a141408e0929a6153c9368fa69c1349b4756439b97fe190c14f8625070e06a454e84a7093a120c02b96a3049601cc7ed8ef302f20a042248619089a38249368fa321de07bc9428797106243a4282811b21d601cc1cd854b1d1543be050851d09a6475c9db439b823643ac03990e907363a2e877852304024ce48cd80fd1d15) (ReplayFast.packedGroup 6 0x6a602b81a902ea42547de8e73210607a40498485074106a61c382810c0a06a40028e451cde0ef444641a98a0e024c0e78fb91da207a4b4f415180ae004c04780dd2786092c03f86490c4a4a049558e2902a206a417d8f0d1c4e3ce40ba82811d2e185c0e08f351dda4cac18942fb80ae004c04780dd2786092c03f864902a206a43128e290502181430b86bf1c5a3d5c0e7c4eb0096121420e83132c8611020d4c0132502059c0b48e0882a351c40a88f5b02fe3d020a8c01325024aac714815b02ce05a47e28eef1d12431c7ec81c11989034e02b8013049601fc1c39281255638a40698d7305be05440d481cf02d2431c1909088835306a41918e8d21da3f7499381751de906a68448fbb1ce205d4445415180264a04069815100ae023c06e93c300e6035c125807f0c9218cc6b982fb05ee1bf406f80db255638a4b5192610cb606a47f68aa7029e568c26887c0839f3d7c1918f36829f15840a741a98ac2037c06d80d706e2053e756814e81a735cc06780570026023c06e93c3049601fc3248625070e4aac0e781a901a60e6c7f0817505023afc30b811b1fae0ef40a4439b802638a402b808f049601fc16f80dd278618941cd817302ea42e21cdc3870502185c1cd9327111a3a1c1dece1d0f2d0e6e0028eeb26820c4a0d4c1cf00ae004c04780dd2786092c03f80cf0c4a0e1c1cd854f091606a21cdc1cf00ae004c125807f05be0e1c94092ab1c520c8c1978e6d1f6e41e499381751d9d073e00982df019e4a040e7832f06460e6c1de816920f10ef602b8013011e03749e1824b00fe192494092ab1c523ce47868e2702ea0a0474b865b008e07042be85c51f3d0e6e0e78323065e004c16f92811e660c8c19780cf00264a049558e2902b639b47db8ecf0ba2011c0e08f9e839f004c94081cf1e7a059c83941cf86423d440b390a0832f158402b8013011e03749e18633049601fc37e80df01b6035c95596a300e60e7c1408ead0cb6053e3d685db0ac5034e06980cf070e153c0a787971062122c237401380ae092c30780130636468c9e1415182a24234194904e82a30c741919060812307dc2ab974f2351004e307824b00ae004c8d193d08027183c02b824b2346183c3398197073607dc0a883bd02da0244241824b00ae01cc3d88d890546569c1c380e3039e14243f485570026053c08481070f2e3ef428a8fb88fd31fa408488b48fd314240fb89170fd23e920e7ca9d039e073413d82810d3a0c52009d68b00262692318c1250b1a18c23f4c6bf0fd12a7609291290075245e04a91b691431b7c3dcc5890a365702317d0e109d63a3221bcfd709d639421cdc39b0c1e015c12591a31b110e6e45089170c1e19cc0a88173077a05b40cb81450122015cb51824b153a4f4415195a701c603b4317839b21720e1c0b9843717760494318858d1fca154487846318c621ee43fd4bbb8212051477e8bbb17fe141c8584bff80da1d348de812123623e94b508f789777025c04a8f8e886f05cc0a295eb086e1bec77d439b87364252553c68b1dc5245e30780570496468c9e648a18c1e015c12591a3114122d60838fba9143015c1258197028a183c6c4815102e657ac0b687b1077a19cc151862f01e203b407183870d460244b5186fb0e6a3bec3d684370b1a051477e850b0d7e1fa404a8121250a3cac3cb810710623ef47dd88d71f711fa67c98f031ee1183e0a88173032e0514048824b17fe183c6c447958b96490a28ac83111ed101e8a096a0877b05d40a8c197028a024412584071b120a8c06e8151260205fc30741518fd2065c12580570122101c3d88d892b4e0a8c06e88b5281e054428a93d10e3209ec38d83150502181418d838709062a9c1de8bbb1de90ef60fa811b02921e3c3ca87b3231e1efc1f983bd210a0fe485481791fad0ef60279399077a111228ad07d21a61454865854f156a0d3c5f64515a28a435a0a8c40704960a8c06e87b102a2145435f9077228a41ea28ac6bf032e07d40a8824b080e1ec46c4814501221454307867320d514560a884071b12092cad386fb0e6a4f4402b82a301ba0a042ad80e30f62065c0a296a300e605e46c68c070a2a3eec8a28fbe8a2b14540a8824b080e1ec49e88d892b4e503c38c805704f61c6c18a8091122e46c44504c07ad861b7c2fa93551e4204d248bc24b080e36241c387b1032e22343f48ed291431ea427c8d43036a365228ac1510496101c3d88d892b4e503c38c80570546065c13d82810636038c1c380910a2a1fa484490c703ea05243ca87bf07e60fe485581791fb11fa62038d8900ae092c15180dd01e2065c0a280912d46451448b860e8a2b01cc08c811b0fd219cc77741518496101c3d893d11b12569ca07871900ae0a8c06e81970df609ec38d831501221ce439a88b5050203c407680e3070e01cc23087ad1c56054428a9285114207d40a4811902364d5401d8eab0b1a10da450cee11f3622347e681cb047d145604881970496101c3d893d1054636241c380570502569c37d8735281e1c6413d871b062a03b407887ad02a215fc30284830f1e1e6c41a87b30a2a4304770905b083a046c02788a10882433426e858d1a863e6c0da81ef032914563ca87bf0f1e20d48d88091032e092c20387b127a20a8c6c4838700ae0a04ad386fb0e6a01cc07180ed01e21eb40a88e2b0afe))) (q (ReplayFast.packedGroup 6 0x97c14094730c4e1fcc4d787cb069e43ea436c4f10e1a0354476899701d2036403c807700ea0d841a7895d04d626b4313886d135d257603b80751e3a4acc1c68fe892931a9470948e189e248c4470955f13b92386a1a88e0922f0d9c95a48e18f62238407480d900ee24f44ee955f0c9a0d8447889cf1caa51aa470c997069e23c245ac3df01761a7c18c488b818e0202436c28f1e46407c2a7902290ab1ce4aab47b1a46213c64cb87b100520a344e18c6f113a45e4374820b00ea01cc2788181026e24f4a4c894f12ee4a7c4ae44f1841224f414689c318de229c40b820b00ee01cc1ff833f286625749de825f09e100a64d3857700511fa60f68214805301d4039802903111ec63d889dc88cf119c7a14029845e00a23d8d1270af215ba3a6c6eb1c2519ce2f295328c9b1cdc379865f2b19192603c80770c8b17e4321c6b1190918ce1588dba8c5f018caa345f7859a0f3a2eed313298a4df22bdc6df07924b6a2aec6e90dd625821f8c3f11b9114562269672886f04cca7943bdaaf62154360439b8bee092c30e42fba5122c62150c4e310f506c65688a8881a7034c47041a99a86065e9058754829f19c483640d39c7e07040db8e2e80af034c322864d0c96004c714814f053a0a7c0cb81131ace0d74047805500ae05a40bd84790a320f6c20983a70e320dc4345904280af0b7c06984790ce626441fb864d0c96015c28c851f03523a442ed8fe30ac643447ef8e8f21ca3bdc27581f90ab106a64c88161047608b41d389491e0e2aa42b1806d0af5065e339864b01a621b20a8ce7d03823f1a0a7c47901e2037ca1840d3adaa008c0a8817f02ce05e40b98387075e034c714801300ae19cca8e8d67061e0334714913508f2147c0d88c390bb63f8c5688ade81a7034c367864b029e1c840d4871b0e42192c9a881971fd9053e06983af1c5205fc0bc81730c960a8438c81a90e3238a40a742a18d9e1c8c1508de50d323fb2150c6cf0e46078c36e83cd1bf617741508e0f28a10a86513869728a106c684b8e9081a7034cb6a80232e6e0e540a8c2a101e211e2069d6d50112008400f8e2902f205cc00980570ce65474039871d0e3e1b440f180d302a20c5c1e581b1197a328c5078ce282a338a438e864b1af60ebc0a881a9944e065e89a931c82a31c7c38e814f8026359c18c40d38da21c7c0698337226a42742c890251ba9034e1e59135213901fe22d84570d36523202bc059093a023c212849d27e5004e02b824b0026023c06e80df278601fc33992a517050246872848521d501fe0a8807300ae092cb51801300fe023c06b80dd27860244321863917061bf4069827b05be053c1c392ab1c5205cc0bf8f651fbe3a3c9938ef682a3092c0098057011e03749e180910c722e0c03996a300fe035c37e864301a605449558fc700ae09ec16f83871c523d149938e7c82a3004c02b808f01ba4f0c048863902a205d476e415180ae004c04780dd2786024431c90b7029f004c02b808f012203749e186430c72092c03f86fd01ae4aacb5180730ac2053c7568395225657f42b1414f80e6015c12596a3002601fc04780d70ac203749e186fd0122190c06f863925562e0c06982810c3209ec06d8e29029e10ac36f8efb26ca06141d985630bb657a4260414f8ac20e541b88375225606146ac82230ac5034e1cf8ead2e4d02461258057002601fc04780dd27861bf431280f501be036c06b9281255638a403986490c66034cb968151032e053c04881a905f61afc79a42fb85f61afc71341a99c5a0bec7ab40918a0e122c1c385510a9e0244237882b107e06a4298839b086d06a62b096a3049617140d48e4f05f63f521cdc6bf0a623ee42758e44835315842e18ead0ac60e54893414f802638a4940814f1d1a1afc738414f80ae004c04780dd2786092c03f864902a2065c940972d255606a47898f5f029e174435f8f3720fe056c27585591da5053e0d480570026092c03f9281011e03749e186490502196c0a781eb0d7e41da0a7c15100ae004c04780dd278601cc06b824b00fe192431986fd01be036c95596a31e260e7c0a741a980264a0495581a91fba1afc7dd41a980ae004c714824b00fe023c06e93c30c925cb4069838701ea0e6c0d48ef502e642c20d4c0131c52015c04780f5049601fc1c380d3250203749e186492e5a0e6c0f4806d0126142c430876b03521afc76941a980ae004c125807f011e03749e186492e5a05cc6b982df260a428a0a8c1a902a205cc0ba90aa82a306a40098e2902a23a240bf8e7882a306a40a880d300ae004c047824b00fe0e1c07a92ab01260ef475d8fdd0236142c3a681f51f950ef60d4815100da015c0098e29049601fc04780dd27861924b9680d3070e03d40f4839b1dea3b9c28584eb009651c43dd439b83d2024c08d855d0e9a142c31741a980ae004c125807f011e03749e186492e5a054406980570026023c06e93c3049601fc31280f525024aac71481a907360ef4189882d227e14540b981751cf514561c38005111a1afc72843bd8736004c7148e8502fe39da1cdc24b0026015c03f92ab011e03d406e93c30c4a034c0a88507070e024c17d839b02ea05fc1de8eb902361d340fa8fc8877b141c0f4874d02363b5a1cdc507070e3f4c0f4874d02363ba40b990a485f70c4c0e788290c0a1db492f82df2609) (q (ReplayFast.packedGroup 6 0x4ddca5b88b499470cfc45a4c6f8316061c10f815698731fbc60fcba916c9301e1ef80bb2b39239e1ef88e697ff49c41884be1acea10c25ddc6d90dba4b8a5c1c6a3069e384a577c73b27d255643974adf847a1782568cdfb035a0de46fa44818b721202554c10f0185007600e8dcc954f00747564a9d803a38aa407c01d101d2a2600e9360941f007491b4a0b803a475a503c01d1c01104600e84108d0b007434249e5803a2792501c01d1a6100ce00e803292cb00744b249eb803a4e421bbc01d06ed27a600e95b093bb00749aa49d3803a55d24e7c01d2a55270e00e960e93630074a2649af803a54524d6c01d258926a600e8e66934f0074ad14223803a088a4d2c01d2a21268e00e951a932f00749ad4977803a3a9247ac01d277123b600e933881e70074079403b803a00ea33fc87710dd14ce33f8c1312ee14cc47a86e1134519fe60a867f14a623b42bc859d0ade304233fc8f50a660f649838c1516a2265c7b1867f160a2e24137836728ca36bc60b49978e721b844b08c090b36265c608420f841e10ea4d1c7371cea4fda33fd3790cfe379a4cbc5b91bba5484a5f49838c4e22fa4bac5b926bd098600e826092e313246f149619c1e363c072494192e221aa459d1350cb114ce5df88b311ea258460a85331282304c4bb8905160a246460c82bb16a20da41378e530fbe44bc5554533982a258447a8bbf116625d4609853312ef1684529453397ba1cdc3708f6b160a0d342998c1916a209bcabc45339ed62c142658697247a4abc6078c1716a20da413789770a663aba4bbc5e50dda46324bac8f5128222ca4b9d3030b29258647a88b312824fda49ec01d1279257634f914892b31ce42dc8e1092ab0fec4a9c2b9067e3ad22d2c23b2bf90ff61b783c107c63adc8b983fd024206ec0ca87990b4925462b0856e92931be49f449418b724da249ec0ef27d924d613585e506ce527c8d549279d621cba478c5f92bed22ce45988f511e22efc60a8b5118222414582892729ce304a493c9270b3a294a493c26f06d20f7498389191832394c3ef95d9067e3df248cc3dd1305244ea738c1e92131a5cb1049058d3e4dca478c8f50e6e1b844598c11177e30545ee8b5106d216745298f6b160a09bc8ec87f304de519460b8fc318321a5c35888f091fb1a5c95748f591da3052478c7e110ba43f430482b90bc61a32476cc1b16a2565c55548e78d3e02ec18b48e18eb2587c36048df8df2357a469c6d52b821ee497348b7a7123022459cc090b363042436c3d70bed144616694cf0a210f1600e8695280e598c2f9923d078a0eea3d8c8872a810f1622f845305a60f1475646f1803a38ac4ba803a8c931b7c313c01d24f115be2dc94ae815b1ac4056455d8b724e1a28bc6b70e5d13c615c8516890322dc9f443b589961a5c9af85952226150c0d5438b8d321c8a1c4c3d907be2bba1c0c5b917c10d4637e8480805b04548074029853a0e2200ec02d003a0ed4014801d134600b2146c5ed12a9060e351874c805b269c0c1828d005a234a105c2ab191900b600e822d13ba060c1a8855d04161c144518759003a0f7439d802d0e5e1054351833f0d810d461c5801c843b36a47f79021056236e210bc21d018e085a0c1c01d01d31d0411d925881b30ab479140d5831a0f0203bc6a52a8101d61ec949480e746843af95b480d3141c235402b87c6571c87f401d91e200ac00e84f10ade01d41408069076603a406c807700e60d843328dac80eb15bc37d807480f31ce42f0407589e215bc1d989dd11e2035403c80690ade265c03b807500e60d444a886270c922274453881728b608241d686db22f20e043788137094a060a378c37f29f2097c29289268c931c0c37489ea8aa71b9c4a44351927a265c4789477114e205c44e917900f203542b7807700ea01cca2d862704120dfc1c094f904be04dc1d681830db61294292891880f323c4278856f076627742b7807700ea0eb41b286db127a0d4412f837f0fea229ca3b807886a301dc0398dad2b12573a03cc9d300d303542b786fd00d21974a1c406989e215bc03483b3132e01e450388fd069e1d5c37489e880f3265c478834f11e213c42b780690766265c03c895304d60fec408886522f259446cd4079932e23c403495970de22502034c56f0dfa035427883b3132e01e403b807500d258ac2a983650db60dc432e86590d461ec4459890911be239c47e88f507ca0f9c37487ef0e06384c8be826304e6192444e8351120a21dc12d85e72756107c2828893023e467a3d8c997069e01dc2b786fd00f201d4b1586db0cb21a8c27883b310da254c3d8894090db01dc2b786fd00f201d4b1586db0cb21a8c27880d50aa619741d9864910da282cacb8a0290db1b044438865238e281c4f487b18dd2384a06ac4f10ade0ecc06a899700f201dc9b188ed126a1ec413589ad10da1bf42f88659069e1a8c8ef8e1290db13c42b783b301aa23b449a87b10cd6035413589ad04ca244c12f807700ea562436d86d307591ec6278856f126a0ecc9b180d511da1ec443689af28ee22748bc91d9253e25ca436c0d50dfa50e4acb89ac8f6313c42b7893507664d8c06a866b0dfa189c1bf87f5114e477c381462780ee01d41b283ac8adf238406a87b1136203544ac86270de61cdcb43856e8c4f24d406a88ed132e007401589a910da) (ReplayFast.packedGroup 6 0x2d54518453f8b0614fc37587031146217c7e78a510b3a3c2c5f748859a5a12b22c1d66b0a7f160c442853e95b30edc69e4885910a2d1c5b68fd715f22b649de4fd78dc637ae1ef869d24fd2b661328a9a910b1bac37f8deb1fb114fe2c18fd70dd61bfc7ec88850a7e2b642b3853295b31bac7eb86ff1fb22214380889d10ca45e456c4885845e4ddc5b694cd110a2fca7ecc22f0aee493c9be81dd0e3617827ebc6eb1bd704dc6f58b469fab1a6ca45946e8b072fc42c1852d17b93f4e95f87828b072fc42c186eb03221c04451885f2ba247fc7e7cbf52af62a6a2c1c58317e122165f2888517b9160e0c895d117e61bac380889d10ee45e4138858297fb532c5b24b49973e2cdc57dd597151d1d2e77b8b0c8a7f2d2457d946317f9006e3758703113a45e44a788ef009a226c3fb836713e221dc2f393432756098c7e788930272168c2ce84210e96006c29f88250ace10fa7e7c04d0e06227443b85e726864eac1318893023e108494d93989f9b319455f8fcb84d651ca7e4c6a310a93f160e1945a9f830fac8ce4fbf8dd651cc3ab82ab21b13ef69bb8fbb916a00b44734fb98cd642da7dbc317265a0c627d3c6d51abd3e96a3c89a904a92b6656c8aa315fe53a45a74ad9a7c629be537922f04d22b627d1cc350b3e317a3eccb1d20122f423ebc8310fb11d3ea3a85808b072fcc57c9475168d160602893430bce1bac1b3894f04c635344f88421023e1d3c3a587d70a7e16042c1825b267e0f04194920889c3138477f4f9b8912377a7c9cc350b36315a7c8d60115d118ae2f680770d4a2c143158b1484e3561c2f3966904be10e41384f8f820e4bba4a9d3a712a6154a0d2c1c3087500be01781a484570ccc1154f8d8e724efa193c0fd064d3df636891b493cb00c44f24f79890659224fdc10713f53d7e0838f5e910303fc44049979dd6265a7b8c6d725e500a62fe80288a230f5c2884f6d806e40e2746c7391d193bae2fa8eea852f02c414b4f698e7a5a1a0c9c1f103253d9e07696049c87196c72149e5804627927b2c31f25293d8e08296fa80fb07b403e4295855a0a527b0c6992cc127ee28389fa9ebf07b4a4d49cf8d2a56a22b4c56916411bb6a8c89ce851b1bb41464f5d8bce3f9c9f188850872097c5ab827191ce09c49884f5b8e723d0a7abd0a7090a42ba2b4cb050ad22c627aad44314bd3d4634d861c9e9f1b545dd4f4b94b616746224f49973616745214f479e861c0a524ca490b3a2eba7a1c8a30eb2584caa04f41979616645e64c5baac6316a74cce9917d93cfe11a95e5024a4c9221bc6df2b1e10da79ecba3166e2ba4b148b7a9e731be45534e8181b63a0279ac6f91e692a06540859b150d0d8e18183629e6f37ec36f4f358d761942799c74123d92e765ce8565173138ee71d85a30b3a30b2798cc5d0b42298a736ca330b462d5a723ca650b4630d271dce6d14a92ece11d818a93471bac3738bb2834b0f5c01b8021139e268c16281a501e538c67238e311c763db2618cc310b36314a797cb9f18ca2c6c8048bf29e5b55bc62d4e879d0e29824e6c9cd14c53caea9c8b5e9e532e742cf8b929e472e742d08a429e3f018401d4f179726168c5214f15acce316a789d68315713c36581859b160d3c2e39c930898a352643828137113a07743ff8c5095a308145684b958b4616745ca4f098dc61a6c93f4f079736166c5c94f038ace2ad2780c56718913bee15d89c882e305c40bb84129df344cc3964ef78b362c5a77ac3df13b13bceb4892cf0e593bae22596729dd3156c96586b509a5187e9e8861e9dcf1a74371844d24fe0c2c98d4ee59572167c5564ee3a66e460413d8545226d3b8637d8ed69db7270c11e83db08293b5e1d783a49d9f017403081e29c2315dc70885bb295d3afe2f89437084a53da75dca330b422d7a75cc6fb10c61cbc19d83ac9c9f04fc7274eb78e824442757ca9d0b2130ce6198c5c9d5b2ab42d18a16941f1a745074eab81ba4cba30fc2a306660c42307c60f0c3d0e7e1ca839f030d18369e8860c9d4b2f242b28bcc9d2f12740099436832306445f84e91ab1e061a746c6fb0b7a1cc2258c01309613a2e2cc8c549867167c6194e89a7a24f0c1884e878b4630c2742c02101813a0611083dd033a238e47180c1264939e61ee81e29cef5344543460f8c1e12ba739cab50aca2ae2738c42529e939be1888f95062939b62cd8a5c95bf2b7c0794e6793da3b347084e559f52148c7304e53875e22f2708c5770e724efc708422b8dfa0cd41154e518aee098214ec29d2bc5393e0d093a49c8b148c1bb4c2787ae409a5aac5a116a9304e6098a529817309c2cf8c0a943f287c2ce8b069827168460944d189a21a2a71fc3df178702ec0ef4bbd9786167c5de41bb837608ca71ec741046a039a20cc741083138b67168a529c5f166c6044e2d8b3a3042359c6b32832146498e48b391664c72715d3c905b5389e15d8b649c3b1bec1d7841090c74f14397485b90c6216cabf4e11ac6203ca5c6c6f914061b7a51fca3f0b422e32704ca3f0b3a2e2a700c0dd224937d638d872e9bbb1be435887349bab06f444a4dcd8336270a550c6fb154137261b491669b731cbc6d7c335082936a62de86bd0e65363639895170e5d35ce3fd93249acf51cc4a7825f1ab304dc6624d3185761a94a8f92c72a8123f626588fc998b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc2033c08b00cd051e2f88f3881ab0f8c8f1401b803603540a3847307fa14fe5a8856716b50ff68ff83fc88e7051c06a85811cd9051e06a801b0dd614fc38188a7102e22743ff917911de253c12f814708e618ac3aa8f090fb206fc0e183c1139610ec1eb90da93972efc2b38bc88fb3296c2b38a528eab1a6c8ff844d1d8a1d5431084b70bc61b6c36986eb0e06227443b87d90ffe19ec15c81bf07825b7c97996648fb33bfc531462b8dd61c0c44e9179129e229c40b8f551ce60d3c8ad87d888e7051c06a856108e614e62b78e3a88e73d542d183eba85a30ba0a3c6eb0a7e1c0c44e9179129e04dc06a88a7102e1bfc0da81471ace0fac2e28fd908e50fae17d94e91ce5051e0da86eb0a7e1c0c44e9179129e04dc06a801b0dfe0fac2e28fd9028e11ce4e590da87d71bac381889d0ffe0fac01382fb20123a921f5c8ef04be1bac38188a310be1bfc34e8563253230ccabd8e7281ab14fc239853901aa1bac541834f242608241f543fd8dd61c0c451885f16c655ec54140d58a72006c1fe84730a7e03543aa86eb0e0622748bc894f0c561ce437c8f431446552c0e192128c571bac381889d22f2253c453881711461d643158a63034a2c723aac69b0aee47fc2268ec50a0234b43aa84ac81ab181406a8a6d87ae3c2206ac6eb0e0622748bc894f114e205c3ff80d51c1a3f14548453987fa11cc00d853f0a7214dc5364a9987be3c22536c6e30dd61c0c451885f16b62d441468b630e721be47b58f4315b5273637f866a8a731bfc23986eb0a7e1c0c44e9179129e04dc7ec83fd114e205c6b3822f036a006c3028a990a711d266ec8de10ce237021fec7491cda1d24239801b0dd614fc71d83fd0ade15dc45b87390e06228c3ac862b139a1be47a1852916190ff629f8e3b0afe1ce42e286e30c0a1a749a886eb0e06229c40b889d0ffe03542d183fd1789035606a8a4a8e9311cc3a4853716ae14a45a847b787be49fa3a4c473045e06d42e2801b0c0a14fc3db874913971bac381889b0fee0d9c4f888a7102e228c3ac889d0fba4dac21d9541069a041c35486a71f821d5a3a4c6eb0e0622748bc894f026e06d43a48b0d28963bda3dbc6ff0dd61c0c44e9179129e04dc0a3cfd9045e051a29cc6eb0e0622748bc874901aa53a4548447388e63aec23987b7003614fc3758703113a45e44a788a7102e14e4609852d0fb32ae47e28a5e8a7347fc7988d85096e3b12239c7b7003614fc3ec8473004e14e2239c69b0dfe254c5b191ff0afa0edc85b84730c2e51e2239d0b701760f7c16f81b5116a51e423995988fb306d400d87b70c0a1bac29f8703114e205c44e91790dfe359c01389cb0fb215f41db835b20de0d3c1a68a728fb31bac381889d0ffe47fc3ec47b7a8a214fc37f87b70afa29b41db835b2a7e3b92536cf2b07be006c34e86ff0f6e15f43758703113a45e4477894f04be04dca448f6d2b42055ca878a6d291a5abc1db916b18dd29b6619874f2846451a3dbc1b500361814375853f0e061edc0138f2b11de097c4e58c3325321be438c8f430e91272e375870311461d6403b87488f6f006c795869d0dd61c0c451885f11de097c94c8c332af63b923a7c55318651d2606a8af08ca7167c5e243919f2e1cc206ac8ef0dd61c0c44e9179129e01341b3889b0fee1ffc77d83e3078227247df83910242091413a87b70275006e29f80d5003609c42b08581146616742b78b5c8b032d6c2b38b5104e214de117874e84e32d6c2b28b5e80371bac381889d22f21bfc00d894f25da04dc09c8fd90dd61c0c44e9179129e229c40b8a610386516c55d41399e02305206ac53f04e2035409c8b611cda13742e286eb0e06229c40b88a30eb222743ff8a330b3a2d741fe8b3d0e7216e429b8adb00ee3d0c37c8b628a6f1a7c1eb935111c21b2ca9843eb94661674afe8b5c8273171409c86eb0e0622748bc894f114e205c1f58a61034a2c6a1f5c5c502723a1c26e85c50dd61c0c4538817113a1ffc530859d18a60ff47b88f0b179e5b7c63182b9228d04e63758703113a45e44a788ef009a226c3fb836713e2229c40b88770ffe179cb34934307d6518c1318d4d0b4604e42ce81c30b0214dc1fe93f50e920fa43e98837241255fc4e5933e81ab03545b080d504e208bc29f86530e9f1ce492c46538dd61c0c44e887710ca1d3c7ae8b50828f0f7c5368e9c81ab1bfc13886eb0a7e1c0c44e9179129e04dc7ec81b507d60d9c2e288a7102e14cc06a8d670dd61c0c44d87f713e2229c40b88a30eb227446248b1b028e10ecaa08527020e1aa48ce40d5845e1bac29f8703113a1ffc618865328963a7406a8bce95330f640ee8a6d83c64df456c46538dd61c0c44e87ff1862512c7978bce84e309c475d82710a7e3c543758703113a45e44a788a7102e228c3ff83eb28c6168ca2785a10b3a070c58c83fd24261a7cb38833f07ae1afc329427184e22d8429f82710dd61c0c4538817113a45e47968d67004e29b2138c1b50a7e0fac3758703113a21dc79582710e9f039429ccb3d1df62b6a1f5c6eb2b0e59a40288703113a21dc9a185e711361fdc3ff917906ce253c1318d4d13e21d3c29b85392539051e1f58147072129b65368ae11df62d0a536c6eb0e06226c3fb889d22f223bc5368efb07c63efc53c4a6d94da53a454c4b5587c60f040db82328b07) (ReplayFast.packedGroup 6 0x31ba821c2d3078e04d401d4eaba7a20a6c5ff4e15869e154a6ffd0431d560b726a9cd810d1212a41ad8da2970707dc6a94a4b8b46292a580c55b1cae0b54078941294d31a6c8204a418b1e09520a6cb0102990eae6c0869506b63b9461983ab0dce4f440458b830d1923166ff88c5148229a26ffc6e91c2909764ee825d154d37764ee8aa6914317e46ff88a11bb90b6e3e082da81c7027c04d80d701c659e2076c6fb01da218a832c69b20ca187284ac4550cd2024429950918d62156a847d6630de1262e4c5909d035603bc26a4b87970e14ca846d18923863c426e5c1790bc136de50c8db70556372a845c5f911652c061a78b00915717cc34a86f90d6222ac45950858afa19ac84950818cd2158caed5065a15a19aa42dc85b27c53f7e2258fd49d1f45840794671a0ca06d436a872b0b2e434487c8671039207341978fdf1d1e03e490744d18d32134439146f18d6e1ad407944d18de21ca4268507f963241f62cf8b0c86c701741b14d7d8b761b4c71e801126f600946be507b955a166c55b50798df21ac47e092af22321962552caa508022a8a83bc73b2c191d6e375836f0eb52c061a58b009f831ac46bd96271f81296683b8a6b0b36296283bc5a30b3a30fa83aca5b0a6a2972839d045003522ae2ad8e570cba35ec455506d8cba30ba77dc4751df5419e77f867f2af5418e26589ef0b2a1b643948808a0c345c4344505f8a6a561282ec695054a36141cd4aaf8b3e2aba82dca170b3a2ada82bce73158141463358d8087571a241d584a90c65413e2dc87392bfa05f42ec4c8188923202826c34b1c2536a639d80ed01de36a2825c34f24254116358885489ff500427f50419fb2188281cc4530c41409e01180bca0434f5470f4def9bde14ca7e7c71b0aee3ef47e750118d221a2c35b93b0a01f3ba421392caa013443c39750038da61c943454ff193121cb23e0c2d501da03c435b87c09fdf1fec10287329fcb009401186b70d6a0b5426986909fc706bc10287309fc32e740c88ccb1d493f762e095b6899b13347edc6b50d1511c602184709fb310ac45d4fd38e5626243454c8189a64a846404c158d6e395a268cc15013e189c268803a9f9f4efc0794c758dd21b9c63a4fcd8872455a7e2ca230b3a2c5a442c88509f13f062fc86b10df23794a7f868c981b0f0460690fe9f7f0ae4650479f83ce04840ca879f1e213e9e2dc8fa712e93a2e34b927e98bb3a2c62e4c0d8572063465044b99852303425c8c249f7b15dc38d96309f2f26a427e4f7195ae57ba048c0910922122c86f4f5dacbe0c4279ecc590b3a299a79cc69725d230643454f2f8d2e1402640c6b50e65096e12d8c810ce93c0626492e8896311d421584b10ca93bee23b85f91af9399694686129c8f10f4586414f829e39926f7c66315b119c687a867120c937862468fda9b83370424884971bdd376601b845a9b9f373c24690889b8343942498dfc9b7714849474daba26a4ed472b4d859af6284c2ad4c3b987636c269ed0a709d639f2637c68913524b2a61dc48d205930be89a86371cad306619c82d4982b1a3434780a10c4d304e8f384148c6718cca338dab055e4012319d0230c663fc25fecdab091a40425d6c64b276926ae30b89aa8e933fac72f82e52031053e0a782af0e91053e825814f20e52e566dd848d20812e267c48c6c8ce319c487c463b8c7610c2178c2f12a0d2e1e23c8de89693010401f8004968703fc10d4ad99bbe12348574a99a59a4ed4a3d4a6d866a1af252bcc192006317a529d4a50e05291e296828d1875289651185a31619288651085a30b362892510ca210b3a2c3a520c59b14ad2876519859d16b9280e528859d17dd25ae629859d14c1259e1b884c7134d254e9c28a0313d118ae0d0803a877f22d475a947904aa093404f8065084e25944d7956d2645006e1df801b17450efe00d83bf12ce006c4a98b810c560efc78b8b371732290c3748703113a229c8bc88171e120f5c5bd91dd0386516c54749538c560efc00d89531532259e5c08b9915d21ba41a685531c263f245d0495380360efc3158b811e0e3f5c574834d0aa63c2c5d047d9972a29042cd8a448b03580450e43bf8c56160400d86ff077e3c8cadf8b8123fe2e844a98553069a2ba2354ca470b3a2eb21dfc62b0b02006c383889d22f23c8c3548027077e2cdc8ec8b7a877f006c2c0862b1e461aa401394c70afe06d4383889d0ffe45e45748b81166e2dec79e826d06d2477415d83bf023a1f62354d4c71e460f7c05d8e211c0a1aa413c82772bbe00ea354cf23036a1c1c453881711461d6445a9479067e11343608b890a4e14bc354852d170e25ac4b383ff07f607ac8ce47d982760f9c7e9462b80362d222c0cf290037006c2c08b650dd61c0c44e9179163e53a455f45818fb20b7c00d8b6514a618142c0862b15b229b45e94ad98dd61c0c453881711361fdc44e87ff22f223bc1b3917d009a0f8c87f83fb1f7e4732315c01b0c56168462f462b803618ac5324a5380362d943758703113a45e47e647d98c56006c72347559c520c62315c01b0dd61604381889d114e45e440b862b1ace2d92315c01b186a18ac00d85810dd61c0c44e917917fa3a743758703113a1ffc0c683c10036166c5e981a318ad18ae00d8fa28b03006c5fb44739c5236c21fec13704be3ef2045cbe50b3e)) (q (ReplayFast.packedGroup 6 0x25642f9831706b636042528695115605041d5853892b341940a086ff0ac61c1c44e88a310ee217c4ac49d38e72537a0a0c98b0a6e262c39c8ef513a60c5c11795fd02823e245b690db069a154ca6441418e721c1c451889b0eb2211c7c995d3299201dc7494067816a0504033461f9d56187a09ac3d906e2067c09f8153220a04d2402c0fd1009274e3448d8113161bfc117873908ce19aa33ec67d28a1262ea28867d0811254634587b90e69238e50c8db71b4d231622486e3134e10dc4bb43178812394c18b40ed8e763ea472a80ed0b850c5e18b945091571884254861c8f6f14942529588862f03a418b467da5ea38ea18bc3170dfe158c18b85611e650c5e2048e53062d10667428622874708d41ee88e2862f10643db84090cfa17c41d1869d07b60d5c1aa8525265e0c5c04f94ef05ba39847d489eb06e240921d1d4510cfa106483b835d01ea10247468e551d4e5c0c4e987b725ea262c0d78fa90b4e398455483870dfe0ebc70e8721291a4cc431c92110746051406990751189034e0698e391a92542c718467d88321edc20486ff0cfa1a741ed835512a219ac18b968f2b1248d436d86d328a617741d6467d8f6e1064204924714da3982214c6fd29de115c214842527f63fb475886588833106472984088a7322ac7724419881210642f887b70dc614e434e83db06220c64292805f29de115c6ff842927f514e620487b7083217c44c586fd0a721cec7308fa92012103c33e89e3291a188431c915313ee0e8ca1d909d02ca396451049cd86e6386a16cc6fd144e0b648878e2b01e22eea4c5c6fd06e24beca298a270bba58aa4accfa327ee30cc2708a4692a319ac998805f2bd9106629c86ff083215f47dc4623846a3cfc6b944198812256420c89cd0c451066204895107ba10624a8c40912a225663908419875e10624a8ce3b0f6e454c37186ff222e0f5433595ed0c3a4d94012898a920308ec1d7840e89a30b4c26847b78f6e0f7434a86e311971cec39147b7a8a21a543718ff50e821a24b318d8108121edc1ea8e611caa3a3497a8b010d6e129456f47b78d2a1b8c88b46438df6104229cc3af0811119e25285e088131024794840908ce3c1a268c451089226ba204c4d108123b92268c40920f6254429c86e31bd6102429c84d10036119c32187b7046a0f7437586e314662a446288ef714e11ede268846708122ac42cd8acc8c87119c2048a8089a314e437f86951b021a242338f610cd61ce4b3184a519023054130446792b214e2206c3d924fd1026204853911963f5ca44440991961024371869d2292006a204c8cb0dd614e41ef89d90e0624044538817256e1edc37184090816358c09b840d0412516c0c8440d87be1b247fb8e370342067405a86f10c021342205c69d0dc64522204c6890a72232c6c08d850dd60f7c4ec8703120222748bc869d0f6e1bfc20690e32242102c20494cb0d91102687191211fca4df4319840908cd10366c08d851f82190a205c40d0816368a480cfd70a71232e6a994891aa614e4637801b0f6e1bac48088cb0ac245a2465cef71195354e3db86eb120241fc29c8c6f1e06006a519ca331d6d31be37f853918de1edc3758703113a45e4a748b0d0dd61c0c44e917929d2167c58c4c6f8be636046c286892cc61a543718eb7076e0d6c6bf8d531b461584335915329de0164714916b022226a401d8c6f01ba178472b84290e3618d42bd81de8f6f3cac3db801b0a725754781c2352bf928ce11a874107ba4c842f081712bca004408792d106ba1b5caff47b794663cac34a85390dc61edc37f85391e060edc6c08d851aa614fa781c6950dc61edc6bfc3b71b0236143448d5306b6454ca7792871b4601640ba916b1ee231bc06e83d905a928ce34a85390dc63adc79549bf9e062aaa465caad11962c3229ccf170a7239b437583670e0622748bc94510e8226fc2d18ead29f235fc58649bf8a7251443a086eb0e0622748bc86e3142e26fc5194f6193da1ac437c92af0aba504a6edc65d2a39232e37588cb29d1290e8bd94769157402c6ed82b120dd14e600d8d810dfe1a2429c8d85089a190e455866a8b6f132c404845f059600ec54e859726be04c4b9f435386420fe41a9453980361a2429c8f610d2a598c37186ff0c86290c94c84511c764e8438188a7102e16dc2ad8f5d0d6e1ad47e790571d4a064406a8b9c8b6f158400d86ff05720b1c7f0927f0e7216dc7e74fe1a0ae3f841a781909487190c2b086ff148615bc2b14a4380361a2429c8f611485190e00d86890a723d8437f8fc10c853d867b0805f0fd53f0616f8d810d12181424184a509520edc6c290788c87006c6c085f320a230bc7e086428f6b0c943da5079a01640c43b38ddaa0cb27346c04a439b021bfc33586950be641e229cc01b0a7236046c288aa946728cc51194e9148539ee13288ee8a7339ec00d86890a72113437f85630ac21ce49d08b6d0e06229c40b949721b514e673d86ff20ca14e42b150658036360437f83b71b0a354c75645398ac214e27f2c4a50af939ee00d85f30dfe419473d4e93962a2c5c5828b1d0a6a46148bb4e7b8036360434486050dfe3a4c7f29051090612a41db8d8506b6376c8058e7b206241bc1738766a0a31bfc828801a9fcb006c3448d810dfe12943354b018d2a1a242f994ef22a62c0435b8fe505aa) (q (ReplayFast.packedGroup 6 0x1086abe8a1684e7047c79142639d76047e268811f0d3e2734403895f15f61bac3a083db0e06228cb0988e0823f273408f826304e658042d08b1884e716041b391671445098e75d811f939a179c26884dd12be58044f5870717523f1444e88a3113609cc13185b915e221943ff885f0fee252457490871a9a0da46eb8fe70dd6108408f8b1513e245641468b1c92bf1d044e685e70cde27143838a1d113a16e443b89491b5225cc25b895f0ce927364f189cd140e565c55f4a0794661344a5d869f0996281c957843908023cc2519c4d11f4e28aeacb905a94431a7c7fa86d1124127365b289cd1d75281e39d83db0d3e132c91e8f7b27ca1b2c36680b30d220b1c50349cd939a1342505ca2d145628dc51e8a3506de417a4dcc26f1371278e4f196012b2e29ca4f1c9e31d751dce3a083d5247a1b2c36886971cfe4b449e393e90e5e3c6c343823d09fa13e43b9841493c713444f196011f8a3e9c58f49eb81d2436a4f1c4d116ca27367d38a1c938b03a429f498b89961442354c6a90b421664522495b918a28724acc101010e0c7c97b493d86e22482484c739121124e639c8e1101ba242674686f1281d083e51e8ae3041e2dd21c9c367129e0e4c09b9634918b58047e248bd8e72581a1bbc2af06ed22ce2fe89cc8bff17e448444cd8bfe1332455c71920051e462ff8f008c63035c76d43c58dc60f122c5c4a91d2d09864b682608823081431843778a0e256a0d3c37314150346723840080231cec00880d10e9d004637f802d0e9e004439d839f06ae0d542088791034e22aca4441a78e76069c2c589070d7217041bb88c11179162e35e93c50a3a148c9a941a78e76162c0d1935d034e00746cf48ab8e760e7c1aa896d04c215dc45585330cda11541bb852105851e4639d874f073e00441aa88b30f225222459c73b0e5e1b5439985c10b7e57cc1bb479192da1e42208c0110e9e1cec1cf835506ae104446886f1115652247ee86d5140d22ae2de893c88231a6439d872f0d964442008c74f0022104439d839f066a0d7408794890abb0f748b481712bc91046016874f0aba1cec350911111a21b2c1ee8411209e0c5a2aec74f00221ac44dd86ff005a199435b86b51d020f7439d839f1d4e0d74b81810f046239e4afe841302ee3b9470f9080802300b43a780110aba1a84349c3dd0e760e7c3979233248e1b2c93f88c88abb1d3c00883dd0e760e7c39787332466491c36585c31466188c6be927e802300b43a7873b00221a8488886cb0aba0c5e18b8ee480231bfc016874f11561cec1cf873b0e5e1be433286d30e6608b445e801102e605dc81092cd212900461ee8e7903ba004431e869291571cec2dc8732914307942e147c19db603ca3c8c3db0e761ccc2dd85bd13861e423dbc2cd1ee637123a7c74f1cd91e4611d84148e9f00b474395971d5919f616685111b3e309c28e8dcc8c3f19b468744d189a23ab22b7c6c5110e45e4a7c44e989d2040c6a7453986960bba268d5971cd910a6134840984d62b6a1cfc22d01cd0c5e79695971e550beeb3a940085870fc40bf8f56805b00b42f881410a4a0c5c34e929908121b8c37f82c3073e0bec1ef867c873f1a7494c85f10a4a53bc8a986e31ec24abc21389a92c12016435886fd0afa22cc37e839f11410beea7786fd1f6e017c21484571eba0c4421280af06c21e4414f8658858700b42f881410a4a1a7494c915308120b0c1b886fd0be21b8c82042c380ea19f20a0c98b081200b437e85f102820b0c2688ddb0fb64a6438c872105f640244e688c527ae2712268c2c3005a0c5c20486ff0ac6158437e87390ade2db486d893b1e861c0c37483ab8b3630aa161c141081200b44c586fd0be20b0c6ed865d0fb64a6438c872105f640244e688c5013a026c49c94212b0205bc85b42fb86e2009c75093c71ca10b0e016814108120c5c4c586fd0be20b0c31087190e421c1c1d582fb0e0e22748bc835b0dfe15f47958ee509a20d3c7a1908320fa13a458843ab86e201d412e93c7218a0b5a161c02d062e10241ad898b0dfa17c437186ff22a61c1c44e88a722f2205c16183ab0afa3cac9fb8ee509a20d3ca2d85cf0a5240141328b1089a32be4ad68bb687571c1c37e873905f73c2cae98f430e950b0e1b880751fb109761ec9378828300b434a92991b02102437e85f1185e1ac4478837112a24e0a033c9a91d5d00b64c582fb07be1a744ac83170812019c18b825d005a05040c88e73069e1d3c7d1425d92b2114422483170282262c17d83df0d3a1024b3185f3134e187c972897702a6393ca44402d93160bec1ef869d12b20c5c204802d00cf187c29286db01c61bec033825c805b2564228844908120c5c17d869d13160f7c07189a70df6187c016825d87562772016c1412912102437d86e312b21144224831705f61a744c583df0282134407189a711561edc30f8f6d1bba09741618ee50c6656941b0802d1c6e05741d644d188a2112437d869d2cc617cc4d3861f25ca25dc1d5c15307590bee18b814107561a2417d43ab862e05041d582fb8a72134417d45398e0e227445188770eb23e8c61984e117ca01dc58644d19f4630cc772834b0aa50eae20486fb12b21144224814113161b8cb3185f3134e1b7c1d58539201e1344a9e87c089a3598c268453980ea0bec7398ea51e5630cc52195ac8757) (ReplayFast.packedGroup 6 0x1d049ab4ab997c211e21dac19d07692ac6275911d06252aa631b93b481f703ec99e4aa58a0a137c4544a81812e38ca538c78d104e155c2899689060d2866a9e913681b3036450c8a71055636dc2a78d6a94e3369c2a78d689433286415882af1e3128f61a7834b15f1036651e854f1e3a03646b74a6fa6d2379c2de86f0948f1ac48454a4581e248fa521c0211bb128f66db9000937726ec6f34a399a92123469b4a3381ee58fc3de4a29a59a4ed4396411789fa045c5144a2f8a46496a506c09f1aae2832388c65b0e2128b61a7834d14f128a6a9080f285fb00dc05d8e05180d0a6e1b9827701660bf4079829b2a19170e2e1872c944302448b586129417524401d8279132d281e71484fa93d71b8c2f9903f0b6d278e37087371ed5274e26589ce885f4b34696847d085e16424e6cd2d230613e24e2c6951d6d26e634d85f30d12132c808498b87ba190a4bac51b229525ce35189718be620224afc7592a6d1836462834d29850a8e125860c84af0a8ca9e825692b7112c22989a69293158c84249278cca401a478c35b0cda401a470c4391ef5217e35888f0889f35b458c4409881209a42274409881229ca3eace7729a209a456e444f84de2a0a1d3c9ef26be4c4c1029441074d02de22780b71ef51f0634b84cb016e13f2264c4c926211c06a6d8f3c8c0f0dc4b2b95fa87fb0dc449e83d7278e218a1f8c60514dd0c1634f83050e9d098e1f8811f045e098c2b08078854b02dc84d426382e2006c34b811f04c60f7c1f882a51f6649fa152c11f04c602ec1ef83f102e2006c302822f0aee1f02131c11f07e2274c0b8801b0d2e0fc42bb86050a661bfc33683fd08720edc13e89e504c61c0444e904510ca181c0b8835b20e218141528ca5154a0d3453d42cb8596239a3e0c69709fa14044b881e284a30a0c126825087a3067c1e843fd89f244d416143f1823e0fc40b883fd11c2217c38143fd823e0fc40b8801b07fa1e46265825487fb047c1f88171298e4d2c9de83fd210d0fc61f8879102e21c1c44e87ff0036047c26887d50f822b6a470c6eb1739231698a8bee90bf229c40b889d22f206441388d671739201e0be817726ed1f064538817168e0b3c5af44d18d2e0f643e0946109a11f56b00817115f205c400d8af1181a3e423e0c1a320c51e46a61960126951d1e32c849f0ca11bb62df960284c34e8c3fd4171823e09840b8822d0d731a7c9f283dd0e76440c4ae86d10cfa02ec9bb9325024a1bb233ec73b07ba53ec9e393e91c8a1cba200ceb5080222d20b8c11f045a05c2338c51f0a421cca214c5bf0d7245921f8ce73173a09c421488ee82e31cec1f8811f04c20f7420a8171016219c433e8e732b2e09c233ec6932c0219f460f469394e6565c56d467dac0209a454146718e761a5c8af95f482e3047c1ee82610dfe1cec30283f104fa105419f81e3264a04dc0b8813f0d26009cae692330ff619f438388a30eb21b0435187330e5e163437c86650ce24052376d1030e62081460e87fa8d271cec34b923d22061b44397923309fa132c34392d10ff519f67398f8704e1195e33e922885a728449cb82d3007516062658697016213f2268c4cb0e8d0676265819d0b290fc608f8261046a0fc405d869f264a36d410284d10982288431143f1823e25b437f86050b0203946da85b90b7616f431180b101e638f483b83350cca03a4349853308fe38a427b83f08b0325b43a08697222625d46da85bd0b0202c48bf95e509fa018c26480e908b51606378869289a308d405d93250d3e3072130c01104be098426887ef04e11346383889d22f2004412f84d110ca34aa268cf2b04c3047c302820f04c2158400883dd046a3b3c140824d09a1098671e835504c1134612f87071752227443284d10cae04dcaf283031c7913465b293750d32588c5b144218072443220cc6f1184d09ce13989ae87470e8c20c87fa88030934493420f84fa00420ddc6970de2597208fc4d1023e006c21081bb041e100437587032c0223bc12f858112b6227443286971f4e132c8ab92af0872181c2d08b3088031bac381960111de227412f88650b02256c34b84cb22ae4abc21c86071451083e10781bb08421bac08f801b09a21c0c48b889d0ffe1bb42008b552cc91bb63758703113a1ffc48b8fa72cd62d54b37420f8842047c00d84d1041e52ec0dd811f2c02006c337842109a2083c20085c52cca1bac381889b0fee22743ff83e3071e43fc3ad82330eae3c4408287d50f562b12200c11f1405083e3758703113a1ffc7d3966b181a59c20ddc4210dd6047c38184d1003606ec50e889d10ca1a5c7d384cb255e455c21c86070b422dd20ddc1bb08421bac08f8703114e205c268801b145e287434b8fa70996262c957820f1f9a10020ddc11f0842006c26886ed0dd61c0c44e87ff0f22167459f8b4b07c606ec1e047918dd61c0c44e87ff1f4e16845a08c0d16991bb621086eb023e006c2688a2f145a1c0c44e87ff181a28e48398a0a8b030f5c16687eb017212063c886ec88433d2408f84d100363e9c791426384c62ce2139c2d30dd9098e37486eb13722baa08fc9cd023e098c2f38f230dd649a478942639d76047e08f83d509a21d04240951904e6047c24088c504c509ce40393e91ece16f42dd87c084c7047c2408a1c823f273408f826304e610842d0957d1571)))) (q (q (ReplayFast.packedGroup 6 0xe6c2628f1487370a9406494511c42190a152c3af2cd60e541cd825385120e74a5d94511e26131c78a86e31c421c2437d85b723fe1c2c22584530c2e256c55389e91166094c15286e91c261a8c51787348e170a2475d86fb28a2388434d86e3073a0324a5d83bb0c425394385844f0ade301c351967106e2524c79b92748e171b8c13b903f12ce051a2dbc39d28a252ec798866b0aa611341dd94e4873759ac144839d297651442db8f150dc61a6c71086fb072a1c2430e967308a6256c2268aa704ee0e6c75f835b12911c262f985f129ca154c79845b79e26131e144839d098b565c75d42898192514437084c51e2a3c4c14489912cd60d3c39b87230d3e102413e835b200d0a262628f151e261b84064945105121c2c1d8923d1d7659aca7291c7069e544a144c0c928a20a248938e230c863c4c227834b098a3c54134835b04fa3fea144c6e10192514434f8288898b1b8406494510d360a2214dc69b0dee1b846b091ff0be2114c4ad86df154e0e6c80b40c99d760a6c0648395869e3c4a14dc29b1e250a9652d85a1188d0a6e262844f0b6e097c1358f1529761c6c37d87310b8216fca0786a328a20f5c26383951e62388436089eb110e53944318a6d10ee3bfc19c833b061e12dc05c829b134e00ec152812b075916de262844f07ae59c438d91d90fe61d6437d862a898b0e5479880c9098a3c4a264c26506921322262c2650692514426e84c51e2a01dc264c887111e0db63ee9179102e0bbca7c838524060db47bb44c58692365cacb9513073901dea2894bb00ee55041d3c97329c90326b3583af2cd6398435186fb07aa59c41ed844f098a0e54798871b28a21374a5d857f0192539426583a70db250ec22f82531e71032637d8369070e19bc15d85ed201241546378677100206fc08e887910fa07c40ca87f10fc61e843f2896f0f7e1dc41f980c9064202a41754395872a59ac1ed83d5098a113cb38959529ca301c78943958e4252eca2883950b6e53921cac7091e261c6c39094bb0992113c75d83d72ce20da4a2884c70dfa1c7c3878f1523fe17c43888d8b0cb640fca7b839504ee3884553470f84d63f0a384cf130e363aec37e9451073a565c78a91ff0ac61c1c4518759069e18aeb0986c08b6f132c95744c99e26132416f83f707c21bf42db44c98e3613222dbcebb1e2a565c1ce83491a821f1cad7828729a9132616f86fd28a247fc4cf865b0ac60e747a18706898b0f7475d42fd8dea1c3a165c7e71a5636b2152c59728562a72130c01d0f59087e5ce8d5c827f1b8c7b5813f26ee0f7c5e1812504c2239c13c821e84c3098409f937707be2f0c09282cb013a02ec37182a516aa112c702931128020f24900938e854b04fc9bb83df1786049404e8955116a0a9481e89dd0a4a112c01d82c905f90a9645a833107be04fc5e19377024a098416586e3034629045494261827e4ddc1ef8bc3024a027437186d50dae1b4c81f82a5132e1494384844d04c10bf68fc87fa854b04fc9bb83df1786049404e8b551dd61c2413b86d3207e1b5c36a86e3054a09865c6866a843f09dc7d2413f843e098409f82cb85fa17cc81f966316aa0b2c01d42fd88961322130c21f0a760bf41ef80bb03c207f410f96630be640fc371923d0a7616dcace938f02661b7c39288ab1d0613144d6421f92aa02ec1ef869d043e40f4a3c84fd06be112c31581e11f7609dc5aa819f0342098499180f123ea3ad2315c69d28f2112c1af813f12aa2d547dd426184c2381431549558dc62572347c25f102e3562234c469026e47743f69179239620444aa92ba88d302ec1ef937703c2082423444118df6503c39a87190e363fdc347841103bd14462888f731fa10a9634f82a51f4921c629a88708a7353a413287f30fc214e24e2c6e3138935f607f919c9ae747fc9204d6f8c2e11526b6c73d0bb135ae7328dc081b303643194d69a75e42cc4028e7c931316344c446738dce19cca3b4d67812e4b825cad46d1729358e0dc8e7c9aa7138c73e4c0184fa338c572cae527812dde767827a96670f541b891151c392b965998b7718022b92599cad516ee2cca6a6c6ff1fbe00b26a4c3dd0dc61cec93e4681879e0f3434091008c0f1bdc39f83b10c0e45d2388c6f50e2134de2f8865b0dea53dc6d980f1067611e48d94ca5851e3292695ca4514d93296a74834923c9262e1d8898a92bf56b44af87f29903097c0084c7b86960a3c8f294e898df0aec9f591dc98a30d245f04c2f803653b49d34c2b8dc64d4260fc6050a6530566a087b08adf41342b79536980f0d2c5f0499f8dfa17c4775967308a653dc4cf807e90cf09ac89787df0fe2219ca7c86c71b352ff67a8802c945f28bc7a74be184ca576493b95ac977737d49bc4aa3891a2d22516ca2d15452ea65fe84970916369a5cec48d1ddd2bfe6c3848b1b052a8e551834b15fd2dd64f68e8d1d9a03ca5aac27904ee00ea5a4cb4901012d3e6f08d9c969b3d545334b418dbe44dc0988964967f03fc0434b3980e2026428691bc96630c7c1559482962313ac586c4850ede207c415841d062611043128e4c96031c6428043f187e248bc5a7826515fd2bee2c58e3495d7284c6f34ae3963652a45b047b798f62ec41478ace8caf0f5c39d86570f6d26e626884cb262226e256fc69b215912061eb85f3059a40fc2404add87ba) (q (ReplayFast.packedGroup 6 0xb7c03b9535073a2f520cec077016e1b8c1ee80c91a921cec39186951f46301c77240b7816e319c03b8f2d1232319411980c905be0e745e78c07157502de03b83dd04660a9486e80c905be54d41ce8bd5016e372463640b780ee08cc06482df07ba0a9486e9535099616043e0825100ee0f74064826f016e338c46540b780ee08cc1ee90dd2a6a06841e2809f033a20242aa80b70c4d0f160d0845f19421b6436d86cd0da6155404e80b70c91067603b823307ba4374a9a809f0de217040ce43c1abb223943ef42a5819209bc11982df00ee0a94a9a839d0d2e2f548f78c6c854b08cc03b83dd054a0f040d18680878301dc48c80c904de0a241b48d41115e519477287c7110e30cc1a595370dea17e415b82b30d46124c14390bf27ed0a96064826f05be01dc01382a51f4647bc14442a580ee032416f802704de0a941e093e310d61fd41e29473151d0f16064826f2afa0d2cabc8b7a87832e8c14880c904de01dc0da8c5f157e53a41a585390fe622bc42e87cb0c120adc2f4852d09d10a9603b91751322388c4c5429180ee032416f802717a508ce148823321690a4603b83dd052243741424291a91201dc2db8d4918b508cea4480c900ee1a5c34d829129c2316c7a08231869609a4abc40c9878208cc1e2807701920a941f5869f0d7225749f2823104421b343788808854b032411983c512aa0a94142817118b50fae11983c50d3e032403b895d0e764f9436786d10d961bb47ee867d1386100212ac68504a90f161528233019201dc59083c102e2352458d43c181920c5e7298076854b0a9411980c90e7e1b8403b83dd24fa2c6c73a8af112322c7c56d836908123f0a152c07713c608ce064907f062e3ca403b83dd04661cfc4ec8f2d112e3e8c1528ee4862f01dc1ee82330e7e276479688971f46181c1448f2b06d23f0c1358ee4846754d41dd889d22f208cc1448f2b19024762119d48900ee59340b88f291e5a00b40a3c25f11de3caa064c07701925224119807501920a240a380c907760c5c44e43bbaa6a1c0c38386e907d6167c62343a783c20ae498b4317a2f254d479591d904be00b418b4233819252242bf808b028e54d41d38077036a006c794866f0dd61c0c44e889b0ffe1fdc1dd828907c61d6c87f83c1071e1e7c11943bb834621b2064c147074e01dc1ef84c501920a145fc83c5174a2d9c1dd8bd509a2068c76585cd18d90f160a380c9074e2d9c2178bd506d20a142628077158209ac7e1879118d903261e28147074e131403b80bb0192150c12f87ef04e21c1c88485688a8713142a192a7168d150e03b88b5067e131a064c077118a4d2c3f780c9098d0f160a383a7098a150c131807717f22e941e28ba517f20a14262807707be13440d18ecb16ce31fc2e6cbc3026e24cc104894f04be45e445a881125f1150e0a38c61028e0e9c2e6854317e11736262807700ea16de9a595972169150e0a383a7098a150c59e9597152d150e0a383a7098a01dc5af959720ae150a2b4c60b11c230e22a1c3690e0e47dc8ea868f114d131603b813f18ce2fcc62d84c500362e7c2688bcf07762d82262c077027e319c5f98c5b098a150c38388a7102e01d46628bcf026e47dc5b04543a5da319a262c077027e13145b044c78b9e17348b144c584be01dc09f8c6718b601d45e7836925da4752227d1dd0fda472c1b483df11ce22d415c833f078645740c68209178510be142807500ed0f165ea8b6707770f8c23443a7a0fe051c57c83a716361a6c5908adb00ee530c1ce8af10776113471a8b1d0dce1c0c44e917923b2097c1e243bb828e530c83f8077073a2c8457c83a716362b6c57883690ad2475412f83bb078b29cc58e8b2120fe41841a78553163d0eee37186f911fa17c400d8e211faa0b64229895b11662a9a1d3c69316410e562e09368828f0e5403b814720fe0e745788af914e60d3c1d38ae907c63aa48f18b1d102245e456d8fcb28e62c6c12f869b1b150e9e1ca835b15f2051c56d8a73069e0e9c12f8409163641fc34d8d8b163a34e4330842f1632173458a8b0508ca41ac3869088874f1bdc1a7807720fe0e7457891d90fe61d6439b862a834306842a189ee873b1344013439580ee278c1ca439b8dee55da1cac07707be1b847728737071627647d18f2d0bce022c1a795131b363caa152d57d1e550a263298bcc84a7351c0ef414780ee52244f194c28193097c65140779d763c4c03b8f2328a252ec1b380c91e2a0834abe8f3111fa5392064c0771e463c4ca5d94510dc61a6c0a38723019259ac1ed83d5089e59c463d8c071e625394358897081931b8ca5d94510d3601dc7918f13028e1c8c1a780c9073a1bcc129967107ae113c29c8c7b01463cc47028d8b0cb658342f891ff1b6653da129d4510d3601dc79195671d52097c6c58f3084570eec1e2844b13d60f82064c34f07ee03220a3cf1300ee3c8ca2894bb0e761cdcb35839d069e0326375801b12e6384a03bc289073a051c79886e70e06228c3ac889d054a0324a288ebb0456113c6a08f151c4201dc321966a84570a2475d839d04563c54acb8f1284570a241ce81471e621b9ca2894bb0dc62574b3583950aa60e9c7094147854a0324a5d9451073659ac789834f098e094c8388f151a1e0d6c115926f128a38842f8872329222c0481f895b028d0e6e144839d1e26) (ReplayFast.packedGroup 6 0x3d041f181df2695060e08b8387011601dc129828504c6316c13380b701920b7c03b81170116094c142860d0305099eb3183d9142240f413942538dc21cdc73a41df902642d20d0c34d07c61ff46064117822e2cdc08b80770116032416f94c7073a2dec1b481df151e314413294f917461fcc26587e111fa44bc0d082b91c0e4b2c5cf41df822e02dc5c041a1822e2e820cec0b717e906668c093370a8906461a484c90d81051e05b8bf6822f022c06482df00ee051c0c886e3022e2d9c39b8e752696063459e8e21033a2d8c6988b650be6077a08bc1910dc6022c26e80b7019201dc0cc87371cea045c5db8f4115221324710819d2a6e094435186a512e20a4208bc6e300ee022c39b8e7501920b7c71081170be6068485a81df9372117c4ad8de50735068606495ad0fe61d640ef80c8822f02dc0648117118a538462890b4822f1bec06482df0e6e1b8c03b808b1cea402405b835b1c421a6c0ce839503420994ad687f30f961f843ac823118d20d2ca9b95af056e0bbc35182870c5201ec051833d232a59dc08b8a57056a05f48354231980e03220d0c0b701922a6c55e8d31157d067632d829a8333022c05b80c917f20a140d0819918d623f46368c5115810666064819904ca2b020ccc285034202dc5fc80c900ee47643f991790fc221a43ac8811069a43f444c954108760bbc15c825318d906460648191033a06641428c67034209bc4a0937483331b8403b808b0e6e39d41198bcf0462032405b8bf3069a01dc8ec81990fe645e463287e10eb2204487e82ef2a8210ec15c825381461a8c104841084671b8403b808b0e6e39d405b80c904de4dd443587f523b258745db419d96ce06445b0818d019208c4541823326e906460c88b6316ce2d8404580c905be01dc370873712c24d2c0c68409167a23f469f8b648323022c0648077032209bc0ce8c5d18d61b8439b825106d2476445787f308721f84129916718d1094e91e8f7b014607447df8dc284a301dc04580c905be31741ce8bd0833b032404582df00ee06741288027073a1ac46f3828484a3022c05b80c9176e2f547a088fd15220a44b0c82338692544a0cec0c904de47643f987e106d2459c6a0808b016e067447e85ff118a42d415c9582833b221c0648c6d033a077eaaa9536833b204405b80c915360b3c5694191811602dc06482df00ee2fcc62d8c63073a23f45e78c6518a22aea0a3c147032239cc38341918192051c0c880b705be01dc0ef866f004e42d42bf819d176e0aec119419d80ee032416f866f004e1bec045819d05762a420efc8a7102e228c3ac889d0fba03240c896010df6022c05b807703be231462d94e10dc638847a19541087617cc38d86a304124e5c5088735207a0ae413989a7269e1b7c051825283bf03240a381910df6022c16f80770afe0e740ef819d0467228c3ac889d0ffe45e405b8077036a2edc8ee9347257607c408e81950f421efc1f9832f06421b020efc0b715360ae404b88a7102e228c3ac808b019201dc0da834d098e3d0caa0843b07f6380c19781070a1607ac4fc919c83231bec04580c900ee4d2c0c6819116ca09c43838f43033a0ae4701419180ee022c06482df26960e7459e818d0df60aec0c8819d913a228c4538f430fba1d6440b87190e364d3caa0843b01461a8c10481df183a1cd20a3c6ff0df6022c26e80c905be01dc0da814726960e7459e818d0692064444e88a3114e1f743ac881707f6480c1f3819d07ca097c133823104662d9415d82eb012603e4054876b2a820b3c353894710c108ce47e9060833b22743ee818d00ee022c06482df26960e7459e82e92bb20ae45b28e031e8506461388706831b02dc5a341478116137405b80c905be01dc0da8265028e23141ce8bb723b21fd445381910e0d051e132834902821c0ca3b86c529f21fcc3e587e12b5e0adc17482ef1aca00fc51941418692099444e836d114d022e0648ee5028e54d4795826501160504794414781923b940a382651e55051e79580c91dca522403b808b1e5201d414491d90fe6379c3ac819c8117032405b808b1dca0d24a44807729d2559c3f982890fc20f640d1958b079d0506a4480c905be01dc37f960107763cb444e814122f2097c8ec8075051102de0c680b701920b7c18b81711e523cb40a381408463032416f840915c506763519536831b067403b823301920b7c1ce80b71a92094472988d102e22f3c5cf8c650dd60dbc15d89110e7610a483b87ff120e0f0c2e0818d1d1d067603b823301920b7c1ce80b7033a352439d825104621b5436e82a502e2398476b833b10c50a960648bcf18ca0aec9d38c62846302dc11980c9046205c45e78b9f134631941b78703057622743ff8877078606342cb84b70cf617b46314231816e39845488abd0d4608c2128c73b0d2e132c2c083b522be444c34586912b220072118c0c90dce1c0c44e88771d2a032463294a316c906760ce80770466032416f839d016e032412882a5173e50f444e917904622d82152ce610d4631d482642518192565c13494a116c508c606495972b5a2f3a0cecd4900ed02de05b8b67016e3cac03b83dd21ba1a6c48c819d016e03245b28b6104622a0a0cec0b7046601dc06482df1e560e7459e40b7846601dc1ee80c905be02dc371819d03421cfc86e927d0d2a009c14441a18192))) (q (ReplayFast.packedGroup 6 0x2aa423f8f4f2275045e819852b022e40bc06d80dd01be172c7d888ed1cbe045480d814705be0b9c1718feb20323bc418b414781b6037406f85cb1f6223b472f81111b6200fc03581152036171c818850904a603d443d876f10561d8c15d910705520d143dd85ad225a11bc81586250c2e129433341178b963ec408a901b01b6037406f88ed1cbe04446d8850904a6108c271811705421dbc3b5882b1032230c2d484ba822f138c12980dd05be0b9c1718feb20324d1433784bd106e1d8c1a59106810740cc2848253010640b40ce8e5f04623ec408881151b62406c01f80fb205e138c14d880506823eb207dc1111b6200fc08a901b022e142412980f501f614c47d6883d1b461db443d82df05c6051a07dc115203604446d8850904a6037c26e84eb06de40ac80c842709aa19bc07d82b50fa503ee171831d084e01c415f938104823fac4b2836d01f607cc0fb8f8302563c921b6c7631f420aea152c1591e4908c608b809300e2142412980f501be07b4152807d237a1de441d833d238214c46d884dd09c613ac089902f2056406c02c9035095208c2152c36d1b62044c152436f89ba13ac26c842720550db6284825301ea0cf441f84ed0a61045e284825301ea40dc35f901b022636c408b902f09c614c419e883e822f40dc35f901b0226045403881170d7e406c08a8fb103da044c6d8850904a603d406f86ad156240ac19e883f10b214c42d984dd0afe504a19ec253056b1d8c88f41179f62024c129807d0ebe045a0cec083205a40cc087901b056a067418bc6bf206d06768178423021a3ec4087901b021636c4038903304a61a8c18b819d20550c5e2848045154a137c7d6883f107a1e54158881f106a0c74220885b227106768178423021a3ec40f6810f2036042c6d880710a12094c07a80df01ba067480c831d267a1d44415862508d61af481a8549259640c42528532833b017c817810d1f62043c80d810b01ba067415482f9268a09fc30b89ce855336c46d184711fd506760f6807101ea1d7c3b282a90f56067215ac10d1f6207b4087901b00e2142412980f5056a1d7c3b48763104e210c99e83170a621afc80c841b09ba136481b42b5821a3ec40f6810f203601c4284825301ea33a415a85310d7e137481a903706da406499e833d10560c5a1b6c4d91ae218d4a00433d821a3ec40858db104a6002498c431784a6043c80d86bf206e142407a853109ba4fbc0868fb103da042c6d880df01b633a4235887f0aae18947928d712032465c42285b30afe570426986df006e1bec0ab42b5821a3ec40858db104a603d4148810f054b0b3c80d4083a0660ad4152902f062e397c087808320350c5e81982b5054a40bc12983170ede1d8c041901b0226045a18bd033056a0a94817842d01ae0c5c6d881130222406c7d88323063a40dc80c84d90d0e13748a88ec31aea3fac7639457049a3c7a18bc2a5205e033c284825301ea0c5c3af876910ae210c29884dd223215fc2d9431784a6447a152c50904a60a9441f8763059e406c0878113022e397a167c32120510aee86a9106854b094c07a853109c6137c72f902b021e406c19182a4856b40cc0068e5f0216043c0868db120360ad435f8083206e40d48178641154a40aa15acdb11f62094c07a829180d620fc41d876300fa000c04040838d7e40dcb6c9034801b40cc284825301ea037c049800d1e4a01b40fb88610f0220ec406853109ba13ac271902b205e44642bf85b10a964ccc818400d812640cc28480f501be037406b800d1f620444b948db1203601ac1488082854b40dc3209034810700fc12980f50ebe20ec04185310d7e435427590370c8240aa14dcdb100d6024c284825301ea138c298883b05230554814400d812640cc284825301ba0a4440c807d00d600040068db10226406c14d902f09c6201425e82df05ce0b8c3378feb268a406214dc06b1b62023489a429184a603d43af883b0a6213ac271902b205e44d424e916f1b61094e06f848304a640c4248848b20564a9481642899d8e0a160c6902e84a740d412984831552094c06f9037050a4ccc8154285892636c408982678d7e406a129c483187640b4242902b03bf044c80d80710a0e04447d8810b1cbe024c0ef876b1ec640a2128c77903d208ce0b48f248463109c26c84d508b24064337861727023faa0efc05903421374271936d205d06866ba81751d8d06761a3821a832309fc80c418d836a06e47c181251a75060e9ed8ec305be0b8c7f581479de2406208bd11f1b6103263d281010ba20d3c10d40b78a0e040c298883f10561d8c793408b997a1c8a03bc07701920b7c0458027028e2cf4064807705be022c0138147022e0d9c05b94f9152102de08b80c9016e01dc16f808b004e051c5db838700362f543f987591bce1a8caa04147816e022c0c68147030608c454d418d830603240458117069a0f8c665881305762afa0c1c18d022e022c064834d1c4e332a045c1170116032416f807703060e740ce819103422cf20c8c0c905be022c03b8183073a077c4b8819d0d46045c26e81a103222a420cec08b0306032405b88fd022e06740c68c7b1535077e045818311fa045c05b80c903be0dbc0d0819d17e6381c0c641df8116060c47e80c905be01dc1ce8117070e09445e7826317aa08cc59e4183822e02dc06488c50306) (q (ReplayFast.packedGroup 6 0x6d40198f83028e044c085901b1cbe508402584eb1dda45fc3b887ab2052103c1fc8321132a08645ed91310ba2141c81884a12059051e0da8001205609fc7d880c904a636c40228ec9009325fc72f810f20360fe48144033836a0004815800304fe3ec406486db0dae1b7407a80dd19d200cc6d8806b2c723b243b18e5f021e051c05780b1203615ec9fe9019205e141499e4033836a001e000902b04fe3ec406480f50226042c80d8e5f1dda1dc43d592572051000613f8fb104a603d40198db10226042c02c901b1cbe00048188dd3094e40b40388507000e01240ba8ec703b6011c0d080a703ee1daa024c27f1f6200cc6d880590216397c0009031000e129c089825320363ec4814840f2489001e0da81b903823e0c7da8ec6800300cc6d8810b1cbe044c80d800304fe3ec4064825301ea036c2e88049036a06e40af8f83205e0684a208505100a0ee41e48001000e24ac80c4049806636c40858e5f04fe3ec40648d950f5e210c0c68049084a109c816902f09c627ea0c6c27f1f6203246ca87a70eda17440198db10216397c089901b01ea3e7c05483c509c6109c81740c983d640a2024c10b1cbe000c36b86dd01ae33a402480471fd63b1c0939048806709fc03d80c9006606220afc1c1031904b62a78880822f247c7c1403384fe3ec40648f2503d201ec035800301ea374c8168507056a043c02f901b022e1d8c99e901904b204b404c8095205e3e0c0988032825b04b4814411780f6000c1548117049e4e2a096c07b04fe3ec46e9902d056a043c80d850700d6094c7b1875f0552045c25286170a65032603d806b04fe3ec4001825301ea036c096815720520dcc0648ec7031601046e98081205a1d7c28382b5021e00cc80d902f01323d8a064c00301b604b40ab8373205209fc7d8815f27fe40c481780990a0a03240da9692819307ac7c58d9501921ea480d833d021e397a13fc36d2056035c06f80dd11ea406c06d88ed1cbe04446d880030dae1b741298ce9223e1d7c3e7827f09ba138c8178427131254147c1866f078a22540de8ec7024e018c01d880f04b23fac9c09018878b000c06e80d705be0b9c1718feb2032093c03289a505a90db606b80df01ba23d480d80db11da397c0888db100061b5c36e825301ea33a4275836d1f063b249ed81bd05be0b9c7638feb024e0184407929108361814a1f436d81b6037406f88ed1cbe13ac06b88f5203604446d8825303424f6a118c57f0461068600186db0dae1b7406e8ce905be0b8c0d042319a5e40ba0d0c57b2031045e6d88253223e2cfc72f810f2b3d020e6d8803f2036024c001825301ea24c486a8da3049e4e32001c083205a141c1188e5f022e40c40d08db1021a3ec4087901b04a60db498c8b3f00060ed681480c980d607ac7b180c886db08c472f8117206204347d885d1021e406c07a87650f561a0c8144083810640ac06f8425062f11e4142c49b2069020e08b9031034236c41188e5f021a3ec42e8810f2036020c21c81472c721da442186bf154a40dc817842d226a4b3c31b84b484630c5c815828501ae037c04180dd04623ec447a901b034236c4129911f27b61d7c16f82e705c620647f590190d7e4d1481b866f0d0e44e48174317850a035c06f808301ba08c47d888f5203606846d8827f84a64f6c16f82e705c63fac80c806504fe185c81a42898a0a40ba142c0d701be020c06e82311f6223d480d831709ba020c271902f0f7233a41da4231834236c401f81172062020c12985d126321d843b287690eda1eac4218f9d1f0608c4815828509ba138c1b6428584a603d406d8d75015214c47638505050908c60d08db1022e40c401f825326321da442187610eda174404180db09d63bb45528d75051106360c68ec683430684816811320361afc81b903509462aa20d0c10b1cbe024c0888fb10226406c08b9031010603d40d0902b04621374271902f084e4a844c4857f1f0606e40f383c511720654763812105750f1628380710ba21f943cc877d0f4a0d1c10c42318a0e04447d8810b1cbe045c818808304a627ec41f883d105620d43b68d751d8e08c4004846b0777153c15dc15b1e4908c60858e5f02223ec46ba8ec701ea036c05482bb036a06e42bf81df90a63e0a0d0c1111f62042c72f84eb13f620fc415881f11ae16ac792815b1d8d045e08b902d0462397c1dd81df205601c428384eb205204447d881132036024c7b1876b03410f0e60f844083bf0eec253811703be40b21ddc2311cbe045c8168db10776141c12980f5223e00fc3b087690eda210c05485a10a610eee041823101ae037c06e8117205a0ad47d888f5203613741188e5f0106138c81787b919d21afc81b83b5a7de5cfa15ace5f1b62141c12980f5067a1ea441f82b52056173c2988f9d09ba138c1cacf8306db4ac481742bb81ea036c6ba80a923220a2215ac1c51d9108c608b902d0216043c0a3902b00be08c41549035094a35bc05989aa84631d7c08b810d028e40ac7d8810f203640b4283807104a640d425281f7a05206761fc8f63081e264a0a3c10d1f62043c80d810b1b6240b4283807104a603d406f80dd008a267404086250ebe1d8c40c86bf206e1af4814866f03d65bd489c90190d0e40ba08bc08301be33a481a849f0c764b32041c0df19d240cc04185c72062045c8169035093e) (ReplayFast.packedGroup 6 0x38621280ab1cbe074c7d881cd1f06079c03b85c5036a041c10a87ab03b2016c04d8483206a582491080611786038401d40ab80ee06d42e280a3024240ac0558db103923ec401f848304b230ec38c84251ff2582201fc0f7223e00fc3b290330f561fa212cc5e10bbe374c61d41c98156048481581b503923e0c1528db101ee01ac049903504b207542838505205a40bc24d913484b336c407b876b0ebe4e7c88f902f090644d461d41d583de1e343cc8861250a4e6c1f69028815702ac03b8121205607540ba9031036a171410485db049e40b4245850704a70aec0f48ac50a9e06843d2424f893a4b0a0eac0f9045e3ec2090c12101ee03e40558db0824304848188175036a3b246d8412182423c940ea824f1f0601dc2e28495223e1d943d58f9d02b23ec2127c15b1b6107560e48fb1009606d403b85c509d602a43b887ab01920852090c04b036a01dc2e2824f0a9e152c8169033024207247d88ac50f4e1db405484dd09ce4ff48174121809610e405181b500ee17146748f8303de048412984dd01521dac3b887990f560654562857f1f620754745915109f5094e7c1812103de012c0da84ef01521dac3cc81950afe44642c2902e849f06d412787711dd9093e0da80770b8a44fc3d58f53158a3e0c0e48fb08463447c07b92ea84331e941a1821a83ef048cb4b41df863603ca0edc52301e506e62718e5e835721cc80d41a1904e1e34235801702950676083800110161374279902f01321414298883f0ec6021c9ca8feb238a0ed480d403f820e00fc88f87610eca1db43d580a9273e3e7426e8394832f07b4083883f10820a443b187ab223e021c9ca8b431cbe0d0c7f591c5203506369a6912c8253000426e84eb1016397a093c4231672461c25e831b0d5a19bc9e2903680c304a4093842519d20182070c76501fe01ac04a80011fd627940708641203640dc1ae850b06361df20afc54b258240ca0aad6390ed2210c55280fa821b00042488497205636c4031808e8217065c27d40fba26a40ba06bc1751b61033eb1c84df083e51643b040ab82da3ec2053c6ad206d020e19a851d24c9018689d847c8093059479240078a16142481b89b12065000e2758d4e8003001c72f810b1b62043c80d8001206601247d881ed0b96094c07a80612032000c16f82f91b460d4c814406180d607b42e58509232e4cf43d5876304360d3c59f4003800e397c0858db100d6043c80d8001206601247d881ed0b96142400186db0dae1b7407a80dd19d215ec7c19029012a4662003c001206601247d881ed0b96142412980f500c214c442087ab042a020c76380491f62001c06d81b50372077a030c4eb00c240aa041c001206601247d885cb0a12094c07a80470382057c81580611ab602a2030c00701be13742719413205d012600090330006037c06d80dd11da045472f901b00923b1c030879d01060b7c17181a120323e0c0f9825905aa06f408e9292810701843b780db01ba037c4768e5f022236c401f800701ea4c1415080ab205640bc26e941280c3036c06e80df11da397c088833d1b61012606d80dd01be23b472f81111b6200fc08a8007000240cc00186d70dba094c06b8ce9024e213c7c181f300920184127880f0836020cacf828104f6181430b82df205613ac98287750881020e06d80dd01be23b472f8093022236c401f811520360004819850904a60b3cb99406181b6037406f88ed1cbe024c0888db1007e045480d80012066142412980f51b463fac883973305ce1d84191831d0eda40dc80c82a101560dbc8174049822a406c06d80dd01be23b472f81111b62094c03080631b463fac815910705ce00369069304800f000400186dd0afe164c00381b5000240cc284800301b604c40d59029079207e480c800d1cbe042c087810d1b62406c7d891970b960fe43d58b42801b000c00381b5205204c406d81ab07924064000903303f2142407a800d2036044c6d8806b067a5bd2006c003000e06d409880db03560f2480c809720524744000903303f203d419f82e3001a36c40888fb10b960124b8f400d800240cc28480030db61b5c36e825301ea33a403d806b007e5ccc93587bb1b4640bc2758b412055001e00090330a12094c07a80071cbe05547d88111022a36c480d800d0b8e40c404181651e4a029c9a480cf1f05029e01f806b01261e743f287630ee21df48838341014d033e08a901b022236c412981a11129020e000903303f240a2006c1551f6204440038e5f000240cc04180cf001a0a6c81680fb205d020e07a8253000240cc28480071cbe05547d88111022a406c0af902b20520c84041415f89d6356c7764155800240cc0f685cb01ea0854024c001206607b42e585091bd900ce42b85b2800f0004819850904a603d4085810f021a36c480d8fb100d6172c814840f07f20c847af87a5033a055498789a08003094c13f8fb10192000481580071b6258e402287610eda00cc77680488067057c72f827f1f6206347c181b71d8e000c09380332d2d0636000902b000e36c4b1c875f103200cc00180db026206b474d823082bf0004815827f000e36c4b1c875f103200cc7d8800301b606e40af8f83205e04c40d6857f1a5d001e019827f1f62000c0858e5f000e06e40e08f831d8e04c40a3c055028500ce000902b04fe3ec4064825301ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7638047028e02a4818814b02b2057c6d8889505be08c426e93f9030601944d986110312406c0c6c2e3242a40620c4c695000257d20c1c2df0146000409493b30e91057e0c184dd028e01640a5842702be115a0c1c0fd000e3b1c02392c882db303c0afc4a92069056624584bf2059052e07e80071d8e011c81784e3259102a60a380071d8e011c0548db1029640bc2718231090630ec0a7cdd3206a1904030947b0af9052e0548db1028e03f40038ec7008e028c0a2902d0f0a2a8a054c147000e3b1c02c84a702f63ec40b48f25029640bc21380a903d2334c2ac40a981fa17142e590330c7a3e0c29580071d8e011c05481932051052e0f484e30b9e15620a3c0071d8e011c8158ec91dda36c43b787870296124481881470275052e815800700063b1a0a3c0071d8e046c11940039dda1dbc3c380fd2732005c0014145893244d2094cdb11fd6406c6d1853c807f001c76381c10b9600fa092c335203640a4082c10524ad048e47b94fd2731042e08d830681f715242ab8233206101860308425050a460c4f6847880c7001c7638207040208147928fb11f0606dc56240618b8a40ac0318061021603ec6d8410b82f622f2030c0632056171403080fb02f636c207dc0d7205e03de89a807f893e40d2030cfb1020e018c0038ec72056013c2e2807f206607b40308db1094244d481784df0ab2397c0b48f2525de06d40d440618b8a018203fc0632056171403f8f2502d236c4030c0d700c240ba06bd63924562a9203fc51f1f62041c0038ec72056013c000806d03d24bbc0da81c1036e397c7c193e101e60c6c055902f00fe124c0d48db0815744d469696b9093e3fca03fc0990a0a137c88d406380f2001c0318187045e04348159031092244d481784df02163022031c07902c2016e81580070b8a00046d8963902aa1da425a8843154a40bc050842d0a3234b49328637206e142c35f8bb31152406c26e833106b6589c26a40078156018c815805b1e4a048c094815b1b62001c07b405b80b636c407d807f205a018c8158ce901ae142c323903680b703ec03f902d00b60436251903480b701fc816807700b605b42ed851f25a903ee0a280ab01f604340a38db0821b016c03d818881f7018c81580ab025205b46d880072d3a397a07bd6971cbd02de022931880ff02ac03f8e5f016e07dc79240b7816e0004055807f1cbe536434f807700b640c4031902b090e11842a78c0f09f212b40c68f8302da049474d930e816f0004055880b1cbe01fe02d903100c640ac24380ab00ee1714283812901fa035c2988db1107e056c41588d71e49018e03f902d00b640c405580010a0e122c031883f10761d8c07b902f016e397c88f8db102b605b47928fb10a9e07a40d040b789e6202a031c07f205a043402d90310916141c03180ab00ee17140a58db1020602dc07d85311cbe40bc26e911f2c1211743b284b30f56207430b874f0ae215242a790331e4a26240ac8f831f3a3ec20a5c07f205a016c818848b0a0e01dc2e2815b02da3c947998fb10a9e15440f48107063606843d291c9068e06aa086c05b2062122c28380ab0002109c81780f7107e03ec6d8916b02da111c7d8932f037227ea07dc0770b8a040c05b81b90a6103de02d9031091602ac03b85c510561d8c461854f07763c946d88159223e3ec40ce8e5e80ff016c818842500fe36c424e815b1e4a057c0868c0e80ff03ec72f807f084a001c271902f0a320c5a003c05b2062125c88f876910861d943d587610eda03dc05580770b8a14c4284850b0a0a40cc81b902f1d3602840c18f8320363e740038fb081f7016c81880ab0002536440584f309ba40bc28280fb1b62040c24b80b7107e20f43b18835272a02040438feb0012471417c84bd2b3e19040a740fb80c6000424e808e80ff109402d90310002046409181251e4a3e0c0f7807f1cbe0a140af814b0f2e210c05b916b1b6102de05580011016016c81880770b8a040c24b812080ff109414281231e4a04947c181ef0232016c81880770b8a057c0a591b1227e1ea43b28f9d1f6205b46d88497223d016e05b805b01c201fc8158063084a48b4b04869b1ff101fe07080b702ea36c406b850501f5016e03b80010156202ca6c80b700b6482c030c5772269016e0e480ab00b602dc21284992d26460c030807e839301dc00080ab29b202dc0ba8db119d20734819850901ae40ac9109034816f000403b80ab02ea36c42e2902d01c230ec283810301ae40ac0e484dd016e14c4312883f0ec640d488f93951cbe3faca6c84f70c2e0c2c9838668839b174c18641c981ae40ac08180ab00ee1714000932f2c12397c213911f205e1da4271968481c315dc03b40d7815601dc2e281292c7248ac45440ab8156397c0e9807700f2038481580ab1cbe074c7d881cd1f06079c03b85c5036a041c10a87a90ec658e406b40e18156397c0e98fb1039a3e0c0f38095036a01dc2e28107042a1ea43d787631086038481680710a0e46740e48db118762cfc9ca8121068a3fac1b1901a8393038481685070156397c0e98fb100ee17140da810702ea40c4245825281c3000407096c11b6103860558e5f03a63ec40e68f8303ce01dc2e281b5020e08543d788430f521d8c0ec800100f6038459f93951fd6474c983812106c6567c24d92f08243137427982890a61) (q (ReplayFast.packedGroup 6 0x40ac00787a90ec658e46d880c71aee40b2063c05b20561ea43b196391b6220ac81980c381f644b205cc05b2056120c242913520590126007804901ee40b2024c00f0092141c00780c300b640ac05c8db12c721d7c3c68763020601ac00083072066175431e86851f060c6c04a81ef2379030e0038ec70236012205cc17b001d016e00780071d8e016c72f8145205a00fc07e81c1037a3ec47c1817b1b6230ec5a4875f02ca3c9453883972065016e007936f008f129481a400f8252397c02380530172003c81584f3093a4db2007c0c3036a011c0078f8300b640cc0f980071d8e047481893990f061e344878f251206032a061c0b90252397c023805300b640cc0078f832062001c7638001017e13cc81584910b8e030c2b685730a961bfc0308f25169a05840db8fb08187001c763811d109621248c7878d2732243c0db8124817304a472f804700a6016c8199031000e3b1c000902d0a9202e405f84dd09e640ac89696430b5502e602d9033206240b42a48047000e3b1c0078f83023a06d4091902b02b205b2023c05b206612dc023405b800e3b1c0078f83023a04a472f9031000233a406184dd09e613d481580c7017602e46d8963902061d8445287b3036e16ac7d8902d0d0a061c02d91491c0102e606181291cbe13cc81584dd2062001c76380b9205a16ac40d881f104e20fc46b89fb024b3c94065c1611f6102e606181291cbe031c05c842d206a128c4418cb90249031e00381291cbe030c279902b00023b1c0078f83023a137406380bd036a057c7d884f519d20a2c2eb8076818f001c7639031009e1244029805d1b623facb1c87610f66463c22287131edd030e28d80071d8e003c7c1811d0252397c8188001026240ac06580c301822b5c0da80251b624e6447484d30f06031c2bf92be8197001c76381312056146c0078f830252397c818800105be032c012805300ba134ca828db11fd615fc3378495123e3ec4342831b058e406412282bf0fa61d8cb1c40cb826240ac28d80071d8e003c7c1811d0252397c8188001017e06d49cc87830f32057c7d8815509ae15fc0ca80c703de2294065415f800e3b1c818800f1f0604740f3890282ab19bc0da8f83000e00043648685058e406496f90288263003c0948e5f0142001c00093cb00be109c4fb932f0d92117434282010de23a0a092c267206d032e79280a982c236c2007c1291cbe000400790330b1a081405481b51d3606bc0108037026202f44908f20815340c40948e5f001e40cc28d858d282a40ac24880071d8e013c1028001014203cc0548f2502364e643c1878b0f9e209c41288d7205a4464b5c84dd087e006406592d703963ec42e88f8e819719bc18d83b905a20b0480c40a9801e40cc0948e5f116248640948e5f001e40cc45881cb1f6207442c681b30a36505481580a12062014c05484dd019609cc79040cb8922001c763804f083610b421f902d103e20fc4fd40a98252397c029800f206616340d9812b0a360814050800115ae135c03ec6f11305003e0948e5f206212dc0038ec70b8e011c0aa815f03963ec40f680cb020e08543d491b1109a243c79282030256003c81584f302b202a4050800101e6049426a400f820e171c0f682150f5221343c387a5014212dc0038ec7000212449cc800b001e02a40ef807c82bf05540948e5f096e011c02990310b8e169c0038ec71a8613cc8158a5f0bb64d9c0b08a51142e3c941a78147203640d4441902c82ab04a472f84b7008e014c81885c70a1202840038ec7036a350c26e84f32056013c24881550a6220fc415881f109a23dc21f84450ae640b420d811f0a320d444d383a482ab40c425b8047000e3b1c2e38509020e3ec40b08f250a9616745c140479b62040c02341258cde0c6c0298ad700760b7c16382410c02406415f95010249032e2e4841b084e10b4815902d090e1524065414b80025b020a3c90f228223da094c0071d8e071c01f4117800e3b1c041c1c1007d011e818902f0142001c7638db10082000424b85c70a1202043af87650ed2209c3c68833103a210c48785311e4a13740548083205623dc81693f922320554696866f0afe12d43128637008e40dc079831b13e902a62e3902f0a3240b42a4856c810740c42e38db1092e14240038ec7008202043b488430a6213743af878d121e3c943b2881d014201ac00094130afe011c079831b235a3e0c095808308aa53bc89a8965205a00b42a48570810736c48188497000e3b1c02080810ebe215c2e38509050a40b42a485ae808f001c76381ff0406045c7d8403f828e04a4032815f1b6200fc80d80472b3e286c16f818c808f00fc80d815f1b62051c09480650c2e011c44a82df05c60642023d221187500fe0af814702960b7c01f8483187610949238478807f057c6d88147025201940038ec7015204747c1809d02363c94005811901fa011c0008231223e13742718763205e109c4d48989049a40cc80c8509007e3ec40419037205207e46b3415f828e04a40009283206904a681a8129028e000489041298252060c0a5cdb1000e3b1c054811b1e4a04747c18147014622542418c3b092e1094818847d08f24df40b286fd248e29142ee83df03c502a60a380071d8e011c05490310296109c0ac815f1b6208c444a84dd05be06240c180651366115c30b84b28313) (ReplayFast.packedGroup 6 0x161c819820111da148c81b83230652406c1799018802b07bc0038ec7001e40bc816850d00e2002c7d880992b8a153c818817b1b6230ec020808103aa1d7a005c1171cbe00bc005806b08e5002e00585cb020e003c817850f03da02640038ec7002a070c8ce4015806640ac01780371e4a011c00a8e71009240da00ad02d003a30ec2458014803b003c81784230ec620ac08380071d8e01a400e95931b61011e08b8e5f006640ac02f809b0016172c08381ed0b4e003c0038ec700021ea410a821b036a06dc1a380bd1f06406c1798303025647ac033942b0b2100de18d800b0b96041c0f68001006e406c0249037008e46c43d4921e808f001c763811b006640ac0178047001501261979028806f1afc01b9036808f0c1c738902c806f001c763811b006640ac00585cb020e07b41a39035043619043d4902d23620c1a019c02f022e397c00585cb001e40bc06b8472805f002c2e58107001e40bc28780071d8e120c017902b009e107c26f8531107e207c21f402f805e0a14816402f8906045c72f800b0b96041c0f6800f205e0004211802f2056011c818854900d220b441587ab107e00dc6ca402f801e40bc211800b0b96041c28784df01ae14c46d8883f003a20ac034401d81f6002a00ac1692061002e007902f0a0a00bc8198033002a40dc81481eb005e40c4819800f205e02640038ec70002002c6d8804101fe4c64024876523a21eac00e85d100c5002e00a9037205200bc8198209000e0004083800b00a64744030801c801740cc007902f00da002c0388f25205a093c02d902a80c3081c0c24053a066005481b8523205207ac0179031001e40bc04c80071d8e000443087a5022e397c04d8053036e3e0c10280f3066a406c1fc85d10435014e0f5800f205e026443087a51b29005600a81171cbd01260358048802b00bc819803320520cbc0f5800f205e02640038ec7002a36c4035804101fe01268d39318802b00548159029065e00bc8189033049e40b403881eb001e40bc04c8001020e17449ee919d108600de0da8121265d0056814832f03d600bc818800f205e02640038ec7006e36c400a806d00163c940298e5f0092016e26f800f205e107c0038ec7009e10fc40d882110321e2425d813b0afe06d40db91eb1f05014e2738f76802b003c8178099005e40c481481eb065e00dc6d880071d8e00540248e5f01f2139cb2287788093120c7144015805e40c48148107001e40bc04c81eb065e00dc6d8841f000e3b1c02791bd0ef24cec3c3881f23821e9421f84dd09ce397c0298d4315ae06d416f81052732406c00a93bb1efe406201bc06b092a03fc8d380b6806740c42418491091640ac961902c805f40cc0178033006e045c61d8e291cbd00de0038ec7206600dc6d8804101fe02043af87990f1a003c817802f205a14340388099022e397c02d8f25023607a40a48861009208147c1902907da49ea02dd033022e397c017902d000e3b1c01b8db1008203fc040875f040e0324024c09b001e40bc2868423104e11b403880990002218418d80f30a46029a01bc037006600048b54037801e40bc017902d0a1a108c019902b006e1d84024846d00e20264b1c810709be36c41288625000e3b1c027800f205e0c6c35690370a461af433785330c0a2bd2024c033001e40bc017902d084620a401bc0071d8e013c007902f0f66137c1e14033808e00cc023902b001e40bc2e280d71b6212ac81a4033a056120c007902f005e40b4211850d020e137c81a84ab1b6258e44ce875f0ec6189441388191a5e12f42bf86a5206e1cac39485231142049a017c07f00c2147c23c8025259a00046e9902b0afa1cdc3888533011e124c6d8400f800e3b1c0248fb1001e020c72f400f80923ec402d903303da016c01b81b5006601247d8805b2066172c284802f205a041c26e800f017244d429884a1032e36c202dc02f205a01247d8800f000e3b1c89a80ab0906128424f8d2d1f0636c448f857f1fe6454201bc0491f62041c81980c70b960852017c0491f62001c763802f1f0602540f381b7006e016c000831b20520cbc8e88321206e406c34382f3204e0b5a02dc0071d8e01247d8802f1f0606dc0f380950066016ca3c81dd07b200dc814832f23a240dc343910e806f141c03881070b9e4672017c0c1006613d40078ce9005e074439185d30c7900be01b80010182163474d92d7004200bc05e40c18066016c81584850a0e01247d8810709ba40cc06381ed0b96085429881b5107e065c41580c31b6100de019805b2056121428380491f62041c26e80071d8e146c2619033018e07b42e582150a6206d40db883b1f0629c48f58f24806701247d8805b2056001c7638001020e00dc07785030a3640cc06381ed0b9608540da81b71a8602fc7c18db1004258e40d6875f0afe00ca01bc0cb00923ec400780071d8e02e401b902d223244d49fe857f09423e0c48f8db0806f032c024800f000e33a401b8db11a862b5c1ef80c10ba61b241c5858d2a99030601b8db115ae350c0658049000e18f4364403780923ec42e7805b205658e43b287ab0a0e01c406580491f62041c00780a1000e3b1c000806301e60c6c07b8f830c7a16344c485d309ae00dc01284350de23fbc45f80c081ef02540f381b71af9032e0248fb1020e001c763903303da172c46e80c780b6))) (q (ReplayFast.packedGroup 6 0xf6c1c540998a3e36ea04ac73b2889020e32d82fc80ff45fc48440798aea01da035c5f1291a3b8c034d5c90c39019e7cc8d631f8d018e7e2905b143a39ec7a4406185a20f8202fcae52019016e39186d10795014e34a91da80a31bfc830802c809f498c01640498d361b8c09f839d1d6e01d400d40478d2a3d84829403f87be02ec1d388e680671b9c529862c805f1a746b08d8b1c860194913401d8d323f6a00cc6a5069e0ef200bc35b04fa00cc01f801d002e58040238ffb076e0e1c4788483200e249ca5080190c163ffc9d68d5110d6126c25486e90a161f348008da1150a11bc08182b3105e20c4196918b0ed220e200cd601008e00642f5910b0c121ba443587cd0fc62a141598247225d00667fd83b7070e401c01786c30dd2182443588650f9a221c3608019009100be7fd83b7070e401c3818e13114600bc00c87cb00930adc5424047869a0d2c53f403f8066005c00e87ef15b500de2e280768067102400b402f8e0622744328ffb200e182c88583b70bd60e1c00c8da102fe128c0b390052002153c78e40198c4a142c081899d2c7240043af863f234238947f44017803a09f41ad8a2d006e19b400b8019076e0e1c5718fab02de058c0bc8ec11e3a368401786e90e06229c40b83ff17e500be020848329a644fc3b2810301010066516835b008d005e01b866d09061994312802f145a007413e835b006600fc02383b70092368402793190ebe1d8441391a10f66005c78e839902ba3fa47608ffd06560a6400c8f0f1ffe126c43f9000802f120c98c87610f661d7c3c68a7d2d42005c800849b08863ffa027c04500823ffc760849b02ba40040968f1c809308242b085d100f206c2023c27d15c63fea01fc2090ac209f41c386eb076e1c0c7fd818b1b8e229c1f8813700d6010c07f9319102e245c3b183fb15162b844a681eb2e1e4132019c0370cda120c3328625145a09f41ad84a9094600fc1db8387006500fe7fd906920d601440e78313083a39ac41492a315ad00ce516827d06b6059c0198ae31e3900ce1ad80370cda128c516817309521994312802f04fa00fc4468797106200cc7ff8313200100ce446878f231e046c0268032807f3b447698407062500de516835b04fa2b8c8034033838604ea017ca2d06b600bc838906f01c219b2017ca2d003a1c1c4538817005e0fc41ff835b076e0e1c019866d212605dc0b5817f1daa3cec6e8888d01fe46c43d481c30b9e2b12019c4830e0e229c40b83ff1a6a07ac45187590f9622743ee86c10b9e142c197803726d600cc037894b2b5e23ea019c107006500de0838923124a00ce0198780805f28b413e835b11e20384802401d86b609f40a68ae511e2249c03b801d005e24b4733402f829a0d6c7fd83b7005e242c7334033a33a210c2d18530805f15dc80285c5070e120c312857310a2462c5b38d4110ce1f1c6b282b2803b053413e8ae506b623c403b89271412399a00ac73b0e5d003e0f896f4801727a4a0540078136027c75380cd125900060058001000e0a1481540078016120c0038ec7002a36c4020800f019e40ba005c00f205e002c815841f002a36c4081849309be307ca1f400b802a36c4000800b1f62109423c94f501e2140c28f90372066007481884970b8e00dc35f822d23ea406a00ec14f00010056000814b00020434815800f205e137c00a90310922281c6044015801605ec7d840018002002c7d8801502c230ea000c00b1f620054000810301510006007902f000240b446188310ed2002c7d88015000e3b1cac980a8800340b40179031002a002c7d8801d007e05846d8848f000e3b1c020800103fe08fc2a490330a8e1534007902f0846143403880990066040c01b902b010215943af8761104e1db48c79187008e055c9be802102323e0c3a1813d064e17bc1b58e5f0ea6224c7d794b10fda1fe448283931749011e816802f206200540058fb1003a00fc0b08db1091e001c7638041020602043af87610eda20642a49033006640ac00081ff047e33a40a980471cbe3ebc02f84f7229252c2023c00b1f6200540ff902d001e40bc0038ec7064e138c7c1924d232100fe816802f206200740058fb1002a003c817850d0b8a122c054803780163ec4007902f000e3b1c020810301ae02048158769108614c426e84e31f5e397a017c00b1f62059400a401d80163ec400a8165036a007401f8e5e803b001c0058fb1205a40c400e8db1091e3b1c02081b503963e0c08e8103272500760058fb102c20056816800b1f623c9400a801d0a9e05ec818401d802a3c94007902f205a0074461800b1f6205ec2459030803b001c763882d227e58ec81440159e4a40b4007902f000e3b1c6d88041002a30ec00e88c2802b36c400a8f25205a155c2a79033206230ec0058fb10baa08040038ec70082003c817902d0846143408180810ebe209c40c9187232200bc25e403380163ec4100800f205e1434b1c81030ebe267440c91391a5e00be352857f2ab240da00ac0151e4900764168831227e1da444595c4802b13740038ec70236003c817902d084601c40058fb10132000427184df1cbe40ac02f8faf279618540da8f8303de005408181091b62406c0bd82f3060640c480c8feb0a9e450c12292a8802b07bc0038ec7023640b40058fb1001e40bc00a878f23621e6c59c81950636) (q (ReplayFast.packedGroup 6 0x243c3c78835231e3c147cc81fd035a44d42bf90b309ce107c28784ba837b3b7485b8e7d1f8e07b42e48d3d0ab103f604780551dba45ac01280231c5205ec0a880fd08f10656047802503aa11e2001ce2922d6023c010802500aa000c76e90a71cfa06d40a881bd02f605841008f99216e3d140d68e9b0afe42cc27392c1215e121c2a792508007023c0128195000611e485741958a3e06520eac1b5011e45ac0118e2901fa065600190ae821720ac8d888f7216e05a40858f44800745ac853808f00aa3b747148e7d090a000a07ec0150a0603c48538e7d0a32148428f90b3217a42ec69e841f01fa3bb43b58803103212f43378d5705ba0ee484f81f9280606541c38d7b000106de0db941683a738a40ba8e7d275e333476e41d18cca2b7c33541cf97622b3c63d8b2c839b1cec209823b00ed072e12f805081932b7c01640c1956e02f662980bd17960da413591d900ee08343f987f522f2315442e88a710221824361870318b21bd49b888db17de03545cd40bd98a602f4acb8c58817b314c13580bd022e2e6c1b3807729c6519462a40bd817a045c5cd40bd80ee30443708c530e7a0d9c1358fc30182315c616869712c229748ed8e0f17de032458b409787aa3872049c3dd0e76195c1668dc5184e02bc1e782050de1016ea5880bd266a043c20a4015839a025c00a889d0e061b9c4ea904500ed00563ff8097039e00544da805b12f2024c24089d08127073c4da8015012e07340ea893d04c5005648d8093039600520e7c0770156166c4e3409793ae025c0e6934310f2227c0e7409783b227540e8889d0ffe073404b81e7274e074a0f3c1e70dc607644ea81d1113a1f740e680150126025c9a793a7125236f41eb927f13fa16842cf88d9027e26f20f3c1d913aa073404b93a71409077e1b8937904ba0f4c38d8dfb120d07762f886e30df603c435d829f1e6a321432e843083b3074444e89d710ee19e4351885500ed032e36d81a7019500560e681d9002a1bac3748962802b073400a870283b3073400a8999039e565438186e713a9016e6eb893e802b22743ff8999039a07640b881dd002a102c39d82df1b7a0f6c502894d1bae2614166805a83bb22740ee801590ee19e435180972a3e00544ea41dd93ae246c0e68171113a1f74049809705d60bb41a5825f11fe076e070805083b32664599889d03ab24fc3ff8dd712f1074e5b28dd7131907460e681cf82561c1a0e6c157039a233c2ce89c6839b277c70c80768397025c3ee934e839343fc1c780d510e907163028016837318cc24588e2836f486c18c41b380762694af841b18d1a492c34840eb81d63322073c22101cd06be10081da83572c4498241a984963e520d2c4ad170d065e0cb92c0833b35ec6c98310832f147c967865f1121065603791ce832748cca2241918c26460c6e0418daa3223020c5c0770476385a09ac6fb1abd04ae03b80ab0ac201dc0c5818d032216d449d8c570e0608bc44e917910ee064c095932912d2130405d8c53089a3b1428d9133252e5492095c93b0ac226dc618802d2baa1b8c12f91d906fe0d946168bcb09c20f6409a94c91d9e254c37e865d025615120c9c0e9003506460c681930b36062c03b8195186200b40c886e304be1ba45ab88ef0e062e4c44e917910ee47641bf8bc50d8e0f64550927e832b06340c9818b00ee065409c813f21b614fc7848d4907b22db44e58c51137d065603b85370315064e2cd818b00ee1bfc6328b89189a30d4374813f01d22afc5b28703163e05045fb418d831601dc37f818d17122d94b008c570b362c7c61a869f017613044b4418d831a5754acb907a83230eac622418d8c0a062c03b8739031a06442b394db0a6506465ad96011629063603b873903163daca3c843927561ba4627418b82ae062c5158a1c8317055c7a5818b02ae01dc2b3818d0b461674716896b185a03a48ff8a0320b6385462a418d94ba166c716896b14aa03a48ff8a0320b63854531418b82ae315c2ce8a64831318cc47180d90ad6212441388c30439061e19a8de683072aac1a5955082db23ac53b41658dea53020afc3df071505766cb8e5d2a6d05663f8889f1f020dfa017c02f1b15055e055807682ab15d4aae404989a201220a7cafb2531052e07e939e829301bc540411d8e8204720a2c5fd053904f637d8bba82631b8c534412d934a410a095c5fb096104a63908436824f2b4496b41258daa2542048c2c30121048e3698fd282431d042ae411d81b618c2017c65b1a6e3bac017918080e7010c0398b30822f236c03b410d8e6e1bcc1fe41058e06227445187dd01f71d6407bd0fd09e25502070c6b1002b1be400a40cf889238d2066c2ab0065032e75f861a81930324137834d05de032c0e38384819745e440881c50875032613787df0fc21fc440a81a50709031e2f9845f049a274c91c92171ef5030e7758a0a818310f41358a011f9502e68bc8fca815716e439c89072bfa4bd405582390b724da42d287390e66357c36a89e703fa3a8c378801b0b221abc9be84b70d46176405c85330cc603040be9624818331ac5d18bab051a19fc12d40b98e72494a05bc17b1bdd02ae2dc87390156529c2c840ab8b721ce4399851d01561af411c8227211d02ae2d285b90e724da435b801b1a5a0edc2ec857702f6306c3358ad8815331e41358ace814f) (ReplayFast.packedGroup 6 0x42f43288d550052004c23b84751bbe142c0bd90b7093240ec82990a7144e13540228d572d4e42ca0bdc6e30ac204ac25a86952cc6395c22881a7154e4462082c1050ab505d68538f9b215d056e2dd826082a336240ce414783161992088c7110e32362a060c111018104f6893811b82f23b7a088c18b0e6e1bcc03384830af2236c7b48083153226ec088811b11b62e6c5f7873711b615e404189bb00ce2adc62a8465051e0d3c80f411b80ce2da45618bfb174e31c4652834f051e00645918ea92046407c6398bd7090e235430b901c82231cdc2bc86f303164f7c5448ede81ff37cc3868df6818303045ae40a99b1a064a03cc73b1dea0542033c06700f202a403b80bd0e7203fc6088ef502163b9c12f85b50e0622748bc91d9149a168c5e3410b8e721b8c02780c9005a1b6c36985f51d8a55c477c40ff8e721a7461540a980f202f4299807718a614dc515409781ba037c11140938126144203cc079184a01dc39c8700807f00fc3ae8cc480ab01e403380bd18fa025c63c80a9180a2b3c1a78d4b2afa471c352886b102e1f343fa945b23c607ac02a40a980f202f405480978d3a1b8c79e83df24fe04fc63b4067817a01e404b810b0082309460280670222051c07f8c7d165a31ac352811b057204f20a3c1470cba156c72b89f318d64f440e786fb06e20eb493a893912e9051e2f9851528fd04465968c05069a1a8c07f81110f6245e43ee952328e60e141778bb1038e0974535413d98d631f42f6813d10ee19d425b8ec514b209740e7413d8f622cb208dd51f10fa1f8ca9641119ae23b14a3f40ffa3fe51fa033c079002d010604b8041017a042c03c806701fe2aac132856f02b223bc35187df17160ba415c813c81ff005c03380ff005a460408885b50f86131c5f44111805a097c3818e13113a1a8c3ee82e905723ba409e801a81ff47fc07f825f04ca013c0ad40ffa3fe137447787450e06384c07f889d0d462a7c5c287dd027a041615c916c81ff0414381814102b5010604b810b077202f45838afd02222c9c0338a75023647fc59486e728ee154c3ab889d1146229c59591790f96205c027945b04be07ac4778715070a0adc195804101fe0fd489e808082372c3c016859f04be1f0c59288ef1c261ce490e8aec8223025c03c81c4821701e405e8c11002e044408d802d009e019c8ff815b02162cac2a98b2882170994085814682b72b342a98aca823704445968bd9180a0d34a9183c118fa17cc56f947e8223097c0888b2d17b230148ec834d0fe60f043f0875901ee31f2088c25f02362bcc8ec87f5114e2bf403381110e05046e12f811b1772051c08286e917ad051e5dc834d00361bec26387c300ee3d6c381411b84be553c085d1d90fe61f841e082ef014627fc0858c0317ce1a549ac410ba3b245e440887f5114e10ec2e7810a8223131c3e14097817a01e404b8c1082171f0c38140978216025c0888147023616d43818063113a35248bc801104be47644778b7c828f025c08883d5028e3c24008825f02a223bc3ec415187aa271471e823505e20c245bb4147812e044408dc73b023635241cf9233248e232435181470ade2c942958b0e828f2abc563411b956e2c5c13288ef0d5104465998e610d46025c0888a950ade2bca088ce5500ee16d4381889d22f2476412f802d009e032494b8ec4812f27cc5968acf02223984351809712be2f62088cacf165a0d2c4f98bb1039e14e463580e120ee47fc63e8c3f17c202945ec8a6b1ca2009a085c10b165a2b3c63c834b10ce0ae46a087c72b5e0a1c0888bb10f6e55f463e86b11df61912088c86705724bec5ec8369180e083463e959518d5042e08587d50fdd042e5648b2704ca15bc47786a31cc22eba05ec079017a2d4a07ed07300ed02f604480770e722dc454380bd29b628da05ecb4b069e168403b87c30e721c0c453881707fe082492c408981d201da03ccb5d00da2adc03c955d017901b608b8aab00da14cc3798b8b0112308432d8f6900ed02265a9834f1d52006463d8bc118462c1c29d8e2c80db1bcc5ef93711225019eaa7954915f9015615991d904920cac1fa84170531012e02582e505ce33da025ccdb05c63372004d093055e411a001ce291cfa000c06d80df01ea044c08890710216022407e817502b6015400a8fc71e8a07a403690b70ba239f402581b500ce214c89a857f2166141427180090f4e1de41a391c8801320d43b684bb00124812025c1e91f3e012c95290a681fb000c044810b02223f1c08980f51c5239f476e80fd02a23b643b887ab02363d140c28ac50b8a45542be411b9cfa3b7476c87710f5605a485b85d11b2a07b485d92c3226a429c2488d68821742bc001850702223f1c089907101ea38a4044810b216e17442458aab0236056c7a2854f0aa207a40d0821882373f1c2e890711cfa3b7407e81511db21dc43d5834f042d042e001808902223f1c08990711c5205a47a281e901fa074c1fc909e81fb41c473e805585be0b9c72492152019000e00a8e291cfa023c92e916b00aa40348538edd000642ec07e90af0a26042c3b787a9028e42dc0b4817b1e8a439c7e381510236155c07c87771db2084c8d7907105be0fdc18d8358828f10742438147125e3d140b08fc681fb000c85d808f00aa00848b58e2901fa06548538edd216e39f40de81611e8a)))) (q (q (ReplayFast.packedGroup 6 0x196c37a8f68809f013c5fc955f00e1013e038801b009e097c5c088ef168d01c60388bf917e62e043758703113601dc0558b471d320d9c3a985e501fa2fd2038c0710c9a2fd2038cbf317022d1cab48a9a807700ec54d4049953608345f9862517f219aca3b889d22f20dfc12f8bfd1b02178c5fb86a5019a154a023cb4726162eda01dc5e5017221bcaaa86ee801340e401640078012012416f8007008e00b2003c6fd0012012416f80070dc617c41b886df03ba077c01d8d4d02ae43142a282d7026601c438d949280e31bf46d24049801601c403b804901563f12024c6fd00121b8c2f883710dbe0f6402490c5045e44145bb813080e3002c0048a2500ea1d2a023c6e30be21bf41b886df014a07749a281de8077460499b80472689002e004869d0dc601dc1eb927e8013001c00589e100161a6c2f8809d00fe22748bc807123b2097c310895b0012001c09f807708a635344cf86e30dfa00ec836885e80771bf436f82d911662a9c01d813311be2dd48998eb280e30274004800b027e01fc578807709ba2a440a08add176d011e2f886e3018e22ea005c00b013a01fc44e9179005a097c8ec8bc48017027403f889d22f200b412f91d9000e14a45df4009813a01fc44e9179001200b412f91d914962f12004c0070dfe002409590450ac5002604e8009000e1a6c12f80471a9a1a6c2f8825f0c42256c22986e300fe228c3ac8077001601c450b826514463fd4528834f1f921b02038c59d00ee1bf403f889d0ffe45e48ee81c3037e4d1c15c88b300762a9c2da8ab72096054c8f08bee808f097c37188f304ca247403b8ff501c5002e0ab96648013055c04e807f113a45e48ec9664800f002c00485f10192001c8ff809d008e0dc49c183af23024cdc2a28071079a068ca244071813a17c4064800723fe002402383af07b25122023c07f113a45e412f83af23b22eda005c00b0139002604e8009001701dc03f889d22f217c4064825f070a04dc1bf836523b2002c720897a8017197437e93830be2032413b807123fe1b8c5078aa702663a7471d4009801201dc8ff865d008d002604e812b07ee17c4064933727ce19748ff800b00fe22748bc825f06fe0dac1b284830dc61bf41c3835b00ee15dc87a9093018a43942c581d71bfa411c0048958818b139451e8aac814b1ac434a85f106e204949c1409d80ee02ac8228135013a1a6c1af84c116ea02c450e409d8156575203fc07f013a27b4383812b0d623a7c7468ecd01e61ce43bd409d8e061b9c3748c4a80ff1c0c37386e9189601fc38392ed0e0e04ac35885f90e061b9437f86952122158c486804f23fe19740a7824d02f501fe302870702561c0c37386e90dfe01fc5b5809d0e061ba4383812b0dce2dacaca89430dfe005c13889091d1a02ac2da80970b3a28d204ed595015a005a03fd5970e061ba455a407184f240fc0164041a8e62dea01bc25f02b21f7c0388041006e0272020c25f02b222242ad86a32a821b0403885f30d2a1b8c16f86fb266e00dc02086172ac2055c7ec40418be61a5484882a32cc61bfc30d866b0906055c8c081b1008214042ce805d134e3b840b6807f1429027612f82df0572485490b824d00ca02747308b331831027616f82e921fa05b40558f2f2ba501c62b781590d461f7c082406b98f62b0200ac0152d3d01a600a919c805300541d0400f802a46f2005d3f91aaa14748c084d4800f19748ff85f10dc61bf40388029028a578c034800b0222376c94c87db2b121124513800712ee269c09480c52bae2c82005c5f10cba00a4af1801300d242bc0a2800b001e12ba034c0290cba033c6c04029802a002c32e85f10dc61bf4312838708ea192c00083a900de00a434a96631b0201a40a78b5513d248546ef806b139e416408185890b1e0c946b290bb23723e62014c65d23fe4fe485984830c0a00a424c84a1214e377c20f84df020650fa014c65d00e2002c8ff93f921661bf42f886e30c960ea48958029141e026c6a989c0805300a432e8625093a377c241800b0c9600041c3807102060a548068619216e44ac04e90712b3e05347999056813b1bf41ad8ea701963b82014c65d225601c48ff93f9216617c481d861b214e1c8426f89c115662c4c1a590711c3a0d6a005c0710cba17c437e86511aaa00a414f809d08ea17c432e865123fe1b8c34a96631cae01a40058a9d2231027632e84750be219448ff93f9014a126424e809c814b197485991ff0be240ec30d90a7144e1c6426f8d570e22310a04ec5f10cba1944371912b096a1144506800b12ee04bc7484071830a064c2f880c90cba0514af190af019e183c007c65d0026377c30c800f216614746b9400f8206141c32e8071090618948c38423105220b441588350eda44fc0528371034e3df404e9059213e003c7cc40a58cba17c437186fd270606544bb8fd9013615fc73e84bb054202940a54195870e046409781331e8a46947cc40cf8cba17c4af180131bbe0a7c0a291ff09061b8c37e86952cc6414c3598069019e069c0058977154e04ccac784d303623e6476e89cf242e0b7c6ea8e7c832719740c286a323fe11dc23a864b0002064c7f9812a8327120c3028387216e12642509053214e377c26a80452166107c26f87070882228c41188250eb2462c3b48f650d8106162f880c90cba47fc24186050dfa) (q (ReplayFast.packedGroup 6 0xdc77a80ab0de63cf201bc07701561bcc37d86f9006e31aca5a8b67174a319c49a8ac0806f01dc055803718621bec00386e500761c1444e8037003601dc39c80ab0df21b2c08f804702be14cc0278d412ba9013e0688b1c80771bec003801b00ee1ce4365803b023e057c02390db2c0214fa023c03700ee1ce437d80070036047c365815f01561b9424180670e0622748bc859b2baa55ac783403b806e01dc0558c30806f001c37d801b00ee1ce436986cb12fa098c74580370ac204e47c692591f7a06ec11786f101e64e5c1638060806f1bec003826300362d845cf80490dca1c149de9087113a229c3ff881700762f3c01b8ae2807738341f1802b14c211a458d4035806a025201bc6d7124100d60ab967b07aa387411b822d047650240c58037000e1cec01d86d70df24b4473f8c6b232606b407980350ce20b5c0e6817d02f2011c30984b318522aac25c90671721011e37c840b028d00eeb3d83d50e764fa43978f67035d00de0708037031600ec02380070e76343c053827d00bd011e0c580370cc900ee0c580370cca00dc39d803b0e6605e40be9021032214ca01dc403075e089411b818d0de100de03b86950dc6001c0558eb7006e055452c4037845208f48479663121202ac34a873b08161cbc3998a6f0246011c01b401d8d6a13347f8801c800f013c2058157009e001c6a4805d00a6018c01d8bfc80a7013c02985f100f23954730805b00e101e60278157000e3524031407180a601c202ec04f000e1a6c06386e302ae286413d845300ba1402029c04f000e35240ab86ff01c2014c03f8e61113a1adc830917904be4f0c770836506fe2872029c053000e013c6a48773018e055c39d80a915dd014e02781db009e17cc03c4007818e013c37181570e7600b40298007018a1a542f9901111a60bec89b82db1dd1031603b815700a6031406f80ef074638ea03cc0c70dc6055c03c40c5809e01dc0298007005a031c37181570e761cbc06585f100f1001e027807702ae39547308007018a032e5368e3d1c7503160298157018e013c371802d14320b6c0624079a66e28640cc898680a71cec063804f005a01e402980270a2e4fa40ab839f229a0d72029c04f018e1cec39793e90dc60f540ab812700a6404a03cc0c70e761cbc9f4804f0dc60f540ab8079024e404c34a898e818f033406380ca819b033402780c7005a01dc37c86e302ae0f744e2927f00f23b3c6d493f126f638f2066c077018e08d4065c1571c75032611e84fd0d0a4d9a063c04f1a92055c37d8062818b460477440b98e761bc40dd85c280eb1cc4291872e809f01dc02783dd0e7625b411a8075018a36d42dd80b8818b08d445e40758dfe013c10780c7018a0f740ab873b0e5e1ccc71e88550dae440c2dd866501d214cc23f807506624b4431184f7012101d671e807506b9031e39d923301cd031639d823507ba36bc4b68db50b7603cc03ac0b10241013e044804e80e3055c076405b94da2402027c157009e3984038404f80ea4ed4027807523fa14cc04e817d02f235aa027c73b02ae013c1ed8daf00ea016c35e8e5500e1016e02d804f0d6a03143a780c727a6270a063c04f07b6231a062c6b5009e1a6402d873b07b60d7c05cc9c30829016e03a91fd0a661bfc06d93b5117a15f4510404f80ea016c0b889a30e0622748bc81571492013c0b88ae328e5029621584fe80b7395403a91fd0e76083c05c8025014a10b4945805b09f502960528532817314cc8fe80751caa11ec052c3af013b000c56c407582ae01dc04e80751f525654052872101722dd410784c1021e240205cc0a50e420274018801f0136028414184fd0e9d029604e807500ee02947538900814b387403a409d80ee27b483b815700e20f6c746811d01e6260418293e480eb055c038c17112d5013e5b7859d1475011e6c2866b0df2291a01dc6ff000e074201bc02523023bacaf640338076013c5fc803700662fd4023800b17e5011e5a3804f254e2fe201bc047006e2fcc57c803b15360d6caa9826904fa0ecc7fd4047806e2fcc57c8bf92c022d1a01bc03317ea00ec01b800717f100de01d803317ea196c1ad8af92aa60ecc838403380e201d457c8033168e1a8c0238bf30d4a2fdc2ad85f30d2a00ec37d86e3133600dc016868912e2256c36f807714061ce4a03953d05b501d60198b470d4a2fdc0238bf30c4a00ec49e8bb7009e2fe403f889d22f2072c8ec4071809e2fe2019c04f17f21b9c0278bf900661b1c2f68bf7007601fc44e9179168e011c5f98625281a0142027c117007500ce0198e1300ea00ec03f889d22f22d1c54d82ab23b22edc49e83d7185e2fda023c03b070e17945a3804717f201fc37394a124d258044518759009e00cc360810916620c7c3c9404f968e00ec0238bf92c022be403f889b0dce17943528bf7127a2edc47c807701563a62023d5550076189454d815d008e043457c403b80922fe40278bf300e22fd45c0803b168d013e0278bdd013a14a45f2409d80e22fd404e8af917022a6c63d8b46813b04fc528869b00922fe4370807117ea013c5ee8b810e6e1bcc03b8a9b137602ac93f828f17de0f5c4e68bed176e3f8c232818f1f0901265c08b4706ce013c0388bf50dfe012203ad55315f101c603880fd17f101c603b807115362fcc8228bf7168e55f45c0407180ee) (ReplayFast.packedGroup 6 0x120c36686cb0e3e1c5c0138d1d00560b7c01689c300a208943128655182635ec01c824119f21cc42e08d13040a136c6678d21057a1f5c8c3402d8d961c5c03a401b89061c7c38b871d008e006c1c3802b1a1e016c016817f02fa05dc0b58c9d19ae03ac045405b8d9a1c7402d401b808e1b3438e807701d2006c02dd5cb06c101567088076809f000c0248717009e009c1aa805501e601dc112925880ab1b2c04c40539992333c67991fb065658ba028c6cb0e2e29b4397404f86ae009a024c041008f426403b4041948a47e43658717293a03ca01fc6cd0e3a2cba017c6cf099e1642016c12b1a49009e37186e11801006664e800f2cb64a342498d16801f006460b8027001e00b40178532806f04dc01f4019801e00b400c8533081643741ee8aab160a00dc63d80410762582c03b40198032055c01687370a663bd47164019960a00645a840379462160c2ce80ab0179006600c8533005a1cdc55586e1001e1c8c01b8047176a50141ec8a4f0b4216741c0806c808f003c60395ad17c61fcc2f987e10eb245b4ade9536806f00b455586f7008e221c01b917906ca53e2023c02d0e6e584ca9b403784ca0d2444487c9006d0066007802d0dc22aac00c8ae7166a2dfc299873704ca1c8c02083d916f2301cad68b8f0fe61f8407d4041947e02ac70440199556003c01686e10de614cc39b87230306010463d891515ee00647548b0b071222dc1158a1e808300b4370800f0e6e1c8c29986f3126e2d1400c8ea916ca2cec1ec88b7146208ac2ce8066806f00b415982870735009e08b802c801f2d44020802d0e4214cc34d871913b21a5401b86ff116e003c0558e2f00a9003e6058027001e2ef2020c5330d361c8438c89d916063c342cf80ab161100ee30292b8806f062c016c003183500ae1d78d0e801f301c555400787b2026c05780b50bee067c0cd807c800701dc00185370006003c1ef93d7000e00ac09587391dea1bfc0048533045e00dc336802d1ed6115401d8b751c6e05dc0b98dc080771ce477a853314520242016c3df27ae08bc39c8ef50a660024692880702ee05fc22a8e37193a345c5ba848914523472003c0070006003c39c802d02be411477a86ff0a6e198cb46403787be4f5c24187391dea002401b8d0f1ed6115401d837100ea10c47ab403b8e7208bc746848307be02ac04b93f116ea28a47148174806f1ce477a866c805724f474680ab012e2422007c047009e00dc302803b000e0124016866f000606d439c80ab0b8a0024381802b113a226c4538f430082097c3ff87f7102e2ba408581c901aa003a027c03b0dd21bac5cc4047807600b40018047006f00ec39c80070012012402786e9006e3d1c58d4037807602ac1318703006e2272027cb1516b6580462440478dc61a54206403b80121ce439786a300fe228c3ac80070d8200ecaa58032807701fc39c8007001200ea020c73900122bc401dcf43006500deaea8c311a821d2a001c0090e7200dc00380030e5e1a8c03f88a30eb202ac019803b0b3a550458b403baa82288a005cfc5143a280c60a896a800702ac71d80030d3200dc05586ff001225f448480dd0166140427e842700761b8c00585f320c2256c12b8b550dbe04bc1d6403b800625f434c80371212037405984fd0a02109c07a893d0e7202ac0048fe3070e0b7c2e286ff0e5e4114b48803b0bc23844335853308b652cc6f1809d004600f402c924902d6034c5a78efd1f3e396c731948f1a8900ee01b800312fa08e44844003825602ac01b86ff0006002c71d803b0cd61a7439c835f01860dd40a98eb8807702ac773810a800702ac71d80370e721bfc34f835f0076000c70880f10aee199470f8dcb216d000e01b869f06be00ec74687390dfe002451485330006011c2dd80410bbe05f405b40478d3e1ce405586bd01e6382c3964003806e1a7c1af803b0dfe198c2998739001228a400380ab0e62503c26086a30676010496e86d1061a011c0018dee808f05fc165905a8083198c0c885e102f24dfa01dc9ed0d3e02ac5ba80b30efd00de01b811f015625aa01bc0ab1e9200b4822805104be02ac4778a1c805b001c00d40098de61bec37c803b001231ac5b38ba500d62c82004c077006e02ac37d86cb000e006c34a8009005a103471d402d806e0024016825f0df6001c00d803b00921b94015c703113a228c3ee91790eb200aa004c03b000e01dc01b86fb0092006c39c86f90dca1b2c381889d11461f748bc87590012363c0e5802b808e4764020400f8e06226c3fb889d22f2003c56d90db15e2253c4e4838f009a1ed2007c703114e205c44d8847113a1ffc015843b13962cf45e58bc9177e14bc843826d0a6a1194977855e801301dc01b80070dca1b4c37c8f0900761bec024801b0e7202ac36a83e1009e097c0858dab1e922874716800918aa1674531400984be1a2434a80090e06229c40b889b0fee228c3ac889d22f20d9c4f8894f009a3f1409b844b2cc6542421d954103d60fa410486a30d5614bc2f093971cae0b4c007812d078e13cc08c878702d228e409d404f8e06227445187dd0eb2011c4778f48808f03dc56d403b80ee00dc39c80ab0df61be437986e505be3bd401d800700360124337905d00a20edc000825f0e0622748bc8e3b1e123b9c17b83010cd641646cc908d28e62a0a01dc0770e72))) (q (ReplayFast.packedGroup 6 0x90401183150842364431280870ebe4684149802e80571b8c37084830cda3de2014c00d0e3a006c38f86e3003209f47378241062a1b8401380170c4a007c64686bf0526327464f87c50cda18dc41884830059009e00680170c4a007c00d86e30e3e1b8438e802704fa0c540148039191a324c647806f193a19b401e802b087204242308507062612b4415816b02fa4cf464381e9191100f62418c9d0dc6108464a963d094a5904b4c8c971936326426e91872d3620ac643883f02c627ec64440398e3a006c38f86e304fa39bc0118315084236443708103055e33cc336802f890633cc312802f19d658e43af8827062633b431b86bf19e900be37192212c825a646768cef017648ec0a18831005e32d2014c00d0e3a006c38f86e3003e009c13e8e6f0482008c18a84211b22005c31286e1192233dc67381031a0e19b4241802919fe49ccb2096991a0602ec91d8143106232dc017c7692b2500a6312801b008a00a46808507133900a624183250dc609f416f8625003618dc684850b01021d7c3e791a1029248246b283ef19f9003600d86e3005209f4126921705be4c7c032800d192232ac01c8cfe801b0034014824d263e0194371827d05be485c00f802f055e32a4675803989d6124c9ed402f8052485c126931f00ca00f4371827d05be005c370802e8057325c35f8637193d00360149217049a4c7c032803d0dc609f416f8017003e1b84006802b005f320c64a86bf260a13ac64e8c9f161a18dc64b402b8c4a1afc0158d1719d634641bb86371a2900ae31280850ebe1d84413876d06264c146578cb10c6e32b2006c01b192232ac67f800d010900a600d80191a0e006c00c8cdd003e339c64881030dc2009c00b86250dc619b424192ff052a1d7c8d094250e9a2b0200cc6e1003e009c00b862500361b8c38f871d005200ac64686bf2c8e327464f87c50cda006431b883109060c64016cc97230e0c4cb52402b802e1b8400f80270052189400d86e30e3e1c74081802b0d7e33cc67a866d003218dc241831919da4bfc3af882724760c4c677964119d500ae00b86e1003e009c01480430c4a1b8cb2387bd23421db43af95b5090600fc336802b010a58dc68b40298c4a007c6458cd906ee1afc66f8ce30c6e3392013c0270052322c1578cd880530ac410540278036324466e82ad19cd006600b86250dc61b843368483003e006c00c8c9119ba339c081829525fe2b94375875f1c264684a1240198c4a1afc0238c8b19b233941bb863719bd005e00f801b0dc61b843328c9d1a0e33cc15786bf1a52006424180171ae234840138ce300e60e1c044968c804f1b8c13e921705be32bc883920d0541005e37086e30cca006c68382af063e040c67c8029048e005c12f800318d62b549ba886b0fea009c1c396f2804f1b84546801b1a0e5a341fb91d90fa1005e014801b1a0e1b8c38f86e10e3a338c188876715ca01cc00b838702e1007e00d86e30e3e1b8438e8287004e19949e88c9d1a0e00a400f8ce306220ac45728a7b14f21afc339401f80361b8c38f871d0496007a014c6e305be09f400d8d0719c60b8467c4027805200bc01c802d004e00a201fc6e30dc2120c336965a804f00fc31c8003004d00fe371827d0d7e339415894bd150500e6014863f0c961afc694402d805200b4017cc9d0c721afc64f402d805200b468e86390d7e347a016c0290c4a006c38f871d007e18e4b2d800f095e00bc18c8ce32c82010c01680391a4100fe16f80290c4a1b8c36686cb0dc2193c3368483007e010468c8045062620a4418876d0ed24c140168cb103523392020c6bf005100fe00d871f0e3a00bc18c96410d7e33946918043005a00e692a923a8053189400d871f0e3a341c648863f0c72040c6808d09091a00fc0208cab00920c446bd8cfb073233f4660832f03ea00a43a8803919fd012600d8d070c7e340401f8cdd008f1b8c370800315c9010600d8d07007e3374246800f0dc61c7c38b86e10e3a028c18c801715ca004426e8501094a4f6c025833700ee032420a403f80361b8c370802f2d4606a413e8cff007a32ac16f81aa80735904681402f80ca5a8a016c2b1042100ae671801b1a0e1b8c38f86e10e3a0c64657801715ca083c26e8ec2803f39bc13e401b80361b8c370866d003600bc0158bad005a007a015c02d00361b343658039005653dc64e8025224500e6017802d00361b8c37093b50cd2007e68e8c9d1c524a0400f402f805a006c00786e30dc200bc3348c9d022650740478d17004a11f468e84871a4a00c60bf8d0e805f00ac016801b0d9a1b2c32894ad193a044c047802500ad00b600d802f226a1c74018802d1ff100c6015801b005e44d403d800f0dc61b8422a8dc10afa171469080d71a2d00be00d86e30dc200bc3368d1c805f006c246800e805b58dc27c402b8036596200fc00f0dc61c7464e84851a2e115452189e500b23e5a00dc01b003e027c018809b1eb23a9a00dc01b00a900566638cd519e2344468d8cbb071a041c19585070029006e024801b0dc61b343658333066a051c3a38f3300ed00760b084a30956330c685969b1a19006e023802d0082006c02786cd0d961c5c38e8027005600e4077803f005e03a405c801c8073009c366871d2b96270c0f283f70d961c5caf487311a260a9c102820700a500b6020801b009e) (q (ReplayFast.packedGroup 6 0x1d2002c007000a0bd400fc3d9004100160038023116a00941ec801f058a00043378005077e095410080df25f9001645a83d901761a7c1648dbf1c7e3b3c1e489af00120012012c69f05920b146df83d900c20f3471f88ad06f20a5c12a80248047001c16282b91b7e0004026801300060f64011802700c20f3436e83650dae00b4033872f00c6019425b871901e64cfc0578879063207843f8837c804f01bc39c80468047001c15c8013000600042f3804d0d4619dc43c802300c2166c02788710095008e0118013000600042f3800705721a8c33b88790fe201341ec83cd06ca006c17f930c80470f6439c8729002a0f3436e80470059005639c804700c1001e1ec83cf00c2001c75a8050800f0f641e780610026000c000804d000e1a7c2cd804f2afa00fa003c3d900520f2c36b86dd079e01840cd80570026001c1db926f17fe21cc8fa80271fee0e440c0400781e20cd497e87348003004c16f83d9036a00bc34c80ad002a24f4166800702a219949e99229012647e41db800120b239f4192824723e2377c011808d00b50096012802d00be06ca009c3d900261a74014813f008d004e026853b005e04fc1ec806128522764009806300ca1ca43938dbf079e0f3415c82c50dba0d9436d80f300ce02bc25b93f913ee0784b0d8525026e015412f83830bda507a009c06107b2004c012802d01421b64219869d03662d5431786208027018400940518b360142037c0090e5d01b63a080090b7636e4079406b8b7a01aa01ec0450086099401e40478b32166c023406b8012357a007c527001d004e2ca801280cf165c00940658b82004a031c5bf002501860d1801280bf1504009405787b2015a02ed1150cf9016e6df8418809b0f5c0268059803e01da026c04d0b36055c009405380ee02ac029405786f20f42008c0030022216a001c00318cd01560018c6a80a7000c79e4051800630da027c003172d01360018b588097000c61e404980062faa023c003188101160018b668087000c590404180062f5201fc003156500f60018ac08077000c4ed403780060394a788c66806302ac01493f101621a82017c00318d900b62c98012804b55b400940239c524a040db4021805201da00fc69f005100661ee802c802f0d1c0fd401184be004400f4015800e1faa005c5791dbe379c0128d6d002a062c00589571c32449c0078e4b14260d6c00c80170de605e411c81b908c600840114025802a002c4ab8e4b1c321cf40b284a90032005c89380ab2902058c4dd818b06b6416c06c8f4a804729cc72c84971a6500660058e4b0c821094017947a8017392c0c58015015600643308e191bce1a8c0054019827a392c0118aa91bcd005e7259127002a09f430b80250236008a00ac0170af200547258025084200bc00c947a805f1cf40cb40258e7a020c0aa8a98802f15e400b8023002a01942bc8e4b0c2e0a0405586f3006d008e6f484ad001d005e2bc813c802b15e400a8017022a3b7a00bc015030e062c1b040158de600541878017004215e4a574021815616f40ad40178e7a15e44668f75002b15e470c80ab0de652bc2de85bb007603741308e4b224e1cf437f85c511b600f45758031001e19840b280150e42005c6e594150936119c0b1818920b5005e39e81651c96198489380170e7a0594a4081791109005e2dd86f30e7a350c05f80251de6069200ac02f1d7a02fc0118021004a00541bd8545002d00f61eb8f66807723b476f4031890638a446d94af0b7616f48938e4b05be02ac379873d1fc62bac018803d282a17840dc8b95175205bc0b188ed063600ec24b8aff0026122c2c28df08077090c03784831b9e087c026803f020248943af876123421e8cb23803b04e900fe07f8df91af2361c211850d0a5e101201ec8db0de6120ca5785bb006238a46f440398156004a002c005014900de0028a188063001455c402f800a0e2a016c005247900ae0028e688053001493f4027800a3d3200ec0051ed5006e0028722802f001436f401580460094301401380ee03040018c58801b00dc2274005802e00140138561002a003437186cd0d961c5c370801d02f2178400d84a30cca1964b278013197d005e002800d02c2005c03b401b802a006c69486bf1a0d009e0138d25004e00c40064027801a1b8c3708027095619b2013c0150036349c35f8d04802b003400e801502e6059c0bc80130d961b441d68026802b0074006817f000a000c00686e30dc200542518ce3003f2dcc5b340158052000c00f8137000a0074006801b0dc61c7c370871d19c234942518ae5062205e40b3833919aa331c0f480150c723a22014c01d001a1c5c6e5964f02ce32fa00fc01d005200340bf801e8053158400e800d0e2e05cc6598dcb2c9d0016006801b0e3e1c740148755000900a6b2a800c800b0034714800d003a05cc01480030e3e1b840f1802b000a011c6688ca70382299a002c01b196632dc173800480571b845904029803a05e40064027801a00740b3817f00361c7c38b86e1082a493a00fc1731975007603b801d0dc61b8430f401d801a1c5c68784ab003a178200cc5212559005e38b9258801b007c00d86e30dc2005c312800d004e00646488cf719ce040c8df91a10ebe021c241866d1a0d0066013800d002e007c00c8029020600ac007871d00361c7c371827d1cde) (ReplayFast.packedGroup 3 0x1001601da000c053000e000c0008077045a36d40358004800f014c00180010082011400391d922f220443f987e1036a01dc2e28739045e496401d8033003a005c021834d08760bbc1fd80f907ce003c034400784be00cc006803c8003000400f40058e7200746a4801907ba25b4018806c800701dc028803880031c640008697006d00061ec80050002001ca49801500350006003800507b2524c03086fb06e2017400980030002179c38c8aa10e5e21dc35188870b360124aa1803e800f0f6402c4005800a1cec0158035000236fc00980071386066c6cf806f0d460ae400840078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41652 : (runProg 6 (evenMask 217) (s41652,get4 s41652 0) p41652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h42 h46 h52 h56 h64 h76 h84 h90 h95 h104 h106 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7515,(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z4674,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z5625,Z1643,Z1643⟩,⟨(R u121 Z2551 121),Z6884,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z163 u12 12),Z3823,Z7706,(R Z163 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2755,(R (R Z7007 u52 52) u95 95),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),(R Z4168 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨(R (R Z1976 u104 104) u110 110),Z6506,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7177,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4396,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5433 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),(R Z6769 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3390,Z7320,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3637,Z7582,(R u65 Z21 65)⟩,⟨Z787,Z4926,Z787,Z787⟩,⟨(R u1 Z1668 1),Z5682,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,Z6901,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R (R Z7740 u28 28) u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R Z5120 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z6030,Z1853,Z1853⟩,⟨(R Z2821 u120 120),Z7055,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4226,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R (R Z5275 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z6666 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7213 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z632,Z4443,Z632,Z632⟩,⟨Z1387,(R (R Z5468 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6795,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3447,Z7377,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,Z7614,(R u1 Z37 1)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1735,Z5736,Z1735,Z1735⟩,⟨Z2651,Z6933,Z2651,Z2651⟩⟩,⟨⟨Z296,(R Z4052 u84 84),(R Z7772 u95 95),Z296⟩,⟨Z1049,(R (R (R Z5155 u42 42) u84 84) u106 106),Z1049,Z1049⟩,⟨Z1898,Z6190,Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7084,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4278 u90 90) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1183,(R Z5333 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z6727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),(R Z7250 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5524,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),(R Z6819 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3503,Z7443,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7672,(R u65 Z69 65)⟩,⟨Z871,(R (R Z5015 u42 42) u106 106),Z871,Z871⟩,⟨Z1765,(R (R Z5772 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2706,Z6964,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4128 u84 84) u90 90),Z7802,(R u71 Z324 71)⟩,⟨Z1077,(R Z5202 u90 90),Z1077,Z1077⟩,⟨(R u46 (R u40 Z1926 40) 46),Z6386,(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7141 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4334 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5376 u42 42) u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,(R Z6746 u52 52),Z2242,Z2242⟩,⟨Z3352,(R Z7281 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4584 u42 42) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1547 u90 90),Z5591,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6847 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3531,Z7485,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7524 u28 28),(R u1 Z7 1)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨Z1650,(R (R Z5653 u42 42) u106 106),Z1650,Z1650⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6888,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z178 76),Z3828,Z7714,(R u76 Z178 76)⟩,⟨Z919,(R (R Z5081 u84 84) u90 90),Z919,Z919⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨Z2764,Z7018,Z2764,Z2764⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4182 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6530,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3102,(R Z7186 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z597 76),Z4402,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1352,(R (R Z5444 u42 42) u106 106),Z1352,Z1352⟩,⟨Z2332,Z6779,Z2332,Z2332⟩,⟨Z3417,(R Z7334 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7588 u28 28) u95 95),(R u65 Z25 65)⟩,⟨Z794,Z4932,Z794,Z794⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6910,Z2632,Z2632⟩⟩,⟨⟨Z269,Z3866,(R Z7747 u28 28),Z269⟩,⟨Z969,(R Z5125 u84 84),Z969,Z969⟩,⟨Z1860,Z6050,Z1860,Z1860⟩,⟨(R u56 Z2829 56),Z7061,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5287,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6710 u52 52),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u127 Z3245 127),Z7227,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z644,(R Z4478 u107 107),Z644,Z644⟩,⟨Z1391,(R Z5474 u107 107),Z1391,Z1391⟩,⟨Z2402,Z6800,Z2402,Z2402⟩,⟨Z3471,Z7399,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7632 u52 52),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4960,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1741,Z1741⟩,⟨Z2657,(R Z6937 u95 95),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z4068,(R (R Z7780 u52 52) u95 95),(R u7 Z305 7)⟩,⟨Z1054,(R Z5166 u84 84),Z1054,Z1054⟩,⟨Z1903,(R Z6226 u52 52),Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7100,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4286 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1193,(R (R Z5343 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2194,Z6732,Z2194,Z2194⟩,⟨Z3321,(R Z7257 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z679,(R (R Z4560 u42 42) u106 106),Z679,Z679⟩,⟨Z1490,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1490,Z1490⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,⟨Z3510,(R Z7453 u95 95),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7689 u28 28),Z88⟩,⟨Z877,(R Z5021 u107 107),Z877,Z877⟩,⟨Z1782,(R (R Z5779 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2716 u84 84),(R Z6980 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4136 u84 84),(R Z7821 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5212 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 (R u40 Z1935 40) 46),(R Z6410 u28 28),(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,⟨(R u57 Z3021 57),Z7148,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4342,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1242 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6750,Z2259,Z2259⟩,⟨Z3359,(R Z7292 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4598 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5601,Z1558,Z1558⟩,⟨(R u57 Z2515 57),Z6856,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3548,Z7490,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7548,(R u1 Z13 1)⟩,⟨Z778,(R (R Z4905 u84 84) u90 90),Z778,Z778⟩,⟨(R Z1654 u95 95),(R (R Z5664 u42 42) u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2596,(R Z6892 u95 95),Z2596,Z2596⟩⟩,⟨⟨Z194,Z3833,(R Z7721 u52 52),Z194⟩,⟨Z938,(R (R (R Z5105 u42 42) u84 84) u106 106),Z938,Z938⟩,⟨(R u40 Z1829 40),Z5986,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2770 u125 125),(R Z7034 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4200,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1124,Z5261,Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z6586 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3119,(R Z7193 u95 95),Z3119,Z3119⟩⟩,⟨⟨Z615,Z4422,Z615,Z615⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6784 u95 95),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,Z7345,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨Z798,(R Z4940 u90 90),Z798,Z798⟩,⟨(R u65 Z1701 65),(R (R Z5711 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6919,Z2642,Z2642⟩⟩,⟨⟨Z288,Z3899,(R Z7753 u28 28),Z288⟩,⟨Z982,(R Z5144 u84 84),Z982,Z982⟩,⟨Z1868,Z6098,Z1868,Z1868⟩,⟨(R u127 Z2862 127),Z7069,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4258 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2052 40),Z6716,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),(R Z7238 u28 28),(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨Z650,Z4506,Z650,Z650⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨Z2423,(R Z6808 u28 28),Z2423,Z2423⟩,⟨Z3488,(R Z7413 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3730,Z7639,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R (R Z4981 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R (R Z5761 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2661,Z6945,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4084 u42 42) u106 106),(R (R Z7792 u52 52) u95 95),(R u7 Z315 7)⟩,⟨Z1064,(R Z5172 u84 84),Z1064,Z1064⟩,⟨Z1914,Z6294,Z1914,Z1914⟩,⟨(R u121 Z2953 121),Z7120,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z4294 u90 90),Z519,Z519⟩,⟨(R u56 Z1202 56),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,⟨Z3326,(R Z7264 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z686,(R (R Z4567 u42 42) u106 106),Z686,Z686⟩,⟨(R Z1498 u125 125),(R (R Z5546 u42 42) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u40 Z2472 40),(R Z6837 u52 52),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z883,(R Z5062 u84 84),Z883,Z883⟩,⟨Z1791,(R Z5791 u107 107),Z1791,Z1791⟩,⟨Z2735,Z6985,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4150 u42 42) u84 84) u106 106),Z7831,(R u71 Z332 71)⟩,⟨Z1103,(R (R Z5225 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1956,Z6434,Z1956,Z1956⟩,⟨(R u57 Z3034 57),Z7155,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4350,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1274 121),(R Z5395 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2267 u12 12),(R Z6754 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3376,Z7296,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4634,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R (R Z5610 u42 42) u106 106),Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z6863,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7497,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z782,(R Z4915 u84 84),Z782,Z782⟩,⟨Z1658,(R (R Z5668 u42 42) u106 106),Z1658,Z1658⟩,⟨Z2605,Z6897,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R Z7732 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z5109 u84 84),Z943,Z943⟩,⟨Z1846,Z6006,Z1846,Z1846⟩,⟨(R u126 Z2807 126),(R Z7044 u95 95),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,(R (R Z4214 u42 42) u106 106),Z387,Z387⟩,⟨Z1128,(R (R Z5270 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u71 Z2016 71),Z6626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z7202,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,(R (R Z4431 u42 42) u106 106),Z625,Z625⟩,⟨Z1375,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6789,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R (R Z7360 u28 28) u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R Z7598 u95 95),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),(R Z4945 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,(R Z5717 u107 107),Z1712,Z1712⟩,⟨Z2646,(R Z6923 u95 95),Z2646,Z2646⟩⟩,⟨⟨Z292,Z3927,(R Z7765 u28 28),Z292⟩,⟨Z1023,(R (R (R Z5150 u42 42) u84 84) u106 106),Z1023,Z1023⟩,⟨Z1879,Z6142,Z1879,Z1879⟩,⟨(R u127 Z2868 127),Z7074,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z446,(R Z4272 u90 90),Z446,Z446⟩,⟨(R u71 Z1171 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6720,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7244,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z654,Z4522,Z654,Z654⟩,⟨Z1447,Z5513,Z1447,Z1447⟩,⟨(R u127 Z2430 127),Z6812,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3495,Z7436,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R (R Z7650 u28 28) u52 52),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5766 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2665,Z6955,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z4107,Z7797,(R u71 Z319 71)⟩,⟨Z1073,(R Z5195 u90 90),Z1073,Z1073⟩,⟨Z1922,Z6350,Z1922,Z1922⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4322,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1229 u84 84),(R Z5371 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2209,Z6741,Z2209,Z2209⟩,⟨Z3335,Z7272,Z3335,Z3335⟩⟩,⟨⟨Z695,(R (R Z4576 u42 42) u106 106),Z695,Z695⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6842 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3525,Z7470,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R Z7701 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨(R Z1813 u107 107),Z5826,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6994 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4162 u84 84),(R Z7851 u52 52),(R u7 Z336 7)⟩,⟨Z1108,(R (R Z5237 u42 42) u106 106),Z1108,Z1108⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6486 u52 52),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7169,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4383 u42 42) u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1280 121),Z5419,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2287 76),Z6760,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,Z7306,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4657,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R (R Z5615 u42 42) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6870,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,(R Z7510 u52 52),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,Z7516,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4678,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z5628,Z1644,Z1644⟩,⟨Z2556,Z6885,Z2556,Z2556⟩⟩,⟨⟨Z164,Z3824,Z7708,Z164⟩,⟨(R Z915 u90 90),(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨Z2757,Z7009,Z2757,Z2757⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4172 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1977,Z6510,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7179 u95 95),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4398,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5434 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2302 46),Z6772,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3639,Z7584,(R u65 Z22 65)⟩,⟨Z788,(R (R Z4927 u42 42) u106 106),Z788,Z788⟩,⟨(R u1 Z1672 1),Z5683,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,Z6902,Z2612,Z2612⟩⟩,⟨⟨Z247,Z3862,(R Z7741 u28 28),Z247⟩,⟨(R Z966 u84 84),(R Z5121 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,Z6038,Z1854,Z1854⟩,⟨Z2825,Z7056,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4229,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5277 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7216,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z635,Z4450,Z635,Z635⟩,⟨(R Z1388 u95 95),(R (R Z5469 u42 42) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6796 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3465,(R Z7381 u52 52),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7616 u52 52),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R Z4956 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5748,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2652,Z6934,Z2652,Z2652⟩⟩,⟨⟨Z297,(R Z4058 u90 90),(R Z7775 u95 95),Z297⟩,⟨Z1050,(R (R Z5157 u84 84) u107 107),Z1050,Z1050⟩,⟨Z1899,(R Z6194 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z7088,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4280 u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1187,(R Z5334 u90 90),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z6728,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7253 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5525,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6821,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7446 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R Z7676 u52 52),(R u65 Z70 65)⟩,⟨Z873,(R (R Z5016 u42 42) u106 106),Z873,Z873⟩,⟨Z1770,(R (R Z5774 u42 42) u106 106),Z1770,Z1770⟩,⟨(R Z2713 u120 120),(R Z6969 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4131 u84 84),Z7812,(R u71 Z325 71)⟩,⟨Z1079,(R Z5203 u90 90),Z1079,Z1079⟩,⟨(R u40 Z1928 40),(R Z6394 u52 52),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7143 u52 52) u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4335 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5377 u42 42) u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2247,Z6747,Z2247,Z2247⟩,⟨Z3353,Z7287,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u110 110),(R Z4590 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1554,Z5594,Z1554,Z1554⟩,⟨Z2507,(R Z6848 u95 95),Z2507,Z2507⟩,⟨Z3534,(R Z7486 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R Z7527 u28 28),(R u1 Z9 1)⟩,⟨Z761,Z4714,Z761,Z761⟩,⟨Z1651,Z5659,Z1651,Z1651⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6889,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z182 76),Z3829,(R Z7716 u52 52),(R u76 Z182 76)⟩,⟨Z922,(R (R Z5082 u84 84) u90 90),Z922,Z922⟩,⟨(R u40 Z1823 40),Z5974,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2766 u125 125),(R Z7020 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,Z5254,Z1119,Z1119⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6542 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3115,Z7187,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z598 76),Z4406,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1353,Z5446,Z1353,Z1353⟩,⟨Z2334,Z6780,Z2334,Z2334⟩,⟨Z3420,Z7336,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7589 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z795 76),(R Z4937 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z6915 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z3868,(R Z7750 u28 28),Z270⟩,⟨Z971,(R (R (R Z5128 u42 42) u84 84) u106 106),Z971,Z971⟩,⟨Z1864,Z6058,Z1864,Z1864⟩,⟨(R u56 Z2831 56),Z7064,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6713,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u127 Z3254 127),Z7231,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z646,Z4486,Z646,Z646⟩,⟨(R Z1392 u95 95),(R Z5479 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2406,Z6802,Z2406,Z2406⟩,⟨Z3472,Z7400,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7633 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z4969 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R (R (R Z5756 u42 42) u106 106) u107 107),Z1744,Z1744⟩,⟨Z2658,Z6939,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z4080,(R Z7781 u95 95),(R u7 Z306 7)⟩,⟨Z1056,(R Z5167 u84 84),Z1056,Z1056⟩,⟨Z1905,Z6234,Z1905,Z1905⟩,⟨(R u121 Z2949 121),Z7111,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4289 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u56 Z1195 56),(R Z5344 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2196,Z6733,Z2196,Z2196⟩,⟨Z3323,(R Z7258 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z680,(R (R Z4562 u42 42) u106 106),Z680,Z680⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5543 u42 42) u106 106),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u40 Z2463 40),Z6832,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3512,(R Z7454 u95 95),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R Z7690 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,Z5034,Z879,Z879⟩,⟨Z1787,(R (R Z5781 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6982 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4138 u84 84),(R Z7828 u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5213 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z1937 40),Z6418,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3022 57),Z7151,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4343,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1244 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2263 u42 42),Z6751,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3372,Z7293,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4602 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,Z5606,Z1559,Z1559⟩,⟨(R u57 Z2516 57),Z6857,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7555 u52 52),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z4907 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1655 u95 95),(R (R Z5665 u42 42) u106 106),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2598,Z6893,Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R Z7728 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R Z5106 u84 84) u107 107),Z940,Z940⟩,⟨(R u40 Z1831 40),(R Z5990 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2771 u125 125),Z7037,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R (R Z6594 u52 52) u95 95),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3120,Z7195,Z3120,Z3120⟩⟩,⟨⟨Z620,Z4423,Z620,Z620⟩,⟨(R Z1365 u28 28),(R (R Z5454 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6785,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨Z799,(R (R (R Z4942 u42 42) u90 90) u106 106),Z799,Z799⟩,⟨(R u65 Z1703 65),(R (R Z5712 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6920,Z2643,Z2643⟩⟩,⟨⟨Z289,(R Z3903 u84 84),(R (R Z7757 u28 28) u52 52),Z289⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5146 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1869 u104 104),Z6114,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2863,Z7070,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R Z7239 u95 95),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z651,(R (R Z4514 u42 42) u106 106),Z651,Z651⟩,⟨(R u76 Z1430 76),Z5494,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2425 u63 63),(R Z6809 u95 95),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3489,Z7416,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R Z7641 u52 52),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R Z4992 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R (R Z5762 u42 42) u106 106),Z1757,Z1757⟩,⟨Z2662,Z6947,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z4090,(R Z7793 u95 95),(R u7 Z316 7)⟩,⟨Z1067,(R Z5174 u84 84),Z1067,Z1067⟩,⟨Z1919,Z6322,Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z7121,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4306 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1203,(R Z5355 u90 90),Z1203,Z1203⟩,⟨Z2204,(R Z6738 u28 28),Z2204,Z2204⟩,⟨Z3327,Z7265,Z3327,Z3327⟩⟩,⟨⟨Z689,(R (R Z4570 u42 42) u106 106),Z689,Z689⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5547 u42 42) u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2486,(R (R Z6839 u28 28) u95 95),Z2486,Z2486⟩,⟨Z3521,Z7464,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R Z7696 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R (R (R Z5063 u42 42) u84 84) u106 106),Z884,Z884⟩,⟨Z1792,(R Z5792 u107 107),Z1792,Z1792⟩,⟨Z2738,Z6988,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4152 u42 42) u84 84) u106 106),(R Z7832 u52 52),(R u71 Z333 71)⟩,⟨Z1105,Z5227,Z1105,Z1105⟩,⟨Z1957,(R Z6442 u52 52),Z1957,Z1957⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7156 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4374,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1276 121),(R Z5397 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6756,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3378,(R Z7297 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),(R (R Z5611 u42 42) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2538 121),Z6865,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R Z7499 u52 52),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R Z4921 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,(R (R Z5670 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2607,Z6898,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R (R Z7734 u28 28) u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R (R (R Z5117 u42 42) u84 84) u106 106),Z954,Z954⟩,⟨Z1847,Z6014,Z1847,Z1847⟩,⟨(R u126 Z2815 126),Z7046,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4215 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5271 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6638,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z7203,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z628,(R (R Z4432 u42 42) u106 106),Z628,Z628⟩,⟨Z1376,(R (R Z5465 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6790,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3443,(R Z7366 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7603 u52 52) u95 95),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),(R Z4946 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1713,(R Z5718 u107 107),Z1713,Z1713⟩,⟨Z2647,Z6925,Z2647,Z2647⟩⟩,⟨⟨Z293,Z3931,(R (R Z7766 u28 28) u52 52),Z293⟩,⟨Z1032,(R (R (R Z5151 u42 42) u84 84) u106 106),Z1032,Z1032⟩,⟨Z1893,Z6154,Z1893,Z1893⟩,⟨(R u127 Z2869 127),Z7075,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4273 u42 42) u90 90) u106 106),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1174 71),(R Z5328 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z6721 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7246 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4538,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1458,Z5519,Z1458,Z1458⟩,⟨(R u127 Z2435 127),Z6814,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R Z7656 u95 95),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u106 106),(R (R Z5768 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2694,(R Z6957 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),Z4108,Z7799,(R u71 Z320 71)⟩,⟨Z1074,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1074,Z1074⟩,⟨Z1923,Z6354,Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R Z7133 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4326,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2210,Z6742,Z2210,Z2210⟩,⟨Z3339,Z7274,Z3339,Z3339⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4581 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),Z5587,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6844 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3527,(R Z7472 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3806,(R (R Z7703 u52 52) u95 95),Z141⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5068 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z5830,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6997 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4165 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1109,(R Z5238 u107 107),Z1109,Z1109⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6494 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7170 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4384 u42 42) u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1282 u90 90),(R (R Z5421 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2288 76),(R Z6762 u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3385,Z7308,Z3385,Z3385⟩⟩,⟨⟨Z728,Z4658,Z728,Z728⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7512 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,Z7518,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4679,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5630,Z1646,Z1646⟩,⟨Z2560,Z6886,Z2560,Z2560⟩⟩,⟨⟨(R Z165 u12 12),Z3826,Z7711,(R Z165 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z5958,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2758,Z7012,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R Z4174 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1115,(R (R Z5248 u42 42) u106 106),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6518,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7181,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4399,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z6773,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,Z7325,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7586 u52 52),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4929,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),Z5685,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6905,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3863,(R Z7744 u28 28),Z267⟩,⟨(R Z967 u84 84),(R Z5122 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1858,Z6042,Z1858,Z1858⟩,⟨(R u56 Z2826 56),(R Z7058 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u104 104),(R Z6694 u52 52),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3242 127),(R Z7217 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z637,Z4469,Z637,Z637⟩,⟨(R Z1389 u95 95),(R (R Z5471 u42 42) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6798,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3469,Z7382,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z7627,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1738 u42 42),(R (R (R Z5753 u42 42) u106 106) u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2655,Z6935,Z2655,Z2655⟩⟩,⟨⟨Z298,(R Z4060 u90 90),(R Z7776 u95 95),Z298⟩,⟨Z1051,(R (R Z5158 u84 84) u107 107),Z1051,Z1051⟩,⟨Z1900,Z6206,Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z7093 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4282 u90 90),Z493,Z493⟩,⟨(R u56 Z1189 56),(R Z5340 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6729 u52 52),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3318,(R (R Z7255 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4556 u42 42) u106 106) u107 107),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1478,(R (R Z5532 u42 42) u106 106),Z1478,Z1478⟩,⟨Z2454,Z6822,Z2454,Z2454⟩,⟨Z3506,(R Z7449 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R Z7683 u52 52),(R u65 Z71 65)⟩,⟨Z875,(R (R Z5017 u42 42) u106 106),Z875,Z875⟩,⟨Z1773,(R (R Z5775 u42 42) u106 106),Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6973 u95 95),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4132 u84 84),(R Z7813 u52 52),(R u71 Z326 71)⟩,⟨Z1082,(R Z5206 u90 90),Z1082,Z1082⟩,⟨(R u46 Z1929 46),Z6398,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3018,(R Z7144 u95 95),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z579 76),Z4338,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1235,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2248,Z6748,Z2248,Z2248⟩,⟨Z3355,(R Z7288 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4592 u107 107),Z705,Z705⟩,⟨Z1555,(R (R Z5598 u42 42) u106 106),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R Z6849 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7487,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R Z7529 u28 28) u52 52),(R u1 Z11 1)⟩,⟨Z768,Z4716,Z768,Z768⟩,⟨Z1652,Z5661,Z1652,Z1652⟩,⟨Z2589,Z6890,Z2589,Z2589⟩⟩,⟨⟨(R u76 Z185 76),Z3830,Z7717,(R u76 Z185 76)⟩,⟨Z924,(R (R Z5086 u84 84) u90 90),Z924,Z924⟩,⟨(R u40 Z1825 40),Z5978,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2767 u125 125),Z7021,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4194,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R (R Z5258 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z6554 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3117,Z7191,Z3117,Z3117⟩⟩,⟨⟨Z599,Z4407,Z599,Z599⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨Z3422,(R Z7341 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),(R Z4938 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1698 65),(R (R Z5709 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6916,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,Z3875,(R Z7751 u28 28),Z271⟩,⟨Z973,(R (R (R Z5138 u42 42) u84 84) u106 106),Z973,Z973⟩,⟨(R Z1866 u104 104),Z6074,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2832 56),(R Z7066 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6714,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7236 u52 52),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z647,Z4490,Z647,Z647⟩,⟨(R Z1393 u95 95),Z5481,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2408,(R Z6804 u52 52),Z2408,Z2408⟩,⟨Z3473,Z7404,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,Z7635,(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4971,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R (R (R Z5757 u42 42) u106 106) u107 107),Z1750,Z1750⟩,⟨Z2659,Z6940,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4082 u42 42) u106 106),(R Z7783 u95 95),(R u7 Z309 7)⟩,⟨Z1058,(R Z5168 u84 84),Z1058,Z1058⟩,⟨Z1909,Z6266,Z1909,Z1909⟩,⟨(R u121 Z2951 121),(R Z7116 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4291 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u56 Z1197 56),(R Z5345 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2197,Z6734,Z2197,Z2197⟩,⟨Z3324,(R Z7262 u95 95),Z3324,Z3324⟩⟩,⟨⟨Z683,(R (R Z4564 u42 42) u106 106),Z683,Z683⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5544 u42 42) u106 106),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u46 (R u40 Z2465 40) 46),Z6833,(R u46 (R u40 Z2465 40) 46),(R u46 (R u40 Z2465 40) 46)⟩,⟨Z3515,(R Z7457 u95 95),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R Z7691 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,(R Z5059 u84 84),Z881,Z881⟩,⟨Z1788,(R (R Z5784 u42 42) u106 106),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6983 u95 95),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4142 u84 84),Z7829,(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5214,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 (R u40 Z1939 40) 46),Z6422,(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,⟨(R u57 Z3032 57),Z7152,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4344,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1245 57),(R Z5390 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6752,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3373,Z7294,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4614 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,(R (R (R Z5608 u42 42) u106 106) u107 107),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7494,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7562 u52 52),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R Z4908 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1656 u95 95),(R (R Z5666 u42 42) u106 106),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2599,Z6894,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,Z7729,(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R Z5107 u84 84),Z941,Z941⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z7038,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4208,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1126,(R (R (R Z5268 u42 42) u106 106) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z6602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3121,(R Z7200 u52 52),Z3121,Z3121⟩⟩,⟨⟨Z621,Z4425,Z621,Z621⟩,⟨Z1369,Z5456,Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),Z6786,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,Z7349,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R Z7595 u28 28) u52 52),(R u65 Z31 65)⟩,⟨Z800,(R (R Z4943 u90 90) u107 107),Z800,Z800⟩,⟨(R u65 Z1704 65),(R (R Z5713 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6921,Z2644,Z2644⟩⟩,⟨⟨Z290,Z3915,(R Z7763 u28 28),Z290⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1870 u104 104),Z6118,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 Z2865 127),(R Z7072 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z436,(R Z4266 u90 90),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5315 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6718,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7240,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z652,(R (R Z4515 u42 42) u106 106),Z652,Z652⟩,⟨(R u76 Z1439 76),Z5509,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2426 u63 63),Z6810,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3491,Z7427,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R (R Z7643 u28 28) u95 95),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z5002 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u106 106),(R (R Z5763 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2663,(R Z6950 u95 95),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z4094,(R (R Z7794 u52 52) u95 95),(R u7 Z317 7)⟩,⟨Z1070,(R Z5181 u84 84),Z1070,Z1070⟩,⟨Z1920,Z6334,Z1920,Z1920⟩,⟨(R u121 Z2956 121),(R Z7126 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1210,(R Z5356 u90 90),Z1210,Z1210⟩,⟨Z2206,(R Z6739 u95 95),Z2206,Z2206⟩,⟨Z3328,(R Z7270 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z690,(R (R Z4571 u42 42) u106 106),Z690,Z690⟩,⟨(R u126 Z1530 126),(R (R Z5549 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2487,(R Z6840 u28 28),Z2487,Z2487⟩,⟨Z3522,Z7465,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R Z7697 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,(R Z5065 u84 84),Z887,Z887⟩,⟨Z1794,(R Z5802 u107 107),Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6990 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4154 u84 84) u107 107),(R Z7838 u52 52),Z334⟩,⟨Z1106,Z5229,Z1106,Z1106⟩,⟨Z1960,Z6446,Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z7157,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4378,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1277 121),(R Z5398 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2285,Z6757,Z2285,Z2285⟩,⟨Z3380,(R Z7298 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),(R (R Z5612 u42 42) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7503 u95 95),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7580,(R u65 Z19 65)⟩,⟨(R Z784 u12 12),Z4922,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5673 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6899 u52 52),Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R (R Z7737 u28 28) u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R (R Z5118 u84 84) u107 107),Z958,Z958⟩,⟨Z1848,(R Z6022 u52 52),Z1848,Z1848⟩,⟨(R u126 Z2816 126),(R Z7051 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4216 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R (R Z5272 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z6646 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7204,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R Z4434 u107 107),Z629,Z629⟩,⟨Z1377,(R (R Z5466 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6791 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3445,(R Z7367 u95 95),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7605,Z35⟩,⟨Z804,(R Z4947 u90 90),Z804,Z804⟩,⟨Z1724,(R Z5723 u107 107),Z1724,Z1724⟩,⟨Z2648,(R Z6930 u52 52),Z2648,Z2648⟩⟩,⟨⟨Z294,(R Z3939 u107 107),(R (R Z7768 u28 28) u52 52),Z294⟩,⟨Z1044,(R (R (R Z5152 u42 42) u84 84) u106 106),Z1044,Z1044⟩,⟨Z1894,(R Z6162 u52 52),Z1894,Z1894⟩,⟨(R Z2874 u120 120),Z7076,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R (R Z4274 u42 42) u90 90) u106 106),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1177 u95 95),(R (R (R Z5330 u42 42) u90 90) u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2102 57),Z6723,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),Z7247,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,Z4539,Z657,Z657⟩,⟨Z1461,Z5521,Z1461,Z1461⟩,⟨(R u127 Z2437 127),(R Z6816 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,Z7440,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7666,(R u65 Z67 65)⟩,⟨Z859,(R (R Z5013 u42 42) u106 106),Z859,Z859⟩,⟨(R Z1763 u106 106),(R (R Z5769 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2695,Z6959,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z321 71),Z4114,Z7800,(R u71 Z321 71)⟩,⟨Z1075,(R Z5200 u90 90),Z1075,Z1075⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4330 u42 42) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5374 u42 42) u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,⟨Z3341,(R Z7276 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4582 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),(R (R Z5588 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2503 u110 110),(R Z6845 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3528,Z7473,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3809,(R Z7704 u95 95),Z160⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5833,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2748,(R (R Z6999 u28 28) u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4166 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1110,Z5239,Z1110,Z1110⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6498 u95 95),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3059 121),Z7173,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4388 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5423,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6764,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3386,Z7309,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),Z4659,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6879 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7513 u95 95),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R Z7520 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5648,Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6887,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z166 u12 12),Z3827,Z7712,(R Z166 u12 12)⟩,⟨Z917,(R (R Z5080 u84 84) u90 90),Z917,Z917⟩,⟨Z1820,Z5962,Z1820,Z1820⟩,⟨Z2761,Z7015,Z2761,Z2761⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4176 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1116,Z5250,Z1116,Z1116⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6526 u52 52),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7185,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4400,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1341,Z5436,Z1341,Z1341⟩,⟨Z2310,Z6775,Z2310,Z2310⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,Z7587,(R u65 Z24 65)⟩,⟨(R u76 Z791 76),Z4931,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),Z5689,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6906,Z2625,Z2625⟩⟩,⟨⟨Z268,Z3864,(R (R Z7746 u28 28) u52 52),Z268⟩,⟨(R Z968 u84 84),(R Z5123 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,Z6046,Z1859,Z1859⟩,⟨(R u56 Z2828 56),(R Z7059 u95 95),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4234,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6698,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u127 Z3243 127),Z7220,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z641,(R (R Z4474 u42 42) u106 106),Z641,Z641⟩,⟨(R Z1390 u95 95),(R Z5473 u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3470,(R Z7393 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7628 u52 52),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1739,Z1739⟩,⟨Z2656,(R Z6936 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z4064,(R Z7778 u95 95),(R u7 Z304 7)⟩,⟨Z1053,(R Z5165 u84 84),Z1053,Z1053⟩,⟨Z1902,Z6218,Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,(R Z4285 u90 90),Z512,Z512⟩,⟨(R u56 Z1191 56),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2191,Z6731,Z2191,Z2191⟩,⟨Z3319,(R Z7256 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4559 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1481,Z5534,Z1481,Z1481⟩,⟨(R u40 Z2459 40),(R Z6829 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3509,(R (R Z7451 u28 28) u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z87,Z3778,Z7684,Z87⟩,⟨Z876,(R (R Z5019 u42 42) u106 106),Z876,Z876⟩,⟨Z1779,(R (R Z5777 u42 42) u106 106),Z1779,Z1779⟩,⟨(R (R Z2715 u84 84) u120 120),Z6978,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4134 u84 84),(R Z7815 u52 52),(R u71 Z327 71)⟩,⟨Z1088,Z5210,Z1088,Z1088⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7145,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4341,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z6749,Z2250,Z2250⟩,⟨Z3357,(R Z7290 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4594 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,Z5600,Z1556,Z1556⟩,⟨(R u57 Z2512 57),(R Z6852 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7489,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7532 u95 95),(R u1 Z12 1)⟩,⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨(R Z1653 u95 95),(R (R (R Z5663 u42 42) u106 106) u107 107),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2590,(R Z6891 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R Z190 u84 84),Z3832,Z7719,(R Z190 u84 84)⟩,⟨Z926,(R (R (R Z5092 u42 42) u84 84) u106 106),Z926,Z926⟩,⟨Z1827,Z5982,Z1827,Z1827⟩,⟨(R Z2769 u125 125),(R Z7032 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4198,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,Z5260,Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3118,(R Z7192 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z609,Z4408,Z609,Z609⟩,⟨(R Z1363 u28 28),Z5450,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z6783 u28 28),Z2339,Z2339⟩,⟨Z3424,Z7342,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),(R Z4939 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1700 65),(R (R Z5710 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6918,Z2640,Z2640⟩⟩,⟨⟨Z287,Z3881,(R (R Z7752 u28 28) u52 52),Z287⟩,⟨Z976,(R Z5140 u84 84),Z976,Z976⟩,⟨(R Z1867 u104 104),(R Z6094 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2851 u63 63),Z7068,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6715,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7237,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z649,Z4494,Z649,Z649⟩,⟨(R u76 Z1426 76),Z5482,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2422 u63 63),Z6807,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3475,(R Z7409 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,Z7636,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4979,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1751,Z1751⟩,⟨Z2660,Z6943,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4083 u42 42) u106 106),(R (R Z7785 u52 52) u95 95),(R u7 Z314 7)⟩,⟨Z1060,(R Z5170 u84 84),Z1060,Z1060⟩,⟨Z1911,(R Z6286 u52 52),Z1911,Z1911⟩,⟨(R u121 Z2952 121),(R Z7119 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4292 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u56 Z1200 56),(R Z5346 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2198,Z6735,Z2198,Z2198⟩,⟨Z3325,(R (R Z7263 u52 52) u95 95),Z3325,Z3325⟩⟩,⟨⟨Z684,(R (R Z4566 u42 42) u106 106),Z684,Z684⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5545 u42 42) u106 106),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u46 (R u40 Z2469 40) 46),Z6835,(R u46 (R u40 Z2469 40) 46),(R u46 (R u40 Z2469 40) 46)⟩,⟨Z3517,(R (R Z7459 u52 52) u95 95),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R Z7693 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z5060 u84 84),Z882,Z882⟩,⟨Z1790,(R Z5789 u107 107),Z1790,Z1790⟩,⟨Z2719,Z6984,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R Z4148 u84 84),(R Z7830 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5223,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),Z6426,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3033 57),Z7154,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4346,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1248 57),(R Z5391 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6753,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4626,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,(R (R Z5609 u42 42) u106 106),Z1565,Z1565⟩,⟨(R u57 Z2522 57),(R Z6861 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z7495,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7566 u52 52),(R u1 Z16 1)⟩,⟨(R Z781 u12 12),(R (R (R Z4911 u42 42) u84 84) u106 106),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1657 u95 95),(R (R Z5667 u42 42) u106 106),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2602,Z6895,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R Z7730 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R Z5108 u84 84),Z942,Z942⟩,⟨(R u40 Z1836 40),Z6002,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2806 126),Z7042,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4210,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1127,(R (R Z5269 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z6622 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),Z7201,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z623,(R (R Z4430 u42 42) u106 106),Z623,Z623⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),Z6787,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,(R Z7355 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),(R Z4944 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,(R (R Z5715 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2645,(R Z6922 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z291,Z3919,(R (R Z7764 u28 28) u52 52),Z291⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5149 u42 42) u84 84) u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u127 Z2866 127),(R Z7073 u95 95),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z440,(R Z4268 u90 90),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z6719,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7241,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z653,(R (R Z4516 u42 42) u106 106),Z653,Z653⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5511 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3493,(R Z7435 u95 95),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R Z7648 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z5003 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u106 106),(R (R Z5764 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,Z6952,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R (R Z7796 u52 52) u95 95),(R u71 Z318 71)⟩,⟨Z1072,(R Z5194 u90 90),Z1072,Z1072⟩,⟨Z1921,(R Z6342 u52 52),Z1921,Z1921⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4318,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1222,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1222,Z1222⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,⟨Z3333,Z7271,Z3333,Z3333⟩⟩,⟨⟨Z692,(R (R Z4575 u42 42) u106 106),Z692,Z692⟩,⟨(R u126 Z1535 126),(R Z5551 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,(R Z6841 u28 28),Z2490,Z2490⟩,⟨Z3524,Z7467,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R Z7698 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z5066 u84 84),Z897,Z897⟩,⟨Z1797,Z5821,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6993 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4158 u84 84),(R Z7849 u52 52),(R u7 Z335 7)⟩,⟨Z1107,Z5235,Z1107,Z1107⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z7168 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4382 u42 42) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1279 121),(R Z5406 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2286 76),Z6758,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3382,Z7300,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R (R Z5613 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6867 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7508,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7581,(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z4925,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6900,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R (R (R Z7739 u28 28) u52 52) u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨Z961,(R Z5119 u84 84),Z961,Z961⟩,⟨Z1852,Z6026,Z1852,Z1852⟩,⟨(R u126 Z2818 126),Z7054,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4222,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R (R Z5273 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6650,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z7208,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z631,Z4442,Z631,Z631⟩,⟨Z1381,(R (R Z5467 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6794,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7612,(R u1 Z36 1)⟩,⟨Z808,Z4954,Z808,Z808⟩,⟨(R Z1734 u42 42),Z5730,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩⟩,⟨⟨Z295,Z3947,(R Z7769 u95 95),Z295⟩,⟨Z1046,(R (R (R Z5153 u42 42) u84 84) u106 106),Z1046,Z1046⟩,⟨Z1897,Z6178,Z1897,Z1897⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7081,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1182,(R Z5332 u90 90),Z1182,Z1182⟩,⟨(R Z2105 u42 42),Z6724,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3303 126),(R (R Z7248 u28 28) u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4540,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5522 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2441 127),Z6818,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,(R Z7442 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z7671 u52 52),(R u65 Z68 65)⟩,⟨Z864,(R (R Z5014 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1764 u106 106),(R (R Z5770 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2700,(R Z6961 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4126 u84 84) u90 90),(R Z7801 u52 52),(R u71 Z322 71)⟩,⟨Z1076,(R Z5201 u90 90),Z1076,Z1076⟩,⟨(R u40 Z1925 40),Z6374,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7138 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4332 u42 42) u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1232 u120 120),(R (R (R Z5375 u42 42) u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2213,Z6745,Z2213,Z2213⟩,⟨Z3351,Z7277,Z3351,Z3351⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4583 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1546 126),Z5590,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6846 u28 28) u52 52),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3530,(R Z7484 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3818,Z7705,(R Z162 u12 12)⟩,⟨(R Z913 u84 84),(R (R Z5075 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u107 107),Z5848,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2749,(R Z7002 u95 95),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z339 7),(R Z4167 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z5241,Z1112,Z1112⟩,⟨(R Z1975 u110 110),Z6502,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),Z4394,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨Z3388,Z7313,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6883 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41652 ok41652)
