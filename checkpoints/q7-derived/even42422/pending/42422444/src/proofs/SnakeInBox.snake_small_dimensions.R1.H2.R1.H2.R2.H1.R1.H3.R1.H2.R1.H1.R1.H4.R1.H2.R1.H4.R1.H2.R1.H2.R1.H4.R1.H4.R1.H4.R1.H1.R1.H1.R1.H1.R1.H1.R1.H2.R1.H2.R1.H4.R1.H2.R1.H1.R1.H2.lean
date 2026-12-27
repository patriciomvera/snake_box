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
private def s35216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (node (lf 35736342749213) (lf 8043618180232095678508) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602263833815416992) (lf 1103500667773452336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 125353386082344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 1035951066443415604) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 7453178234893030866952) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 1044953871946547238) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 15301640203) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (lf 140753999085790)) (node (node (lf 828750302433935496) (lf 94561490010152) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16577388695) (lf 9150639022727563657306) (lf 16577388695) (lf 16577388695)) (node (lf 1567305452923486236) (lf 7231916391796985692180) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3309861))) (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 9150503889449974857772) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1103503968992739416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7305793446681575456800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 112159246352436) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8265060179407863906358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174300739) (lf 7231862342004387381256) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023603) (lf 7969876242132420296752) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 5570207763) (lf 5570207763)) (node (lf 26941189365801) (lf 136352864600136) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (lf 3350935)) (node (node (lf 120409073868947) (lf 136347495333928) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 1103512759717183496) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338137) (lf 6493974572352735019030) (lf 6510338137) (lf 6510338137)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 900819985864507444) (lf 15235080355) (lf 15235080355)) (node (lf 918844288368394372) (lf 8190984947447971807240) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 7305676355290286866468) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046286980775231620) (lf 1008906381149601846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 828755799051681800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 1071975470918910040) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944592) (lf 9150566957436944203852) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882121) (lf 7231916387398939181068) (lf 66526426882121) (lf 66526426882121)) (lf 3326221)) (node (node (lf 88521223397517) (lf 1117004865827602472) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581243) (lf 134702523662358) (lf 1581243) (lf 1581243)) (node (lf 6913040483) (lf 7305703369191469744150) (lf 6913040483) (lf 6913040483)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 13690830900) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 5903633718300100444168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726117) (lf 7231916401692590342182) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 13422878792) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 128655343566906) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713499443340) (lf 7453367386077380771848) (lf 112713499443340) (lf 112713499443340)) (lf 2105589)) (node (node (lf 10805764233) (lf 8043600157037493141532) (lf 10805764233) (lf 10805764233)) (node (lf 169328347742228) (lf 128657893703776) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 7305586274501646270484) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 2214846487) (lf 1053965465221333032) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1103500666968145956) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1071984264730230806) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)))) (node (node (node (node (lf 548869) (lf 3293529) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820304) (lf 864785692227010604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 134704671424600) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219110) (lf 828753601639006240) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13490069641) (lf 819749699241558060) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 8043618185729653817398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 6493974564656153624584) (lf 128106595147913) (lf 128106595147913)) (node (lf 909361) (lf 1044931881982099498) (lf 909361) (lf 909361))) (node (node (lf 401425) (lf 16644104312) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 1026926274868330560) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (lf 17249018081)) (node (node (lf 972878685320429704) (lf 11543085096) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136902151184567) (lf 1103464381204840456) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756520526) (lf 891813891221798932) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260711))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 125355869110316) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953832472922519257092) (lf 134706148212846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8781695141208057757862) (lf 8781532972581023940640) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017453136398098442) (lf 9060401204) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 1044925282630533128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108019663920054450) (lf 1044953872617635888) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 1117018060974129252) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 8634058121173113978952) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 8781370831999322030092) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 1026922976333217832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1103478675124649996) (lf 102816351084699) (lf 102816351084699)) (node (lf 794657) (lf 7231862349700968775702) (lf 794657) (lf 794657)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3473779) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 12482723892) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 6051198663690790535176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1630363545429098570) (lf 7231916400593078714404) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 12483387450) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 8043681238323460374586) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 7305703361494888349704) (lf 5167996941) (lf 5167996941)) (node (lf 2039929) (lf 7969885260326791331908) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371475) (lf 837755296490618908) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557187619) (lf 15033172054) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486510664) (lf 8781442889593360089100) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3260687)) (node (node (lf 103914386186381) (lf 15301640232) (lf 103914386186381) (lf 103914386186381)) (node (lf 12550856879) (lf 134705744887830) (lf 12550856879) (lf 12550856879)) (node (lf 7181492323) (lf 891813891356016662) (lf 7181492323) (lf 7181492323)) (lf 3440961))) (node (node (node (lf 73735) (lf 123154362793995) (lf 73735) (lf 73735)) (node (lf 125355869642884) (lf 704564) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 6493929528659879837704) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1044931881713664038) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 1035937874518523976) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 9150566947541339553850) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7969885227341442498568) (lf 1695823) (lf 1695823)) (lf 2007229)) (node (node (lf 14563860617) (lf 105563585773596) (lf 14563860617) (lf 14563860617)) (node (lf 1396180759362289702) (lf 136354743648356) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 1044919785877618708) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 6375596055) (lf 864785690750517292) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 134702523793446) (lf 12953526449) (lf 12953526449)) (node (lf 195719848296484) (lf 7305649328194964455450) (lf 195719848296484) (lf 195719848296484)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3211615) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 7527172396562072010796) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 134705745264708) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 7305676353091263610912) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 8043645207327418089526) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 7453205256490795139080) (lf 128107668906121) (lf 128107668906121)) (node (lf 811059) (lf 8781623050071129653290) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 119856096297046) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 112163608428616) (lf 16040468655) (lf 16040468655)) (node (lf 794697) (lf 8191020978444014092300) (lf 794697) (lf 794697)) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 1035922479140667432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1103475376321282056) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 7453376399873705295892) (lf 123710025195727) (lf 123710025195727)) (lf 3457321))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 981879282807259180) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 5903588682303826657288) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835916005) (lf 8781541979780278698016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 125351036878859) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 981884780365398070) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410282221763) (lf 7231871349203642138632) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 972885284000301124) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 85765396955164) (lf 14161207443) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 119860458373196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 828753600296828940) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 2214830107) (lf 1026926274868150312) (lf 2214830107) (lf 2214830107)) (node (lf 12685107357) (lf 1103472078591655956) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490593) (lf 7305658333195195957270) (lf 141302345490593) (lf 141302345490593)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 900825483422728244) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 7231790284410349322248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 1044931881579446308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 1116994971229945914) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 8043699252721969889338) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5167947789) (lf 882806691161735176) (lf 5167947789) (lf 5167947789)) (node (lf 25233924184) (lf 8191327254005001420868) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256777044238822162438) (lf 85767678754844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 16643981398) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 127555697999884) (lf 15101272265) (lf 15101272265)) (lf 3195157)) (node (node (lf 103914386137229) (lf 119852807929896) (lf 103914386137229) (lf 103914386137229)) (node (lf 1532063) (lf 1103490771094913056) (lf 1532063) (lf 1532063)) (node (lf 15772459235) (lf 8781532967083465801750) (lf 15772459235) (lf 15772459235)) (lf 3457347))) (node (node (node (lf 1122439) (lf 1008892087498440732) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 15435874356) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 7453160220494521352200) (lf 5973286983) (lf 5973286983)) (node (lf 7449960551) (lf 909828290939273254) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8633977051981774651456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 909391) (lf 7969903241739952013320) (lf 909391) (lf 909391)) (lf 2105591)) (node (node (lf 14563942549) (lf 119857237147676) (lf 14563942549) (lf 14563942549)) (node (lf 12416639143) (lf 1008926169741606998) (lf 12416639143) (lf 12416639143)) (node (lf 120410617757850) (lf 6493992585651732906004) (lf 120410617757850) (lf 120410617757850)) (lf 3211553)) (node (node (lf 14966595743) (lf 1026915279751774252) (lf 14966595743) (lf 14966595743)) (node (lf 17248559265) (lf 134705745018918) (lf 17248559265) (lf 17248559265)) (node (lf 130307766132901) (lf 1044928582373425178) (lf 130307766132901) (lf 130307766132901)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 8633977040986658373676) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 134705745281094) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969786161343779700768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 1333088032240467976) (lf 8265042165009354391606) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8560262138234951729288) (lf 8781370829800298774536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007251) (lf 972878686393663536) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 136348502523990) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 123158724870216) (lf 1433767) (lf 1433767)) (node (lf 6107619411) (lf 7305586270103599759372) (lf 6107619411) (lf 6107619411)) (lf 3285391)) (node (node (lf 120407194837147) (lf 426024) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 1103490769484300296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070927) (lf 8781541973183208931348) (lf 14967070927) (lf 14967070927)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 6493884492663606050824) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 7305658340891777351716) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6346382602072256233604) (lf 900819990092513334) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8412697182392592056374) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 8191102041038283653128) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798647) (lf 127556637884486) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 128656551526476) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 7969759128750899150860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149)) (node (node (lf 2214830101) (lf 13690830888) (lf 2214830101) (lf 2214830101)) (node (lf 864795044787617948) (lf 1103500665894404116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564909216) (lf 7305676347593705472022) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1026926274868150324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113812943986883) (lf 8191020976244990836744) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690218) (lf 1044942876695887908) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 105562176667712) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 119859250413626) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 999900281473581064) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812360920) (lf 8781623065464292442182) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 819742003734659206) (lf 1035913683047710748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 837769598262853778) (lf 128657491050586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1044943974596919308) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 1035947767908483112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1103473179177041956) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 8781541974282720559126) (lf 15504007363) (lf 15504007363)) (lf 3293509))) (node (node (node (lf 1122313) (lf 1105960) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 126450683002932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899512329) (lf 6125012661583527231496) (lf 4899512329) (lf 4899512329)) (node (lf 13503516619794991923246) (lf 1071957877524906022) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 12885606464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 16577847519)) (node (node (lf 12416458889) (lf 128653330300956) (lf 12416458889) (lf 12416458889)) (node (lf 12282388631) (lf 1117015860944044118) (lf 12282388631) (lf 12282388631)) (node (lf 745501) (lf 7305658332095684329492) (lf 745501) (lf 745501)) (lf 3178789)) (node (node (lf 1302679) (lf 100067101294636) (lf 1302679) (lf 1302679)) (node (lf 106115288670369) (lf 134702523875376) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229092) (lf 7305793443383040573466) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 8412553061706957799468) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 134705745100848) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 6493992592248802672672) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9740205152082650513412) (lf 125351036780555) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875364007) (lf 1117018059967332404) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 7969687068957837836296) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 828759099868315690) (lf 16040911055) (lf 16040911055))) (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (lf 2105593)) (node (node (lf 972865490509791368) (lf 837764092583575592) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135801968320663) (lf 9150621011627589025888) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 7305703368091958116372) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 11543429164) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 134705745428568) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7969876233336327274528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 1105972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 12214517814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 7305649318299359805448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 7969885249331675054128) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1053965467167572064) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 1008916274136924232) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 12214255656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824107) (lf 1103463281961631756) (lf 12550824107) (lf 12550824107)) (node (lf 53332690018337) (lf 7305631311597431685142) (lf 53332690018337) (lf 53332690018337)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 12214255668) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1044912088490803208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080077512) (lf 7969759141945038684196) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 253969) (lf 1026920779659116598) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 8043645209526441345082) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7231889363602151653384) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 127558248497246) (lf 2023655) (lf 2023655))) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 7305703363693911605260) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 103914654638235) (lf 704552) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581239) (lf 1103490770423824406) (lf 1581239) (lf 1581239)) (node (lf 7181475939) (lf 7969786155846221561878) (lf 7181475939) (lf 7181475939)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 9060024331) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 981896874993221684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 6051207670890045292552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726093) (lf 7305703377987562766374) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433739) (lf 109960223178824) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 136351925076026) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049612) (lf 7969876220142187741192) (lf 129756131049612) (lf 129756131049612)) (lf 2105581)) (node (node (lf 12416458903) (lf 8264961085922410414108) (lf 12416458903) (lf 12416458903)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1044917586854330388) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 6375612447) (lf 1117015860944044072) (lf 6375612447) (lf 6375612447)) (node (lf 12953559225) (lf 134705745002532) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 828750302701420570) (lf 1876069) (lf 1876069)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3342681) (lf 155655) (lf 155655)) (node (lf 10625756967207516225552) (lf 8043645201829859950636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 16443572408) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 7305658338692754096160) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 900799099506311300) (lf 900814492534374444) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 8412553067204515938358) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906181) (lf 828750301493461000) (lf 128107668906181) (lf 128107668906181)) (node (lf 24696963120) (lf 127555698245674) (lf 24696963120) (lf 24696963120))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8265123235300205346880) (lf 11879702699) (lf 11879702699)) (node (lf 647241) (lf 7305577262904345001996) (lf 647241) (lf 647241)) (lf 17249018049)) (node (node (lf 972878685320413320) (lf 981879282806915112) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 1103469878763061256) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 127555698065428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 126455380754476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681079912863791333380) (lf 5460866824533992112136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 7969885240535582031904) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 9328836660) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 6272640657369000624136) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 8781623053369664536624) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1117018061242564708) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 9150566955237920948296) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 7305649320498383061004) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1286173) (lf 12885426216) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 1103490769752735756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288929) (lf 7305649325995941199894) (lf 6510288929) (lf 6510288929)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 981886979388424244) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 6124985639985762959368) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 7305703376888051138596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 1008908580172857402) (lf 385035) (lf 385035)) (node (lf 1351106279510458404) (lf 8265042167208377647162) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5167996997) (lf 7453277314084833198088) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161176) (lf 8191246189211708604484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447049751) (lf 864776894657495068) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 15301640278) (lf 3557187603) (lf 3557187603)) (node (lf 12691900407449987498056) (lf 882806691430170636) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293455)) (node (node (lf 88521223348365) (lf 15435874344) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550856863) (lf 1103490770692259866) (lf 12550856863) (lf 12550856863)) (node (lf 6913024035) (lf 127555698081814) (lf 6913024035) (lf 6913024035)) (lf 3473729))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 828744803935240200) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 8781442903887011250214) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 1117002667811340360) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 8412724206189379584058) (lf 130304007577741) (lf 130304007577741)) (node (lf 647243) (lf 8191246156226359771144) (lf 647243) (lf 647243)) (lf 1941693)) (node (node (lf 14564139159) (lf 109961632350236) (lf 14564139159) (lf 14564139159)) (node (lf 1396180759362289686) (lf 128658296356966) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122060489244874) (lf 7231844334202947633172) (lf 122060489244874) (lf 122060489244874)) (lf 3277083)) (node (node (lf 10805829787) (lf 11543150636) (lf 10805829787) (lf 10805829787)) (node (lf 12953526433) (lf 1103489671985922086) (lf 12953526433) (lf 12953526433)) (node (lf 128108474425541) (lf 828753601236353050) (lf 128108474425541) (lf 128108474425541)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 123705863954589) (lf 109962706092076) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 1103512763743715396) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 8781415878990712094752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 1008900883591462956) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 8265006136212335362102) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258756) (lf 7969714090555602108424) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1666396739890462770) (lf 882806693846089776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 123154362794070) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 8633995070778330677320) (lf 11745452199) (lf 11745452199)) (node (lf 598033) (lf 1044916486805815308) (lf 598033) (lf 598033)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 1116987273641295912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393450) (lf 1103478674856214536) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321435) (lf 7969885233938512265236) (lf 15101321435) (lf 15101321435)) (lf 3522857))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 8412697176895033917484) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 6051162634893771505672) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 1044953871543894048) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479093893) (lf 126452897726516) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 1008906378532274230) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 7305658325498614562824) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147479) (lf 127556503666756) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 819740897712603164) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 7305658327697637818380) (lf 65426780905495) (lf 65426780905495)) (lf 3293449)) (node (node (lf 15944730714125) (lf 1035933474257109032) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 1103473178103300116) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 7969741119849947774998) (lf 141302345441441) (lf 141302345441441)) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 12885426228) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 7305577260705321746440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 891813892295540772) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 900825487650652224) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8265060181606887161914) (lf 97318390292645) (lf 97318390292645)) (node (lf 630797) (lf 891813890416492552) (lf 630797) (lf 630797)) (node (lf 141303956300009) (lf 1044953873959813188) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777044239291965446) (lf 981870486713958428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 7305793435686459179020) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 720662262378037388) (lf 123151745466408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1499311) (lf 1103500666699710496) (lf 1499311) (lf 1499311)) (node (lf 15369789635) (lf 7453376400973216923670) (lf 15369789635) (lf 15369789635)) (lf 3178821))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 15704342580) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528713) (lf 7969669054559328321544) (lf 4899528713) (lf 4899528713)) (node (lf 7449960495) (lf 972878685722574886) (lf 7449960495) (lf 7449960495))) (node (node (lf 7600842271574581133446) (lf 1106006) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 8191264170624869285896) (lf 5302214727) (lf 5302214727)) (lf 17248936159)) (node (node (lf 12416360585) (lf 123155772080156) (lf 12416360585) (lf 12416360585)) (node (lf 12416639127) (lf 1026940568519524438) (lf 12416639127) (lf 12416639127)) (node (lf 999919527894007962) (lf 7305649324896429572116) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 10671579287) (lf 1035922479140732972) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 1103512761730449446) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 7305703371390492999706) (lf 128108474179749) (lf 128108474179749)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 112161729380396) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1103512763877933126) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8781442900588476366880) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 100064618266676) (lf 1400971) (lf 1400971)) (node (lf 1333091880732491784) (lf 8633977046484216512566) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1044953874296258696) (lf 6272631650169745866760) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007219) (lf 127555698294832) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1117012563415990362) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1044917586317459468) (lf 5839151171) (lf 5839151171)) (lf 3293443)) (node (node (lf 102814874558611) (lf 5771788328) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107371) (lf 1103492968507588616) (lf 12685107371) (lf 12685107371)) (node (lf 14967070879) (lf 1044953870738587668) (lf 14967070879) (lf 14967070879)) (lf 3260715))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8412724198492798189612) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 828739306377019400) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093924) (lf 7453232293481722200100) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7526974222789667537028) (lf 12214919222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 9150566945342316298294) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 1044926382142177288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 1071965575314260038) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 774704901304713244) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318457409680) (lf 136353133035596) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 1044928581433901068) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 2214830093) (lf 981896874993221672) (lf 2214830093) (lf 2214830093)) (node (lf 12953542839) (lf 134705744871444) (lf 12953542839) (lf 12953542839)) (node (lf 140752589668512) (lf 1044928582104989718) (lf 140752589668512) (lf 140752589668512)) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 13422362676) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 1044916486537379848) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458493610) (lf 7969885242734605287460) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 1008911878707740736) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 123157785346106) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 127555697967112) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445854497302812360888) (lf 1044957172628963398) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805764245) (lf 6863008536317934354460) (lf 10805764245) (lf 10805764245)) (node (lf 169328347856932) (lf 136354072559706) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586635) (lf 8781541968785162420236) (lf 6107586635) (lf 6107586635)) (lf 3211543)) (node (node (lf 846764701413179532) (lf 1053962166686400552) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 21475369008) (lf 1103478676735262756) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 1044946174291296278) (lf 15504007331) (lf 15504007331)) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 9060401192) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 1008926169741606964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 828747002958528520) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943847) (lf 7305793449980110340134) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 119859653066816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 2023663)) (node (node (lf 14563942537) (lf 136349911810076) (lf 14563942537) (lf 14563942537)) (node (lf 100617327796375) (lf 9150593986731289870426) (lf 100617327796375) (lf 100617327796375)) (node (lf 794701) (lf 6494019607249497178132) (lf 794701) (lf 794701)) (lf 3195173)) (node (node (lf 14966579351) (lf 819749695953223724) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 1103489672657010736) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003056068993060733092) (lf 7453376403172240179226) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 7379562415175108132908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 1103512762401538096) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7305649331493499338784) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152083120300038) (lf 136348770959400) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 7379535399074901999670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906183) (lf 6051252706886319079432) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 7305703380186586021930) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 6493920523659648335884) (lf 14966972615) (lf 14966972615)) (lf 2105569)) (node (node (lf 972878685320429716) (lf 864785690750451752) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076626847213796245654) (lf 9150639026026098540640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8781442893991406600212) (lf 53332690034775) (lf 53332690034775)) (lf 3211559))) (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 119858310889516) (lf 15100813457) (lf 15100813457)) (node (lf 42336097181763) (lf 1103512765085892696) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266394310) (lf 8191237162221244547104) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 425995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 119858981978166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 7453223270889304653832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 1044943977012838448) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 8265123239698251857992) (lf 3288719401) (lf 3288719401)) (node (lf 119860928987282) (lf 7305631306099873546252) (lf 119860928987282) (lf 119860928987282)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 12482723880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550824091) (lf 1103472078054785036) (lf 12550824091) (lf 12550824091)) (node (lf 6510338081) (lf 6125057705276382412822) (lf 6510338081) (lf 6510338081)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 100061329932340) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 5534689829625983565832) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1044928583044513828) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 7527172404258653405242) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996997) (lf 828759097586614280) (lf 5167996997) (lf 5167996997)) (node (lf 2023607) (lf 130857454469230) (lf 2023607) (lf 2023607))) (node (node (lf 85771907383428) (lf 8486276978811053899804) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691421747) (lf 9150639015030982262860) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 7969786150348663422988) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211535)) (node (node (lf 86322065875085) (lf 14630469672) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581231) (lf 1103500666028621846) (lf 1581231) (lf 1581231)) (node (lf 6778806339) (lf 1044931880639922198) (lf 6778806339) (lf 6778806339)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 112159246352395) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125355399856260) (lf 1008918473160097844) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278150) (lf 6124994647185017716744) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726061) (lf 7453277330577507614758) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 981886979388653626) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 1044942874816839688) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105533)) (node (node (lf 14563942551) (lf 102265050841116) (lf 14563942551) (lf 14563942551)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 2080595991) (lf 1117018059967332392) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 1103512761596231716) (lf 12953559217) (lf 12953559217)) (node (lf 195719848542276) (lf 7231844337501482516506) (lf 195719848542276) (lf 195719848542276)) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3178845) (lf 548871) (lf 548871)) (node (lf 10625756967207516209168) (lf 8412580083304722071596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97322144410151951708749891) (lf 1103490773510832196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643271) (lf 7969741125347505913888) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 7379562420672666271798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 7231844327605877866504) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 7453376411968333201450) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 8634058116775067467840) (lf 11879702695) (lf 11879702695)) (node (lf 630857) (lf 7453151215494289850380) (lf 630857) (lf 630857)) (lf 17248821441)) (node (node (lf 1269787) (lf 1008900880973791272) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 1103472077786349576) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 7305793440084505690132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 128654404042796) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 5534653800828964536328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 8191246169420499304480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479126669) (lf 123154362794036) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 6494001586253917896712) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 1071984266475061296) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1117021359777448042) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 8634085142770878251080) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254343) (lf 7969732107153134878732) (lf 65426915254343) (lf 65426915254343)) (lf 3211529)) (node (node (lf 18143888236565) (lf 981890277923356712) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 134705744805900) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490649) (lf 6494001593950499291158) (lf 141302345490649) (lf 141302345490649)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 1008908577555300404) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 6493920521460625080328) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630361895557480490) (lf 7453277329477995986980) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385031) (lf 1026922978682372154) (lf 385031) (lf 385031)) (node (lf 1351106279510458380) (lf 8633977048683239768122) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 7969786148149640167432) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 1044943978355015748) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256632915856606773254) (lf 900805692213329948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 15435874390) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 891813890684928012) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3326223)) (node (node (lf 103914654638229) (lf 15704342568) (lf 103914654638229) (lf 103914654638229)) (node (lf 1532087) (lf 1103472079396962336) (lf 1532087) (lf 1532087)) (node (lf 7181459523) (lf 7305793441184017317910) (lf 7181459523) (lf 7181459523)) (lf 3522881))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 15033172020) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964805) (lf 7231799291609604079624) (lf 48933166964805) (lf 48933166964805)) (node (lf 1067481769849749676) (lf 882806693175001126) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433759) (lf 13690830859) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (node (lf 647239) (lf 1044943974328483848) (lf 647239) (lf 647239)) (lf 140753864851644)) (node (node (lf 10805747849) (lf 112160655638556) (lf 10805747849) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 136354877866086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 7305631310497920057364) (lf 122060489244826) (lf 122060489244826)) (lf 3326235)) (node (node (lf 10805829783) (lf 981879282806980652) (lf 10805829783) (lf 10805829783)) (node (lf 12953460897) (lf 1103490771497566246) (lf 12953460897) (lf 12953460897)) (node (lf 125909316706469) (lf 7305658335394219212826) (lf 125909316706469) (lf 125909316706469)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 12953329823) (lf 8043681230626878980140) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 1103500669249847366) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 7231916398394055458848) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 1026915282100977708) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 109963377180726) (lf 26940786647049) (lf 26940786647049)) (node (lf 972888033719779464) (lf 8191075019440519381000) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 891813893100847152) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 125353386082390) (lf 11879587985) (lf 11879587985)) (node (lf 1433771) (lf 13422477384) (lf 1433771) (lf 1433771)) (node (lf 12396644405983100600336) (lf 8781316788803793485836) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 105557411659816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627285393434) (lf 134702523547656) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321423) (lf 8191246162823429537812) (lf 15101321423) (lf 15101321423)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8486484153190006341676) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 6124949611188743929864) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 6494001601647080685604) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 136348502523956) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 1026920777310191670) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 7453232278088559411208) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 972886383511928902) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 864776894657396764) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 125358016593996) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 6494019602851450667020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326217)) (node (node (lf 1946378261) (lf 1116998268757737512) (lf 1946378261) (lf 1946378261)) (node (lf 12953559197) (lf 1103478675661520916) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 1044926383081701398) (lf 140752589668568) (lf 140752589668568)) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 105558888153140) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 7453151213295266594824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 972878685588357156) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 8412634134196832010298) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167947789) (lf 909828288926007304) (lf 5167947789) (lf 5167947789)) (node (lf 141303956185273) (lf 1044946177512521798) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84023517546408279781031942) (lf 1008892084880834588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 7969876222341210996748) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 846764701413228692) (lf 1008926169741606952) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1499295) (lf 1103503965234642976) (lf 1499295) (lf 1499295)) (node (lf 15369789603) (lf 7969885235038023893014) (lf 15369789603) (lf 15369789603)) (lf 3195205))) (node (node (node (lf 1368199) (lf 9060122664) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 16643981364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1044917586049024008) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927759) (lf 999900283486847014) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1138774) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 8043699256020504772672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1044953869933281288) (lf 6375989323) (lf 6375989323)) (lf 2105583)) (node (node (lf 14563844233) (lf 125354795368476) (lf 14563844233) (lf 14563844233)) (node (lf 101717107859607) (lf 1035947767908483158) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 6494001592850987663380) (lf 794715) (lf 794715)) (lf 3277089)) (node (node (lf 1302683) (lf 1116987273641361452) (lf 1302683) (lf 1302683)) (node (lf 106115557171361) (lf 1103478677137915946) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497435301) (lf 891813891624452122) (lf 130307497435301) (lf 130307497435301)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 8043699245025388494892) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 134705745313866) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 891813892027105312) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 109960223064116) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 6493992579054663139336) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023651) (lf 1071957878195994672) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 126457259802696) (lf 1958063) (lf 1958063)) (node (lf 5839151123) (lf 8781325796003048243212) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 120407060603027) (lf 119852807651368) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107355) (lf 1103500665089097736) (lf 12685107355) (lf 12685107355)) (node (lf 1008928926708908190) (lf 7305604289999667413014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8486511174787770613804) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 7231754255613330292744) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542600) (lf 7969741127546529169444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 100064618528822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 9150593966940080570422) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 8781397851398063046664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040055) (lf 127556906319946) (lf 2040055) (lf 2040055))) (node (node (lf 1243008891726479364) (lf 6715389547731715719196) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 864788446912544912) (lf 981896874993303628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 8781415867995595816972) (lf 53332287348809) (lf 53332287348809)) (lf 3260685)) (node (node (lf 1946329101) (lf 1008918473160097832) (lf 1946329101) (lf 1946329101)) (node (lf 12953542831) (lf 1103472078725873686) (lf 12953542831) (lf 12953542831)) (node (lf 140752589619360) (lf 8781415873493153955862) (lf 140752589619360) (lf 140752589619360)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 981894675969933364) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 8781316786604770230280) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062978719843958954) (lf 828755801064947750) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 1035933476472012864) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1071957875511640072) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445854497302812229816) (lf 1044953874362466378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659209) (lf 7379517370382741323804) (lf 10134659209) (lf 10134659209)) (node (lf 169328347856916) (lf 125359358771296) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586587) (lf 1044953870201716748) (lf 6107586587) (lf 6107586587)) (lf 3227927)) (node (node (lf 1302559) (lf 1117012562409111592) (lf 1302559) (lf 1302559)) (node (lf 21475368992) (lf 134702523777060) (lf 21475368992) (lf 21475368992)) (node (lf 15772442819) (lf 1044953870872805398) (lf 15772442819) (lf 15772442819)) (lf 3162439))) (node (node (node (lf 9740061023700435124228) (lf 5771689995) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 1117012562409111604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 7231817306008113594376) (lf 5973286921) (lf 5973286921)) (node (lf 131407411994831) (lf 7969885243834116915238) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139277) (lf 15033524320) (lf 139277) (lf 139277)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (lf 2023647)) (node (node (lf 14564139169) (lf 981870486714236956) (lf 14564139169) (lf 14564139169)) (node (lf 12282290327) (lf 9150612001129799385178) (lf 12282290327) (lf 12282290327)) (node (lf 794653) (lf 7305676346494193844244) (lf 794653) (lf 794653)) (lf 3227941)) (node (node (lf 1826975) (lf 7379535393577343860780) (lf 1826975) (lf 1826975)) (node (lf 141300197695649) (lf 1103490772168654896) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074083391570215076) (lf 1044943975536443418) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 10625756950164884652048) (lf 105564659515436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 134703463465030) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 6494001599448057430048) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13490004101) (lf 94567060111404) (lf 13490004101) (lf 13490004101)) (node (lf 1035923583015338118) (lf 102266795671606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 6125039683181291503624) (lf 119310502125705) (lf 119310502125705)) (node (lf 1076488969238724782) (lf 7969786166841337839658) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 270353) (lf 15704342539) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 981890277923536960) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 828743704692031500) (lf 16040714439) (lf 16040714439)) (lf 2105537)) (node (node (lf 972878684649324680) (lf 918828887084204072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 1103458883646619656) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 882806691967041556) (lf 53332690001951) (lf 53332690001951)) (lf 3227943))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 123156845821996) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 134705745477726) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 1044942876427452448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 1138740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 7969732104954111623176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 8781541988576371720240) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 8486484168583169130568) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587207) (lf 8191075021639542636556) (lf 48934106587207) (lf 48934106587207)) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 1008908577555300392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550758555) (lf 1103473177566429196) (lf 12550758555) (lf 12550758555)) (node (lf 794713) (lf 6493992586751244533782) (lf 794713) (lf 794713)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 900822184887795764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 5903624711100845686792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 109963645616186) (lf 24741897609229) (lf 24741897609229)) (node (lf 630859) (lf 7231916385199915925512) (lf 630859) (lf 630859)) (node (lf 16577781943) (lf 7453376426261984362564) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 819740897712701468) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 14630469718) (lf 3959857203) (lf 3959857203)) (node (lf 1549291054346977352) (lf 1044931879968833548) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244303)) (node (node (lf 103914386186389) (lf 15033172008) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581215) (lf 1103503964563554326) (lf 1581215) (lf 1581215)) (node (lf 6778806307) (lf 8781442895090918227990) (lf 6778806307) (lf 6778806307)) (lf 3408193))) (node (node (node (lf 1105927) (lf 9060401163) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 1026932871938015284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 6272568599774962565128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7969786164642314584102) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 1026930675263766600) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8265123232001670463546) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131000460) (lf 7453376393276635529224) (lf 129756131000460) (lf 129756131000460)) (lf 2007277)) (node (node (lf 12416376969) (lf 8043618171436002656284) (lf 12416376969) (lf 12416376969)) (node (lf 65424633159703) (lf 128658162139236) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 7305604288900155785236) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 6375596059) (lf 837764092583641132) (lf 6375596059) (lf 6375596059)) (node (lf 12953559201) (lf 1103478676869480486) (lf 12953559201) (lf 12953559201)) (node (lf 195719848542244) (lf 7305631313796454940698) (lf 195719848542244) (lf 195719848542244)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 9150449846254446313516) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 1103500669115629636) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 6494019613846566944800) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 7305631303900850290696) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 8781541985277836836906) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 119855827861590) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 9150566950839874437184) (lf 1450159) (lf 1450159)) (node (lf 794701) (lf 7969660049559096819724) (lf 794701) (lf 794701)) (lf 3162371)) (node (node (lf 50031738724379) (lf 1026915279751708712) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 1103473177297993736) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393488019486) (lf 7969876226739257507860) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408169))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 5682227753418909384712) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 1044943975939096608) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 125353386082356) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 136351656640566) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 828753600028393480) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023543) (lf 891820490707484740) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 774704900767809564) (lf 12013723795) (lf 12013723795)) (node (lf 4362477609) (lf 13690912844) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 1044925282898968588) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 18143888236557) (lf 1008911876090232872) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 1103512759985618956) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179297) (lf 828753600967917590) (lf 123710025179297) (lf 123710025179297)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 1026922976333217844) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 828743704423596040) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 7969786163542802956324) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 1026922976333217803) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 112162668904506) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 630853) (lf 1044931879700398088) (lf 630853) (lf 630853)) (node (lf 206716307161176) (lf 8781541999571487998020) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777031044682629126) (lf 10469408796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 15704342614) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930377) (lf 972878683977744396) (lf 136904298930377) (lf 136904298930377)) (lf 3178773)) (node (node (lf 103914654638221) (lf 16643981352) (lf 103914654638221) (lf 103914654638221)) (node (lf 1532079) (lf 1103478676466827296) (lf 1532079) (lf 1532079)) (node (lf 15504023779) (lf 1044942875756363798) (lf 15504023779) (lf 15504023779)) (lf 3547567))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 15301640244) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 7305586267904576503816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 891813892429758502) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 13691347020) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 8043681241621995257920) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 8781541966586139164680) (lf 778319) (lf 778319)) (lf 17249001711)) (node (node (lf 12416458901) (lf 10469687324) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 136355146301546) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 6125057704176870785044) (lf 122060489179290) (lf 122060489179290)) (lf 3178785)) (node (node (lf 1319071) (lf 1008900880973856812) (lf 1319071) (lf 1319071)) (node (lf 17248559281) (lf 1103492970520854566) (lf 17248559281) (lf 17248559281)) (node (lf 130307766132933) (lf 7305676349792728727578) (lf 130307766132933) (lf 130307766132933)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 8265042159511796252716) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 1103503967784779846) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7305703374689027883040) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155211) (lf 1116987274648551468) (lf 1155211) (lf 1155211)) (node (lf 1333091880732508196) (lf 8043681236124437119030) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044945627757707400) (lf 1044923083607244808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007267) (lf 909828291610361904) (lf 2007267) (lf 2007267))) (node (node (lf 792721505079361672) (lf 126452897726550) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 102815008792731) (lf 112155286732840) (lf 102815008792731) (lf 102815008792731)) (node (lf 172627285327898) (lf 1103489669972656136) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101321375) (lf 1044943975133790228) (lf 15101321375) (lf 15101321375)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 8634058105779951190060) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 6272523563778688778248) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 864791193073483830) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 8265123229802647207990) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 7969741112153366380552) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 999907981276201030) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 10469310492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 126457528238156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 7305676342096147333132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 18143888187405) (lf 13422362664) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1103490770289606676) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 6494019608349008805910) (lf 123709958062240) (lf 123709958062240)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 981890277923356724) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 7969660047360073564168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 127555698196516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 12482953274) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 972878683709308936) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835801273) (lf 1044953874094030918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 1026906483658752028) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 7969885229540465754124) (lf 136354476007624) (lf 136354476007624)) (lf 3326229)) (node (node (lf 846764701413228684) (lf 1026940568519524392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864793395251757214) (lf 134705744969760) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15772475619) (lf 1044943975268007958) (lf 15772475619) (lf 15772475619)) (lf 3227973))) (node (node (node (lf 1630343) (lf 109960223064104) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 119852807929908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 5903651732698609958920) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 127555698212902) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 8265060184905422045248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 8781623031379431981064) (lf 7449731147) (lf 7449731147)) (lf 2105567)) (node (node (lf 14564139157) (lf 126454307012636) (lf 14564139157) (lf 14564139157)) (node (lf 12282388647) (lf 1053962166686400598) (lf 12282388647) (lf 12282388647)) (node (lf 745549) (lf 828753600833699860) (lf 745549) (lf 745549)) (lf 3326241)) (node (node (lf 14966579355) (lf 7379517379178834346028) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 134705745051690) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041039229124) (lf 127555698114586) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 8265060173910305767468) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1103512764146368586) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 127555698163744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 109960491499572) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8043699250522946633782) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 828752500516749320) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7305793455477668479024) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 1026943869403299936) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (node (lf 12470404365078690807826) (lf 828747003226963980) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3326211)) (node (node (lf 120409073885339) (lf 123151745187880) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648939) (lf 134705744773128) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1044919786011836438) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 7305541231908302716936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117020816129425608) (lf 1044926384021225508) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980976582794) (lf 100061329932299) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695749628042) (lf 7379562422871689527354) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 6494019600652427411464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712130791) (lf 127557845844056) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022085866012676) (lf 7379472334386467536924) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105564995960976) (lf 1008918473160179788) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 828759097855049740) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 88521223397525) (lf 1053954470104891432) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953542815) (lf 1103478675795738646) (lf 12953542815) (lf 12953542815)) (node (lf 1859683) (lf 7231916392896497319958) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 1008916274136809524) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 5682272789415183171592) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 828759099599880230) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 918844280247222279) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 126456320278586) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756131049668) (lf 7305793433487435923464) (lf 129756131049668) (lf 129756131049668)) (node (lf 9187586568371679461560) (lf 1044957173836922968) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416376981) (lf 100066027552796) (lf 12416376981) (lf 12416376981)) (node (lf 1387137825643986964) (lf 126458870415456) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107521051) (lf 6493929535256949604372) (lf 6107521051) (lf 6107521051)) (lf 3277079)) (node (node (lf 2214846491) (lf 1026943867054456872) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1103490771363348516) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 1044957169407737878) (lf 15772442787) (lf 15772442787)) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 123154362794024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 1026943867054456884) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502125765) (lf 7305604282303086018568) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 1044943976341749798) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 15301927012) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (lf 1958111)) (node (node (lf 14564139145) (lf 9150566931048665137180) (lf 14564139145) (lf 14564139145)) (node (lf 16577388711) (lf 9150621008329054142554) (lf 16577388711) (lf 16577388711)) (node (lf 630813) (lf 8781415872393642328084) (lf 630813) (lf 630813)) (lf 3260709)) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 1103492971191943216) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074085041038983332) (lf 1044953871141240858) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p35216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab42ff45fb8d5a17ea2fec6ad0bf9022e038808a8db71aac36d46dd8d561b72775c0991dd5069604c81a4834702640d1446380ee118a232c07708c93c6e20b8f1aa06b01547854ee380ea3b8a819c7050dd940c633386ec9fb73f6c03e502f812204740d68190a05b177401c502b8f661e8e42087a29f4f04047d347a98cd60bca3cbc7a90f2d3bbe38683b31ddd3f3e33584de8e8717cc22140d581aa16943a1885b0ede0cb41054fbf81223efa233c07708cd3efe0ca82a50ed73f3c3b547ef8f861fba7d6c7370ecb216c3b2478b80363efc3c54f7f820a02547d685ab1efe1d0a814c11b0299409e17c9025821e0cfa811c2511de540860f680f2a03f00dc223501d846a099280dc23504c53bde04d8ef6a03301c402a808a81ab042427780d48e931d2406a4fad89d63eb280bc5510b794056244808a8f071e0c053501386220cfa3aac8350ea940463ee872aa01f01a404a871d1ff53dae1828f6a8fd721743f5500d81360c2c07944bf813a12fa805c06901aa1d0c42d872b0102001c7b6500980d240227c9c0d51f26053a804c07f00121142260c09d0981401e03a830d01e5401623c8514a007037c078833a9fef3fdc2605001807a029a7ffc0df067d3fee275806908163fea7fec0691ff711cc22947478e8e03527fcc78301453fde01580f28e8f1d1c39780808e9b1d3406a4ff580d2053a7f9c64709513fc639787f49fdf1d0c06a4f6d9eda09da423c85f108e1a4a7f6c40f08813fae0348291008201f27f4cf8b01093e5607f8293060200527bdc3d9067d00560348f95102e1e2c13a8015000e3dea7cac0690e661d847ca4fe785820cda7c0c01b01aa3e04389479d902e1e723ebc84d0fad3f9611b82f68fcf1f0c3f34fe387d20cfa3c1c78301a93f8602d82dd1fbf08dc12f47458e8a0352781c0d50a2a3c0c3a14fdd9f820f827edcfb104093f6611a8f889faf01a407b80a300fe3f56397873a907f01d441f4fcd81da3f32150c09305411ebe42f87ae9fa70ca41f04fd18f9a1b443e788588f7f217c3df4fcf906a1e6a7e6c0db067d3f2e1a38f5c9f93045419f4fc78ff21f0c3a04fc5861a0cfa7d2c097021e0b9c7d24fc3844e16f27e0c8530f913efe40b871a9f7b1ecc3c8c8410f213da606a8f6900fd20fe186883e9f770cbc1ed485390aa214a3a5c74b01a93ee61a3835c8f7b0f6c394c7290f793ede1a3835a8ea31d4442e872c9f6b0d1c1ca87bd10c2213c366472182161c827d9c23504bd3d3e1a38f4e8f2b216c3ca4787909a1e1a7d8c7730e5f21343974fa780da0a4c7d34faf80d603547c981549f5b042406a4f4f86b63d3c1ca4fab90c21ef27d4cf5b0d993e9e01f807c8f5f1ebc1ad473990ba1ce27b8c6931ee220727d2c05b01713e5e049806d04663e5c1518fa38f0a3e8642e87969f3f088c2004f9d80da3e5a7c8c1df035e035405287838e86216c39b4721812e014405c471d8fce0354390874c8e231e0c3c587110e3a1cac3f28f909f371d1c06a4f919f2202027ccc0d508a61d1c3f0c84d0fc13e5e11982769f2b01f4002814c8f5321743d447198e3203523aec84d0eb93e4e3ae884d0e8d1c6638c87488f571c743d54f918012114a3acc85b0eb13e3e035804101fe3e3603e8f8b81aa3da67b4872a9f130c6403a837105091d7e41a876a8e331c643af814c9eef3ddc3c14f8783ca05327c2c63304c93e0e42d87828ecf21743b347dd90b61f727c0c85d0e893dfe3888f7d8ede081a0d3c099034d1e263af88350f113dee0a6807d1ef31d647bbc85b0e553dd63b88f7390ba1d427b8c861108909a604d82689e33027478c4f6f8e3a1e2a416c85f10593db63c580d50e3a1d2a134c31505750986130802304d106a604c81a89ed708cc13a41a9825a06a23d3c33101aa1e9c7b4c85b0e853d9e03a8319107f08d414247258e4a20fa7b2c5830b753d8e03b840f08c53d86012803704bd1eee04c81a88e4f1c9c3dd4f4f9e9e1ef2120c23f04821aa27a3c3b51e8d3d7e05684e69e9b3d343de4f5d86ba3d6e4288f5990be1eba391c8530e461f241ed4f57863e0f6a29ac6b7089e14d27aacf1d00711ca639487c49ea70f741b58f518f8a1ede43087b69e9f21843d64f4d90c2213a7a5c2230b791ff643087fc8f6321543d84f49815a08840eb4f47843e02b40eb4f458d2e3be27a1c315056d3d0618982b89e7f10a400d87d310b61c3a79ec663096a137a79dc7030db53ce6010803508813cde1d5809b046e0c5415c4f01882e3c0279ac09d09fe105c2604f33875e0eaa798c0db01be1672797c7071e5b0ecc3764f2b88e233b222fc07708bd3ca60048005000213b4238852f08a2053c793c7e31e4b20d43af4f2388c23c8630686170d513c7e07280eb00713c7611c823b0d513c6e03b84ff08bd3c6628084c09e2f01dc36c86bf08cd3c5628480f29e2707c42ce46df8d7e1b7a788c0350289203e42d880e9e1f1aac35e86dc9e1b03b41154f0b80e2044c0454f0980e2123c0454f07822a0fe419f4f058a2a1f74781c85b0fe13c0604e84ff09753bfe33586991dfb0edc3764efb8d323be61da86ec9def0c5c15d4ef5847a0ada779c6cd0bce3bc6428881f90be207a777c66b0dd93bb6095813503a93bae09a81a49dd31ad43674ee78d9e1a3c1ad4ee5869a0e4a771c23d06260a32770c32d0595) (ReplayFast.packedGroup 6 0x13fc224512983ea0e9c18a83d6a24f0e9c7a1512585d60d0608780bc86730d0406e8338a2471ec43e45121816e076a88fc5c10bcd447638586eca2370e3436e4449882e118221fc43f004a112288cc05d09b2445e2088440a22b02dc0cf81d8a2271c342da51118d4617e42fb806308261102887c2af1e65443605784e2a217174432b5109896a15aa883c19f0ad944162ea8038a20710dc27351018d5a40c287fc5d50ba600e287ec3af0dd943ee7e083dca1f3088410980f2a1ef0cb416650f5855e1962879c17703a943c61a38398a1df08dc15c50ed812a024c875482f90a620ba875c5c30c9943a603687e50fc23dbc7cd801104ed439e04b810d01e54396010825ea1c7025c0eb50e1881e11fc22f5085840a421405150df80ba02ea86ec4bf0982104427350db80be099286cc7390fbd435e22990110101434e022806b01f2434c42290d58eb21cda869c1b7014543463568264a19f175c32b50cd808611bc22990cba02201fa864c0510175431e0f9812d0345431633584e4a18715442db50c1861e0cea85fc0a3210a081a7c7c1131e13015c7844f4f85263e3c1828233007e3e9c08d872b0e5a1e547b982a51e9e04fa85ec5f3088d42ee07e804909a2029a840c661210142e60d181a7026a15aa85bc0550922022a3c5c78b04ed42d60208080a05b177c816461f806a04a409584670c37186c30f86a8a1670c3c19e441b8836106435443ff9eee09da1fbc3ff07ee1bb2858c3e5067942be187811507da0cda856c22f1fd642ae7bb8274a153120423050a789de206a852c07303f203ca851c5f30c8542861f986eca13f00f423c84d100fe42767ea80a4a137198c32e4f519ea20f6a84cc5d10bed425e0fc830f07d20dcc1eb502180e6408284ac5590329424e0fe83d6a1230c3c19f43bf877e03ca78ac1fd1e291df611882a30efa0962847c5d70cb942362d58514a11710142285089806a117a843c207014a421639c87708fa31414233440d881a1f4278ac31d1e29420e2828464a103174432e507f8ea61cea83ecff10a2941ee7d88206a0f3103c83bc50508bd41d63b28192a0e70d1c1c950718c0218f2837c4d1014941b61b183d6a0d7199c2715069806e0992833c35b20cb3d64831c7c707b541862d58206a0bf120422f505d8c26119a82dc5f320091e260a7878904f941660a78f250e2d0bbe17782ed0dd9415e36b86010c814156207845ea0a711f404250518faa130c21541558a6205527bec81b1ef9413e0d58144a09b1bdc376504b83fa1672824d00f07ad411e09e90458eaa1c5a821c40f08cd4106014825e9f6b1e1c7da503f8722064281ecf1d04cd40ee3978080a053141c2078460a02b1c7c3d6500f863a1c0217ac40508a50bc617a86eb05e108ee12f823b0cb940162078481088940063f885149ffb198c37647ff8be61112349c7ff0d253fd609181df0e761cdc39e875d0eca1dd40a68191040a0d8c1c883d907ad3db60518f6d0e753fce39780849fdf103c2224415882a104c3544fd780b60bbc26e80bc9f6b079c2778f9a9f2f079c40d4f9580fa3de481c4f918daa0e3a787c7031e1d3e3e08082ff00820b0c11882a30f323db6397807c8efb1df43cc4f2b8dae190206ac10901a93c460128f108f07023c3c14f2380da3db278bc6b51f69218607c8f9090bf01dc791485d89e6403a388c06f0e21216e0f08f8e90ab040c802484d812a3fca425c08f1fad21263558f16908b0784814484180ee405241bc1e11fe920d60f08f94906713b47fe4831811e4002415c3051f2d20a623e8f2a810301a4040407d80d201f2041c069010501fe034807e810b01a404241918122064213ac06d04e9029e04780a68547024c15141938122064a0cac0910329114e03784528147023c05144a5812a1292228c06f08a1115e037845688ab01bc22a427980da09e213ec06d04f909de036827684f701b413d415580d605520a7c06b029d0546035815082a701ac0a9414d80d60532251c0950945129e04a84a6814b023c05240a9811e02a2152c093054912a604a84a890432154410479f90be1e7a38ac84d0e29201642688048efb21343be4753909a1d4a40dc85b1fdd1c3e42d870e8fd3216c41947cf90b61fa23e6c7cf0f991ed63e787b48f4b1f3c3d247938f9e1e4a3ffc81b0ffd1036420840c904f21044184823908220a240cc84110451c7e430871e902f2184415481590c2209a3e1c7c31031202e3e1880a8ff31f0c3fc47db8f861f6a406c817106d1e0640b87808a3f20d428f4807906a20523fdc835100d1dd641a87748e27217438947d590ba1f523bdc85d0ef51a4e42586928fa32124349471f908a1a4a2c0c80d0b01147e3fd851e881b1f44206401b8e3e006a38dc71b00351c5e38b801a8e2b1c5400d47138e26006a387c70f00353f6e07f80691fb53dae0368f6aa073048c7c3c06b1f0d40be0ef902e9e83026c7a04f4381363d0a79dc6ab1e751b7e35586dea06f018c78444bb813a12ea060c097018102f604b80bc8bf31ab42fc428580ea0a1225ec09d09790a3603a828c851301d4144428780ea0a1a145c07505150afe04d82be856f026c15b42b981360ae215dc09b05753bd604d8ef4857b026c15e46d98d561b62230c07708c1056603981588177025c05d40b9812e02e205fc097017d17de35685f68bff)) (q (ReplayFast.packedGroup 6 0x238403a8071005600748e88caf19a211141e188d2a3a301dc038846b19a5314603b8c5108e611e46c64c5180ee01c4629846b18a146e6924887891bb11cc23c8eae91a72374469887ea19b00ac00e85ef0889249e360838923a122de8dc82648a93152478786bd071a0e2c38186d9116e21e2469c6370a2221da45bc07700ea007401488b711a611cc73e88dd0522099472d48d381d2036403a8071003a00a465b88dd04ca249a45bc0e901b201d4038801d0052234c13288b7196e249e653828f2495234e07480d900ea237431b88d3067e0cbc73348b781d2036403a801d0052099445b8e3d052a493245bc0e901b20a44149833f1c9d15262a48878916718d424d45498a920e3478745498a9221ee360838b0e061b722a4c07700e200740148549219a126c31b863504ca22cc49388b704a20364074833f00ee01cc7258da70a5e21ea833c34520cd43362a480e901b201dc038801d00524334132925908e211f4651828f067e332292cd0cd11a6227447288b911ce16ac1a2825106b63d643e39247865e0f82866c07700e2237441488b904e623a435f923291bb18c446e8511248d36962978da491b3101486645498d9203a406c807700ea01cc038801d0052496424d863704ca0cfc92d854918ca32b429788d88a93496c276925700ea01cc081925d1b4a14bc2a487fb2011497603a8073052a01046d6807f0a5e1cc43fd8548a4b701dc03a8071196638e671c82951cc54966470925780ee01d4038925588e211f4659523584a238d246ec6310c6e48d245bc8b704e60cbc46e48b7865e22da493c8c304e6249a459c89b04e622ca929c28f05223332928d11f249f46cc1ad524d867e399a925c33f1999492648182731175491e4608273124149163ea8428a4872304490827310fd236619788d890f7245c45e827310f549062aa88e0a47f0f6444a4ccf851e333a890c3b7224148f60cf81d4a477113c43d489581d2036419f488785a60cda43ac875110e09341288894a4730a4c1488e46a46f21dc91ac8b904e623a2919c07700ea48c62e7862aa45f00740148264a3371ba48cd522d80460a12804c7310fc611cc80447118e2209da7a9c1e51ea5485e35186a7048d3eb607e81e7036615848378fad242d48ae202846d08a148a61179227861209da81dc51520761fd2912c7d70fd9488e2838460a443175c32f521f8c32460290ec67d0bae189290dc4d92433104425d5217823a06cc0c945658aca1eea90ac2410509484e05c921187621bb2907c5610329483620f86a8a417159c7805209860a09f2903c061088d4816085808aa40743ec3685201845216ea8ffc3b723fb075c0ed81270f7547ee281864f083e12f28fcd0f90b7522be0c6839490eb21d4440824d115d21d612a824f10e947de03a8287005e03ca8fac851103e17928f9c3ad0dd947c63618700a3df1ac43654f2d8e1a3cb28f6c5c30bc947ae21385e486bf47ac40c85e70d1a1a443668f5b06bd47ae3d9885706be47a634786cca3cf07bc8a651e5896a13928e6c5cf2399478e2e882a90cb1478633885c90c91477e1db866b016e0bda8eec0ad1e921bac27151db886610ec01c51d980ba0302847c09d0136423a8ebc3b32371475672e8e710c8e39e28e9c8211079474638586daa39f1ec41ad43ff87fe02028e6c6330bed472e04e80990add4726182881aa38f102c7c051c3813a025c018801f238641ae04e809720d5470e22284e0a343154c36e486fa386468443788fd0af2469447c51c5813a025c33184e2a38715f48d0886ea3830d748dfc7b510b21b3a8dec3b323771ab48dcc6690dd946de04b809b05ee0bc43348de2a36b179c8d9c8190f6546c642886cca35f0d141ae51ad812e02640ec51a3876a025c04c91a2a35709348d4c3451f520d6a8d3c7b11f6d469604e80990b2615ba8d1c22303ad46861da80970132086c0eb519f803e00bc12f460b8c161aa28cec3b3012e007c04d802f1e5e466e86882f8a32f038c8cb51998b86179a8cbc0d7067d378e00f802f04c91c9e1b587270d99359635a91969a3f025c04c8de31a3e06dc6b2519786d61b3c393c72710b1465601e807f1faa20c28c9c0970132464610e81d6a31f038c06b833aa31b0c4c11e8286a3170c348c0518980ba02f28c3c9c91372109c4db518584860914354518381260bfc3a55181846a0a1a854c40f215145fe27b840b0c0a115a8bec1231f2545ee04a84f510353b4676885a10b563892768ced10b4a388a8bcc10f05ae02f28bbc1f5074e068a8bac11522e707bc0795171822a45be0f880f2a2db141c232516b86160cea8b4c30b05a6459e11b82b6a2cb387474a8ee783de0c3c1f683d68f930f743e387c91eb2214c77351638bd2458677886cca2bf453407980990755457626484c51a11456e417864aa2b31a2c3928856a197432c22851578cbe198c25d5155807a454e26480a4a2a31584251419183ca048c0c8514f809a04f28a6c09b062a03ca8a5c6630cb1452618c8284a28f11ec8a2c75100fd450e08d812319f51d463a8813ca28304cc3dd4f9380d63e4a89fc2c504660a8289ec063227717cc132513980c600e289bc7050e0144d62ec91338d8e1aa2898c335076619ac05782f68f2f0bfc1988797054144be17f823105860a8a896c0f101be0a1c011808aa25707cc09681588893) (q (ReplayFast.packedGroup 6 0x35e61808d7898a301cc038846b18d918b606a862d02ee31426bcc305197d35ce83d807c98bb11e462e4d618592029a62ec07701aa11cc757862d02ee363262ac5cf0bed314e42b86d0989f162c3e1876281ab11a4015801d0882313c316817701a9311e03a8071020e321a2c7c7e3100e163a622d27307f722540e3c3fb214103560e380d509f2313c316807300e211cc622853118a616940be8c4698a701c462a851318a5315604780951856136462a4c5380e231740398c4503d2019c3a687c30b1d0356627862d038e362428880771b2e11a40be8d6d250201dc0398d6100e2314c71581e9020601d46bc80670986035468584d91b2245ec39587ff1fd635ca06ac07700e635840388c531c5607a4277810300ce023c01e87490f061dd406a820b247e360a827c22f04e938ae03a80771af20c046c183e91129362662781770c59324e14f8ee49917039c01387bb07620692627c1c7192601c4316858308e6313c0b88c8b0b4a362438285ba9b1301c403992a318d5324e31681c700ee36240b88e1d0b4a01c403b8cd3209e3872481c6b30d9d18b60e38583250a4a54481862d1c564aac64992ad8e0a16d2649c16f19254aae2388e2b80ee01c42c1807319d231bc2d0852b2556244a316d29508e611f403b8bb71afa160c03980291d46375423c84ef05260c04764862d1ace4aac0b78e2b0b4a21a442d52ab82de16da7aecf5d0d994a9e08082930602206c7c9872b000a01f2942d285120701dc481847308fa364a481c07700e2240c6295285a50a4a541f9c3f311294a16942929580ee4a54239847d1d694a66239847125314a160e3928507f62252950cecd08f63b5a942c46900ee4a8463d92a725094aa623784751da54a9e23992a588f23032950c5830dda05bc2dc8895254211cc2388c9380e601c46498c730b4a4a8e2988912a54311a403b92a1176e0e3493952a180ee01cc0388c8f19d216ac637852b12254a660388cf4838f4a6423981c6a52f08cc79145eba36617a20e3c5eb23a2071c94c870508fa01dc94b8eb4a53f0c147ce529d865a235294dc31f0526496a94cc1c723a217ac94a8705252f05bc2de529580ee01c4669847119ad4a4e63f9291875e068a944cced08da3392942c07700e22e745cc846d172d42c635e86d89f5307841054cab80ea01c418082ff195533867d491ae98f700ac00e86ad0889071e94285eb00e2071c0bb8cd8838f17ac8e892852512144423480e901b201d403980710b5e16b42358177195e31ac5ca8cd119164a2c37681c718f6048c67083050602330466282d521613386235807119a211a4015801d0882130c4328075195e336c3ff8c9f045e041c0398c6b03c213b407480d900ce206c7c9876f089e082c79183d9051e0cfc66245f189da01c403392911986024c182881b0e6e4a4c32180eb01b201c4015801d0cce19a42f880bd097a328461e8ce1058e1324053529181d200a494882b92527198432152918cd2190a947c0e901b20cea944d2850bd601dc038817719a54a168e885eb0a2201dc94285af251205dc46e904f803a11a407f807700ea01cc01384731b923ae473781e10ffe394c7f587310eea413c103528da37e3ee2945c02b003a11143338440a51301dc0bb84731c394a1e2398e20a50b01dc23981771d6d4a0e674925788f23b22866c3b711253f8e4288d959eb246ba6bec07700ea495c73e4d6788fa396a5dbc47d1dad17ae28885eb176e01dc0388c531b2e314403a8d7908d21ffc7f18d72976f17ac03b807118a6365c23e8d93020631445db8d9500e6358403a8d790a2211a406c802b003a16bc2d68d6d03c21ffc86684451ae61bb42f18041045e0a447f5872d0e621dec3ba8259040e082c16081ab07b20ee405c8d0b035e0b1c6b383a11af94a06628846924ff00ac00e84408bd711cc2f5527d852621fa7f1c29110fd31760388075189603a406c83011fc6313262dc6cb18b31c7c427490388e2315a2f5c07100ea312c62c846900ee00ac00e8c5118b611142f586ff18ba1814481927b8d8618ba2f2c4230b7e17ac2f2891ea4f31f8c3f08f251f36003c0a752778b9e17e2667cccf197549d632186410b9e17f2939c0e901b2190c334833a90c3024443052718b821792316c5f321b518a6316869d0c511ffe015801d0ffd071e013801d038e0512937c5f3245d49b62f982e704c509be047803d014a1cec39b872f0eba206c03e826f029949ae0db907e9a4334846f381b31a4934860db81ad1a4149a6431881aa4cf12d432b42e985d20cda932c07500ee01c465983090dfe33ba931c66b016e139a930c4690a92155a92fc40b094545f60f2917ca4bb1ebc428525984a23eda7e5cfcb0da130be6178c31036631da617c1b7035a30ba83fc0a520fe04f2432c071011e02544328c3b09b23352926c8671f25492e36b887f11b603a406c807700e20cfc1978cc508e63a52924c8dd19a549060388cda98b701c462d50d78032001c86b4c7580e601c463a4c9780e2325a2a4d1d10a913cee35e8f3a8a9349042a4523d876248f2469c38d0e16234c35e86daa46f010c03f842b0faa1cb28e8c51111f5234e8e885490aaa01dc015801d11a618c422288dd11c1234e2a491d12492155403b802b003a0f0c469844511ba48da924c5490aaa01dc03a8e6f08e623828e8c5490aaa) (ReplayFast.packedGroup 6 0x3dc047846900ce00ac00e82a10f321e7439787150e7e3fac4188e050986109471787431c41080606a8077038e01d470583e301ce009c7d383010e561e5410081ab066234946909177034638441c8913e866303541f181c700ee387410081ab027201d47058fa70e561ccc3d5872d0ef63e0c1808293020200fc23480d9003a02e405d82c10cd60cc41ec8e2f00ea01dc7058bd100e201cc1b28e0505ba38440c190571f390d9616080e901ce08bc856825904ee0d8c2f1860107ae18e41d7826f8e061bb2100c077027201d47058fa70e5a1dec39c803f00ea01dc7058293020211a407480d9005600740148479250e38bc3ff8441088a381426185e3045e029412c8d2505820b0c05c8e11056e449c1d881d4838f03541f1803f08d201dc03a807301fe071c100826f03c236c46e084790a223e9c1498dcd1bae1cb4398877b0eea0834039807700ea36c4015801d0ffe11146d585e3045e0cb412c426f87c6035407f803f08d201dc03a84790a22081c3b9872f00fa33ac1378fa71cf61ffc73f426f80ee3a7c3ff8ea4840338ac28883e308fa11e413781c701aa03fc09c846901d2036403b80670056007410081e107d2081c3b983370eba4484422836308820e3c7648ecd0aa6492a100c07700e62f0c6ea82011bad09be0e3886a84031b5c62241c781aa06dc0d583e301fe01dc23480d900ea01cc033801d08f211f413781c7178637246d88d191b9a37546eb80bb01721b5c26c82c1188a374c6e08bcb012a13ac7d382930e561ccc40d87ab04020cc20e3c0270356039c06a83e308f209bc0d181b7038e01dc23480d900ea00741b28d7d1cde34cc73d8e7f017602e426e83a700ee01d45f686d7188a428c179436583c2035408d81ab004e0f8c23c826f08fa06b40db80ff007e01dc234806711a235346ac8bab1aae1b5c6228d4317963e9c41a872b0e5a0d9c1b2875922ee20dc69b80931e9e246c40d851b0942173420648d1838e0f8c03880d502720364039801d017602e433588d1030211a461f8c7b07f530fe03b92a507f5234661f8bcb01b2007405d80b90cd6039c01381a503460e4423c807709b2159c9528ecb0dda169427788d10e0a21a261fcbcb01ce009c0d1839100ee30fc28588d0987f024c04a83a71d192f2e03b802706020c148bb8e8491a3036400e80b90582078408d80ff007e01dc033881b0e8a1c643958fa100fa3e9c675826d187e0a84742426f835a06ac07f807701b201d40398067003a2f2c6908ded1bea36746fc80bb03c2136426e8dfb07f602542758df31f4e0c047c541c787c6035403b846901b201d4039801d0dd61b9437481c70b7609bc63781ab035a11e44688d211bda37e405d80b909b20b841768dfb1bea0fec6f78de9012a13ac6ce8ceb060a216a637c3e301aa071c37285bb10d609bc2cf80ff007e11a403b807308f22344637807d0e621dd410381e103be3672637c3b5076e03a406c8db891a31bac03b802b003a322c677856711a2354a137c6e5038e16ec37583e301aa04e423480e70056009c00e809f036e21ac1d881d30f76159c2718479088206dc07f807700ea01cc0338e7b1b9a3b1c08d81e1099213ac13741c79c5631bc06a813900ee071c0e98d2105d3144443841c78dd21b9437583e32142144443f8ceb038e0ba2637c3e300ee01d46778c6f1a661444695927d1a85484e07480e7073a0f5a695c07500ee34cc37486eb01d203640e3887f066e0a441728d2a9c57035409c807300e20602637c0d5036e33bc63783e3007e144471550418e72028a715c1e101fe03a406c90bf10e235cc16083b51b730cdc6478cea98df035403b80731b9234642888c6e99df039c06c8027003a072494880b898df1bac074807700e600a40db887107620edc15b88931b720b1416386e900ee323c6378e4a85d303a406c82e899d74a6c03b925b19a70a447254c8f803a4102637c0e901b2071c19b43e387c623ca1fac1b707e930fe06c801d05ba02e248dc09304661c4a1fac0f901490f8e06a807100ee01cc6378cd3027211a471583e319d214ac2a0847719d6337c91f85bd07ea323a468c4e308810fd693083f500e201dc0398c6f023603a40738067038631fc048921307ae0d8c2c992650dfe33bc46884f1039e1c6407e8c3e91a30e2c48d8873031e2342909c6eb00e201dc0398c6f02362e6406c801d07220ebc9098c3f008a06cc0c8813d0ea61da20e1c0e7004e070a930c07100ee01cc63780e7004e079463f81c383860e740d14c8f80ee01c45cc8c8ea47f01cc03885b10305323e94586ec87c701c403b8cd302fa323c1f14fad809a3eb2647c7051c550f8e06a807100ee334c715859f191e041c1f18b9908d2036400e86ed2516337c91f81ab036e30fc05d866b017148fe06a804d00e201dc083807318de0784715859f023640be10387730ea604f21f1c07100ee01cc63781e101d2039c033923f040e1dcc3b8875d0ece21141b183e307ae0e441ce902f18fd48fe03b8071036e30fc07380d900ee01c4013801d035606b494980b8a10f06dc84350a1803a00a4177825ea0f7011407c926a9c5701dc0388e2b24c233a2715c53d0a8236462a48924991b01dc0388c8d08d6323a663c07700e23176676846b19c930f62358c3c8c5b11ac66340d598ba035403b80710c5a334c6c4c46b19a1)))) (q (q (ReplayFast.packedGroup 6 0x32b2226c07100ea05f464381e10236009c226814f1f261d746558773040e06ac0d6917718f11136038807502fa321c2988cb9089a0c0c37f8cbc889b07842348c7b0236036403a807100ce007422687190416081c1b183d9035606b405d8c7924261374826453381aa070c1b3833107c60ff4073846918f605f408d807100ce4a2c2998c91192e17c404a840b0ffe0fec2278c851912012c117828f06021e2a299c46907fa00ac00e833123a2110406a81c307c6039c94584e30aa6167c2768c7b0a76046c03887c90a6214cc4328095012233cc64085ad19de1bb2432c10703c2046c033844d106b06e410345338386035408d83310a760d9c1fe84ed23a2154c234802b003a11043e4853302fa0c04184830501aa20d409c868b10761e7c0dc82cd10e6448444b4835a2b21b2a3e4c10703c2167c4338919029e1d747c987730602082c3a1c7230da117c6234928b09da31ec08d807100ce324464b809508161ffc1fd8c851912012c11781090602006c7c987e703d245fc64a86ff19311796261844081cf0ff4234802b003a110423483fd18f60d9c26b83fb07fa136423483e300ea01c4073808f186a30e462187ff18660a3c43140e787fa1364261833107c60d9c0be81c301aa04e40738071004e17946448c3109da325c08485f103d2079464a8c770ace322c0ed81a48be301140388075190e0c040338783059249bc64245e587fa1364261833107c60d9c0be80d50236070c073807500e2019c01381e10be230d461c84ed020e144418085e5089a14c41038c41035630bc316c567034917c60f080d5008a03e428890868bcb07840828f928b67097c2fe43fd83860f8c1fe80710b6618b4180833106ce05f46468105198e1b5c0f080d5023611a403385e5187a1d0c2358511041611340498003198617c47f092748e87070c276807107c616cc0e1862d06620d9c0be8c8d07b2179461e83fd060204140f080d501ce03640338027003a11ac2888743040e06ac0d680b918fa0b040d191770722330c11987ab85421e748c1474383c2046c03880670ee611343ae8093012221146618c7d0e7f0d8c89445e583860f8c1fe80710b6618b4180833106ce05f4646810503c2035408d8067011e06dc2268511040d11363b9876f0eba206c226814e8b670f8c198836702fa070c06a846900e2323466381e10dae49cc947889524ea0b041ec82e7187a01140db840d81f242121fec07500e211ac65843f78a4a1aa2198c1c308e6070c23880d5027201cc038818300e20fdc38285b50dfe0cc41fe8ccc86630cc41b343fd80e21a2467b43f786ce070c94c807107d607fc5ce8075196e11a4288854911b6249462288ad10fe333414787c886cf070c06a807300e2007401483e318d6046c23584ed248233441b381e90a62103466283f7008a012c61d926d193d0fde2f284c30b6601c41f1846901aa01cc635811b038613b42358cd106ce07a4298840d198a0ff43ad87391c56490403a8caf172a03a406c806725161ffc64f822f0e26102c66a84d907ee30ec07e8fe7014d179603883e308d2070c235927f19a116ce1f18071038611ac668846910ca130c93f440d80e201cc6358075195e0c04084924c86cf38ac1f18071038611ac6689241252a14ec03a8caf00ee01cc66c85af0a220d9c46086ff0dfa33741c286050d4a18bc49043678a9224940388cd900e631ac03a8caf00ee0d9c36588510dfe1bf440f8cdd0c0a24842f2862e87fb38ac1f18071038611ac6689241252a14ec06a807318d6046c03a8caf00ee0d9466c85af0a22152449286ff0dfa337430289210c5e1a942f283851032230442b83670d950f8e23981c286cb07a40e3c531029d070e03b83e306ca237403b83651d7201dc1b283e300ea39bc00e80290206070c3958feb2276394a0e1c36507c6035403980771b92046c23481c707fa040c39f85af1d6e07a427785b3180e07fc06c801d0eb21d940a683630e863a548b283ed0722103437681c307620ebc6fa80b9032206cc6a6474380ee01d4737806705260c04934473f86ca071c1fe853b0a921444492873f00ee3a540ff83ed11b60f7e7e883de8e7f0f8c03b83650a2201d493e8e6e87fb0354039836500e204e40c34365838e0f8c03b83310e7e0d9423e8ea286cb1cfc234836518f6071c06a83e3007e01dc06c802b003a04043a187ab1afa0a4c1808fa70e5a1dec9378d67045e42b41b1927f09ba11142f18259058202e40e786ed07fa3e423d5c077176d1d0e03b8bb7020200fc23480771afa0a4c7d3872d0e721dec9378d670e8611f46ab4743845e00ac00e87430592130c12c85e308851d0e03b8029014a029c0d98d6105820b146f491271c811cfe0be81c68b9b0b24051436587c601dc0e3817d06c9128619683e0884b11e4766440d81d20364015801d067a19ac334844286cb11f492b433187f22252100c1cf0dd9071e1f180d500ee071c70e82011c2e0cc494782eb00ee2f441fd433180ee01cc6d1811b00ea382c01f846900ce00ac00e8d25011e03dc19883650e76028c05282c10986323c7028feb045e1cb43898425088238821b2c0771a4a03dc03a8e0b08d21cbc7f58e051c5e1ffc23c8e20866301dc69280731b46046c01f81ab1a42009c07381a3072203a406c807707d245dc7088fe700ea01dc7058233060a) (ReplayFast.packedGroup 6 0x2c2a89fc5750af62bd288ec2551315354e1018d52a22b3bc4365510b827246ba4efc24d13bd44165ab8577166d43c65528575154d435e5128575144d433612682caa193146451150bf84aa317a85ed0bd0aea15e44b950bd96a615f44b850b18e461b32856d16123d9428618f8fc0a13f14645a8498584aa09444c24c5b868a316a843c10d0171318634a86970c49317e12689c898a33144630850318bd421640a884ea0df07fc1ee50578b821ac4779504d868a1ae438f503b8bfe17e421e9104a01309444c44e0b9c162d72623c3b1095a067c623856d0d461a9c79b85fd062a136415c81d71fa200a48f34fe78ad21aa27eec2551cff39fc7744f818762067c7c04fd1815a08640eb4fc183fe0f827d9c6bd0e013e9e35886cc9f3b09547c8c34506b5311e1d88c469f1710749064f818ada3de634c86ec9edb3d3c4b6857b12e53d3e2be857f16653d06579857f12d13bd629f896e9d9714fc5974ec9863e0bca763c24906b53ade1a791349d1b105c27f84bc9cff0d1492e4a8b9f720d741a28a8a9cf700d42604e5387663492726c0d511d5390618582be9c7300cc01a82bf01e213026e6c0ed01de3732717c18d21e138ae2ba8afc9bf300ac6fc4e218d561c243764e1d863e0f82708cfdd0d9d382e29f8b4a9c0b205c41c4dfb841e03ca6fcc0eb098137d620f84c09be71c148f84def8e0e1c020e1c5c90d62070a6f4c6c30b9e18ba6e9c41f082217da6e6c2bf006e13024abc6b112ae47826dcc437239936c60f9812d034936ae12485fc9b4749743684d7d8c62173c6be4c558c6231526cec5c3185935f635f86249ae71eb41ad4d678a7e150c58a4d61a2460f826a9c3e11f821b3269bc02504c90d7e128835e9a6700a407482be9a570cd417d4d258d564472690c44f0c0d346631a862699ef10dc2fe4cf38872139a677cfe31dd133ae87d8ee899b310f412e85fc99a710f4273489d81aa2272668c30b067d332e0c2848d0301238606a88e0998f14f45a74cc3847a0c4c15f4cbd824e051265ccbd70b4a309a5eac5a10b562f52658c38f181132b607f8d729957040c81d4c9980c642f264bc0f9217d3256026813e85c3041417043fd81f20ff2648c6e72335323e08190088c3f141c30f485d820621721d0c665074132360238d6099174aa49504c8183ce483a63ec0fd20dd31ee187917498f30ec488a4c7781fa427a426c4f71099212e01e884a8fff018c3ff478b89d61e2a63ac1f70c590fd602283f498e319948f1484580d62112420c113108120c607b883098df1984885456583ee15921b3c60f06cd31b638190b098d701449024c6786263bd2630c4bf097a00dc20e91070579317e37187010d3e0e9c2b647118c0a1c4262cc19f0add31463758c47833e31162b686a70755310e048809321e13106284831701e530fe61f8ca50526393261fc28f0522332a61ec50521c130ee12a82ce986b088c2dd4c318c621b6c36c86270c4a0c641b8850521c217ec617c235050930b612885e697a3093c88f4bcb861a0a2a5dbc033004209924abc82f0d9d250e2e886610bf124e68ab865892630404388492f9ef201fa48dc0551f65246628183170ca61a1a388d0d70e2123ee119920891a3017c0a248979d7a3b143238e8a884b11cc21248958d8e173c312487382260cfa438c3ab05a63cda414c871105233d2438c473176d173601e85cc90cf17a48e9868a8acb04d42b24865821643223ffc2d30be6098e11b82628f93176c01c478b880e131425147798c26488a2f8c23d1e81173607b8f6c8a6738e41498cd287f7198c2ee84b30cad0fce1f983fb127609444a143fb849a093c4ab43f3925e24e412a893087070274039838306f60904354841f00710f8e57e853f16090e8615782f286cf1a7434b86a304820c34143433180ba02e2174c091024607947c0420d8d6217048fa86cc839f23ec29f88f28387316436640e78c0a489a06ac33100e601c4073836703860354239817d18c103560e1847301aa039c0398071074230b40db81ff039e083409c81db05d10e8603880e700e62e24106836703860354234853318ea144436b8c4518d20f8c1d081b910e10f8e63a807100e601d463284690056007422185f318c60a3c43f43a180e2039c039846917120d9c1068c750dae31146348511016e224c195887e839f039c0e181cf084611bc62841cf86ce08340be807300e2039c0e1847318c231b403880e700e601d46328367038603542768c750a22041c9378c63009608bc1f98c6906020e846168cef039e317c1db81ad10e10e8628880d5036e0b2486682e885c306dc2e641cf85c20364039807100ce007467780bd0172317c26c81cf023a31c4630840b03be3e02170c0e900e601c40148093011e02446338c2d18be0b841d082b6841b039c1f18367038614cc06a8c7508d231ec2cf807300e200ac00e817d18c21114220928b0ffe178c2618c63041a0fec634420d80e201cc03a8c65045e0c0414785f100e201cc03a8c65051e08bc025810701b2007439b876f0ef20fd412c8c2d05820cb405c81ab041917c67c1923b04ed14ce2398c50889b070405d43fd808a421a073c0e707fa113404f846900560074220928b09c511360e180d506ce0cc41f183fd01ce13b42348c7b02fa01d40388533188e32d461a8cbb0a22025436b844d188a)) (q (ReplayFast.packedGroup 6 0xec46fc80e523823e0494e85e1004611148c1529d8e0a153c949c21d0b7948ee10e90169f0303940cb83b10bb648ec05992930b2a43e46fa81db00c23e02949c7050e0216ec34190f8a383105420f8f809167153c45951839f0249042605175832e1a7c292802b082a10741e78f818e0a13840e080ad0b7616540794c5181ca1c141d88df9033e164c58583d118b23e041e7802918a23d2496d80f29fa345d42f347c98bb21f225a9cb530bcd3f0629f8a2293ab0cb42d483e08b6709541a289d487c71e7c3e340e58b660f8c5ae83c101ca0f8c2d983b115fe28a4932819f079a2d2c55486b30a7e29bc1a2832d1f8103961f180e50b662da262dcfc70a29314e9588ee096a72064629488f96a61b423d5c2ff0f5520e635a8c5a87c70f041f180e516c22d8c5138a6d1fa22d221f1c0e507c64ba444785751072460c86b8b471fa309542e186b31de5223e07283e325d2067c1e691c11fa21a9c2b8809d2526228c45d888f253a45fa8e0d1c125453f460cf8fd0a5d328bc53a8255065a0f348338aae87c72c1457c8a53140e2c0c1f186b304aa4b963658b539de24662072cb5301ca16cc5ae52cd8d564b325a9c0e516a62d82966c3b10e064b32913c82523671f341ed5015876200cc91349d58d7640547c849bd937a15dc4ea4b5381ca170c8d983cd16a629b45a48aa725ca146435d834520294b9e05981daa5cb289c7ce8aa69fef02747fb5293833e0ec42589293244546ce35585b307621c0c37691b30cd94476128911ca5c7170442352e184aa0ca416552df8b86192a969c2510db94ac68cc87a510494a4e0a180b303b103961e080e4a49f15d458b40e5a5a603948d9924ea4cb15d45aa524f8aea144458b51b38e061aac90883b1033e4b6c7e886a70ae2441c04e84db0b360f3c0eb8549043203ca36ecf912366466226bc345084309541aad24f2331039696983cd06aa03940cf84210aea43c493292b120cd03962aa8c6d0c6a1af438186dd0d56039490844218aea2bea1abc5c90d7219c4139860886ab0d540cf883886ab1c0c35592d324221af41d8855525261b7431a80e589ae4b7c1aa80e101c60394970435586aa0f3c1e892e086ab0d5c1aa9241084210c421c8f1e884303ac35286a709c202cc911845908414b862ce86871f654b7e1d892c8a5bb057c0b181d489af0ec496d8fd10d4e15c425884d709b6119c24a817903ad3f4696d83b11bf22c2c1d58029062a0f447e852db8b3212b42b752d98a02167296bc5031f161302969d2d30b664b562bd8b34a5a715ec59c857b0b864a8c1e68a9d14360d148dac255236a0d6a968cf9d14354b3e128834524a14b3633686eca5932c2c1d5803325914b2e20d8466a59300dc2929184a58f17dc031825ea58b1554961c63718d94b0639287ca9863173c61852bf8a12167295ec32d065626aa95dc32f140926b6196832b13594ae628084bea56f0cac34552b59ee61f7a948ca6d107315d453545b38b660ec4948819f10724a4e79d90f318d920e641c85b30e06479c31b9292a5670cbc4c4498b865e262a958c32d14494abe02e81d8a557476c2fb52a9865e1a2a952c32d0d154a861978e98a52b00cc01b8524a41b10ec2fd48398b6620e46368f3b0e06479c1d891e3033e43ce0be90f290731c0c31b91e72529205640a8838956700dc90649af865a0cac4d745b3a54216cc55992a38af62982950cab314d94a6e9508b6295670f04559929b0b664a862bd8b3aa5372acc5b152998a0212f2559d2910b660f3455991c1a38214fc2bd8b2ea383067c1d8857b14362bcc54e832d068a1ad47e04ab3879a2acc513926f15f93f0636791c110b204e43e68fc103a94a5658c850d16654a4e2889272a52316cc8f1528b90ae208c30452878cde1c02942c24d13b94a062e785faa4ff07540ec810d017949f601180370881478e8f1857b0aea2cc2899c6ad0b9e44ca939cb110af62c62937c32d2161456e8ad86cca4db1ad43588aaa99a7199c0598cd2a19b0cac866526b86560b2a934c3450d6a0da2932d0d7049a49864e28575138d497619483da988f31ac0c045b3a3ce16cc37b8c469acf12b426f4c478cce311c62c45b3a3ce199c2d98435086e10f492588e11acd492e04b809d09c5359e91d86f1241914f69258d670a79483601985252419495e2ba8b5aa4972d245b18541163137e604c802f161516ce3338df90b66479c378866709ce492c04b80b3241a48ea29ecb510a7a2c82926cf610bf937e66fc84dea4970ec435186a70a4a17f40cd8f368b6700dc01285d30b65490628085031f6548fe2e486710c95291635a86b31489298e2bd857514c548ee1d892230072489e0cd8b0aa4470d541ab8038a42708640ed810b03052a7e2bd8575153d483e19683da95671acc35a8ab2a41b1ab41aa85d50d514826126835aa40b18ac31391f58a0e117a6dcc6671b71479e35686672421478e5a9857716652a8655b857715413f467e880f2a3a709347c851d196c215f44bc519b96c2460e2ba8b589f671c0c7d9517f84aa419a3d7cef310a21a443d751758d1e493a8b2c059017145868d9911ea2af0954128898c96f72dec2bb857516852dee5bd857b168144fe2ed86a894f70954128899294cb29942bb8a7a96170eac18a82b892ab2c2c4aa857914f52c2e2ba857d12a52bde89f8af70aee) (q (ReplayFast.packedGroup 6 0x230435a936484e301d403b82711bd2247c31480d511ca18d449281cf26ce4d8c460427191b60cbc06c80e9067e21a44908ea50cea152449286410d621b3442b8725039e09c233acd9112420364074833f00ea236c1978e6b0ce2248c03b8e6300e636b433a852f122519d646d89210d621b3442b87250f22035447280d901d20cfc1978ea510d201d49b4891f0ba219841388e67052e122c6d5427181aa0cbc752807700e601c403382711d5a3a8c74a8cc91b823a9c0be848b0cea385c74f810303c2010c7b44ead8c0a1a2a752c07700ea3ab475286051cd14da6364807700e2178c106863b0846125a9b3c8db065e0364074833f0bc61b2403a836326ce248c9b492430c7639a29b4c07700ea175c93d53678d6a170c9b2d02311594d8e368885907861f347dd88daa673188c98042e1808a0b82862c0b7218930d63868c3499b319ac66c43a1875e0e82646c0fb1919479633191e4a01f1c0c80752798cd24ce28d0c6c10e120e2c8d0471980d61c627a9c1df1ea5432e035927898631afc6184c8f88f2010c03f4837991e11cc7928837002e0014865536180aa3d526b0cd611f714d7e19a833301e54d3e382934ea01f1af4807535d8e0a16e29adc7050d7a46829acc06108814d5e2cb85ba845308a49a850fba1f61b329aac4ad0ad54d4e1889170a6a30f1c1e280f2a69f164c2dd4d2b815634aa9a6c65918ce18ba9a5d32b06754d2604c809d0ae14d1e6458cf4a68b055c1c24a65821602f2531ca6314c94d0e0bd81daa65f4cbc57d53418ece1cb299fc6210d514cf61da822303b54cee363862aa6334c6455753398baa096c2fc5337833a05040ec52f39f1e335c72a92f3052239ca99ac29f05954cce72b8d51058e3a2a998ca6b0aee2982997c57715e54c3e126930e95cf0b0c1ed4ad3a65e2b9c2bb8ad2a65f15d42bd8ad0a62f0a7498b53238132026c1d54e438dca076a69cc09d264534b66968e871a8a0b1c7274d2d9a5a0b0c1648d389a5b34b41628e42a65b15ec57947c5833a1f12995c30b06221962994c29f07254c0e2e885f926064c9e03185f698fb012463e52c78d4a08e4963532583ea1eea872c03321c94c8e2088038a643046c0a7531f862a0afa98ec64705454c6e20e84baa6332a9c2a18a94a62f19bc32c531586320a1a989c1c1038a062a988c53122f94c3e92e91231f6d3c7e291819d1e3e4a642b84f1f8ad615b425e819d1e3d427e84f8b5aa61b06642b6530b8d3e481291cc6c725fe1aa2662c03f00fd327e6628c9f247238da984c24d052d4c1e1268fb6a60b0e1409886a8a607174432e8fdf0bf14bfe1a89302998b4bfc662530386a600e2980c31b050d4a9e03692a6a5ff0a541478caea5fb066410781d4a5f7336c74d92f9852639da97bc1db03b2083c3dd52f5816e138a979ccd70b9a353a978c21d0b6d331672f923919894bbe0cc8570a5d704a409586a88aab155436c4dfb826a1aa25c1c6310d7e18aa10cc2191bf505c60eb817103b1278e4f18273170547fe05581d6988b43e407980ab23fd1f16291856c877f0edc2e88665055e19641df819f0dfe31121dfc7c5077e478a3e2c3bf0f8a19941db8e2111650efe1df85d10cca0abc32e809d0cb20edc05b8cd923be12cc17c831104b60cfc06c81150072066c0eb47c58cca1744157865d0cb2140c25d8411077e1b242fb802b1e0219bc1db92eb01ba02ac17b831f10e619ec32084950a761f12976c6fb0d514bae2e88665055e196432e8503013a1a041e880f2877f1ab43328f2e877b0ef41df5107a20e3164974c52109793d2e3868f4aa5b70cb41f081ff0b79437627190dd09563c62966c6b311c54b26511854114254a7658f8541169d47ae576854115f147065a38541162d065e0cb80e50e0a14ec94951b58bd60d6a8c8c5c323d5460e76286891d35432614e90c8a2ff067c2b8517585921732864c49f0c993fde38285b50b7a165487c4fdd8b861922628c5031fed1f168ac86d0832f0f040cb8c51069e45d40cb8c510d4e0d0c1a78fdd0b8603943e2917f144a27ac4fc90c9107145fe2108a43065a1c8c7744fdd94a6281c7ee8a8ea2eb29cc5168fdd15593146628819722ea45fc5398a2d04aa368c3488b52a2ff170c8bf8a2513d6432441c83cd13f145fe2e1832d22fe09545a9517f94d21acc39186caa2eb065c5298b03140e095444746bb8d6642c22d9c6c70c4d065e0cb86bb069e1a9c07287c514ea2d445178b6f155e2d6c28c85b28d771aec966500984aa402235dc6bb01ca0d3c3508df9160628b45398aad22370cb48bf46bb81ca1a846fc86ba8f8b164c88346bb869e0d0c88d85c30f8a28948648a2313d627e435d871f103a30b44c44d218ce234823e2c5c322ea46d45348a5314860cb428c86bb0e3e1f141ed51758b8646d4535511b81ca0ec471086a7033e15c426d9190a02b1afc80a4b0b87920f2c58550158e12153c7c0c6350db13d26384854f0b7937e6384855322352c2e1d88df901ca067c5858f49005203cc256859118b1065e6288197259a22ce5ad85771675065e0cb88b3213e3e0453a48b398a22d6a0cbcc5101ca40541d88df90d561af496491750d52065c014802b00e201dc2f088b311c1065e35586bd079e065c35445b38b8616ca7b8cf71223d3e065a88a2f16de0f342e185b3155d065e0cb86ab18a2) (ReplayFast.packedGroup 6 0x509e02c8144a7bb017435693dca84b1fcc3f584a4a84701840a253dd88224f72658c6ab19614fa65a886ab28464fa429f8a74a8474fa435686ab0a7e455a5e3c52f0a522f1a60bc52b16a12f0e5e18c15182e2d42a10c50708cd507e355838f18154f5602e93d4a83b3e4c865941b802e1142a0cc5530db1505e0fa8f32a58f4b1c130541582fe32a2a09c57d126d504609981a2a81f26544c289b09e9b044c47ec057011523d647a853f11f923e67748f4d1dc923be47c857711dd4c8e04b809b0dc61b9417c508f8cca423a77ec66b1df9488604e809b2441471e27991c69e770d3c9914c39813602641a78f32986f0e2c79d4c33986e503c61982c31871503e16282c71939503607180e110de0f5a65fc1af040d326e37182f6986f30dc64d82c9197d4ee636185d72771502e19f82f0a077199c81d54098892138aa03c037006a0d6289fc6670bed4036361913e9a670be417d8d33201950164b294038afa2b6a9bec0350a4215c49be856aa8032bf42be8968a7ff44548f653fd8afa25d29fdcad90af225929fcc4ad0b2215aa9fbc09b013a42029fac2af075e0e849f9c2f9021e02ea1aec34b02760d72802c6ad17f640145fe51a9a3522e7a9f2c47308f24f929f7c4af0cad4f969f28c18a35311cc60c4f138ace3c4a0a8c11b02a109e6117829104f1455e5b4906984a2273a4f7c6b52351267e4cf8a7f049e27ba51dc06320d211124efd15713be28ea9f5c69106b52d469f78b50a17f42fc35693eb131142fe35690be96a329a43568b4b0d561ebc5a853f18d5a1aac32153ef8d5a270c5a5825114d14fb6356805504ca08dc13086e90dce31ac81a82f6a7d7094451453e98d5a2d744e3825114d94f9e11185b8a7cb304403193d4a7c708bc9f0c30104ed4f7e3ee87d2a7bb136422353db8e7202929eccb9f09022e5a9ebc103191d43ee35a90faa7ab1ab47f753d3828e061a486c6ab12194f4637093cf844a16f2492c04d1249305e297852b182d4f361a3829f07314f2e33285d70cb1374e6e984bca2b71724338915a9f7b3ef498453c98bae4f1e33d86589d930a7476452b1a5624cd29e2c31f0c514f0e196922698a70a7c62953c1849e46629dfc41d0ac613029ded2eb00714ede12a87ae84831aa43178241276d4eee1558f32a77319ec31253b786320ddc14253b584a21eba9d9c6690bf130c63818c311f654d4e28493529cd312d462c4e3f8a1214048674ccf8d8619ec3134ca99c7e333c6544e3f9c7e0a4c1488e509c7f38fc14a8e68a76307940f38dde99770a3c65d53af8b4a0822912c06902020bfc3a4502f8dd6075a532c11b03c240ba501c407094a489421549e780a229924c1ca0313ce09444c14fe79fce0eaa2ffc6670bfd4eb6093812b0ad937c604980911be14eae11a837d22911c4627d8710a75303dc04053a7862e0afa35cc6b904e60da29d2c7bd1dc94e8e72b8e9b051e39da9d0c9e5134209544c94a83849a093c541538580824e129cfc04100fd4e76091814ea737048c0c95399876a075a9cbd185056d4e56280856724314e4e0fa83a721714e462809218a71f078443f538d847a1854143538b8b1604649c4c55903494e1e8c28f42a70b0a5403e5383881613cc2295381807a01fa9bfc34d07294df60fb81a2a6f7024c17f82c30f4d1d063ed8740a6f30154132825f26ef19a42fb5375876e199471053738e1216f2830c10720c14dc62e786310bf10c4e11e831305093f160898fc4a6df13fc20b8466a1d343a4229801300323c8a9b6c4d305a14236238908c9e57122c795536b88224a62490c661124113f627e8678a6d301ac036836ca6cf12d42b853658b2615b29b1c31b05154bc62c885b48f5f1ebc7e8c68d1fa11ebe3d786cca03f018c80f8266a5530a0412f52438a0212ea8a3c6631a4943d625c856aa1ab1ed47db48278aa24bc2314c5c31032209c31485e6a047018c69c4931860224c27d8c2b3054e03927b4c1eb03453ab633583388e8f01a43a34ea58c3242a274fc03f023a06b407f8193268201fa735c1e90a564c826f4c4f9245536ae276852f2455364608885bc970713cc205845096a704740ef8192848b0aec15b82450cad24be0968c7487e300fc8a343e787e20f9c376415583d20552492c40508da10a2491c3f521aa2112490c5d10cb1230646087c6923f0404040491384a24942472c0ff108a00fc49748db8bae19d2457c34d115d14de08d851d0a6d232e32984bc91831efc456486b8afa21aa456c347072921fe07f82051f6201fa138c27110fd224e298883686d30d341b44629a5be092414e82f284e318a445680d511ca152449288db112618cc48f825104e2248c2e191992046209435a87b511823edc1e688ca84e318a433d827091b71b0c31448938a922494456862900ee01d431592330b7e247c12881cf16a521a62e7807700ea2e0a314c629124a248406a88e5115a4b1448f85c104a230b441287b51f6e232c1e68f91118118a649082710cde1ac436688570e4a18a495488da8c5309c407580e90d0e248435886cd10ae208c33788511eb20f0c92186090b82247c33086ad0e0e22b431491f3119518a635693071e5e224a138cd9104e218a449086b10d9a213c3db83c31182490c1b4834d0782232a33ac66521e918a606a88e500ea01dc3148633123e09c493d83c30b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x323ca1c85a520f953263fc8514a98f03bc0e38d0b2986345430990a91a1244f403d8d0100da0774a62cf9b0e5e323aa61d13d038e342c03d8d0100da077407783091f361cbc6478d0920bf103c82f513d8206041c89e54c1a8c233f2a2cd0a91a25071e0e39458a97f01fc004845290b711ac84541c7838e14c4a5e41c783de33f42768107106e30aca26885b0a5e11c42d581c710171d8c4058546a93f43846845493a30a0afaa33c5d70ca6189a84ac2bf09820e4484a5385820a040489eccfd28c230aa0e3c1dd03f207d40fe8cf92286071c68840ed82024e1203dc1f901da01ea4e9c619050d01ee67c807b10b503b6a2580ec90b707bc67e407b985601ec07f885b1a2a524c11a8cff008201f4395875903ba07d4a4f9143029d216e615885b008244f467f485b80f603fc42d8f9508c307d467d40eda8c206141b881fd00f603b414294671a1607e467c8d0702fe343c297946119fa34442d185b713a501ee2308cf9288201ea230c461297e01ea230c0ed050a00dc03d94c108c2344aa60c0ed050a008c06d807b011611a4145860103ba342c683817f1a1e14bc27684550fc63c940a781f5228552fea5f86011a26185430c8d151a16036c7848d0906c613ec202846b08a61f8c0fa81fd1e4a450c0aa8d10a97f036c07682870516008c01b83630116344ca308cfd09223c242308d0f1a12342ca178f271b5501ee076807b28ae0a2a03dc07b28b307e467c407b9a26185468a86191a1613ec615945900f652f60fe8d10a8b330ac06d80ed050a08d467f82951a0a0cfc6158d07052a0fa4682407b9a1614c468a860103ba0d8c0a987630fce487c22b807b0026005c38c830728b152ee7938152a92703b4a4982868b1f14a42c78de8a43f14c422a485b86c60c4c6818307012603b4142823519fe008c14581dd01b6341c42d808b28ce05fc2348d0b1a1e13ec29781072839216e615885b1a2613ec30c8d0aa27b344c61580ff01da08d490f91811a16180430a8d1509f6236489e8d08a9730d8c142500d82061d1a11fc6191a25052611e8d03012608d467f8cf929720c642988d1103fa08b43008ba3293e52ec11f81491a1908fe06f823d047e176c01b900d277f158c49c93bea97733fc67c852f1a1e14c4688822d005e00a407985011a1a0524389d44b18550526205806f00823fec42e87df02921c4aa4fd493006e5084a4f8d0aa97308f4681823519fe00dc0178029060e3454a5b8f151a2214c46858623284152de1838d1505fe3414a49949aa96b07e40ac5459a8b2340aa59c3131a0552c6297814d1a1e07840be8cfca95f08d489d54ad822a4082a55c37b0d5210540988524a95313aca53c407094952962058452a9470c743bc8507006203caa50c30d1a0a1e2618d94628023003c0088788a93f14c4a4ec6ff1a213dde7bb8080a93752740898c2b022a33f4a4d8d0101ba5284685949f050d528608a8cfd022630ac0f0809300d203d423988370a624e7c688872b10360c1ca3e549f806e037c233549d89d613b4686936f1a15526e04983050522216ca4cc4ef09e2525ea3e8d10a8db14c4a36549583d2078c67c8cfd02c251d46154ee3a8ae3b8ca49c6151a25524632282be88c3122430c912d08c1523e00f809d01ae3434689808b091251dc685548d80e2044c079548b80f20dcc0c554899a06521e1698338a90b058c683548382d6341aa3dc2751eee021289cc415227151dea3c810700de13ac04a94771a0a4e34a3d8f9b03c65206688947f8d1251f637f8d14a8ef041c20584eb00e2044c7c7915d28ee3444a3e81e103be33e467d81690132343c78a908d1a2a1fd43f084530c0a44ac1be8d00a8fb3e3c8ae8113289a041c03784eb012a16ac84687f10fee206c3ba82fd1ef73dec10554779f1e457408384eb0b4a14543fa87e128ed51eea3d81e1288233e2a3dd38d00de0254275810710361fc420587e108a618045c1944b020e13ac687908d0a5e457467c848f0c82059c787538d85fa0bfc18083031a0634049c68d14a8b70c04276806f021214242818d111a1a0254a2d8cfd03c63e6c3f0947728f311c4a265477970614c42948cf928bb05a4687545b812a13b4037945f28ba1f847cd81e928b551d6a2f8d0502120a5402080810e561f74a388d150a12140c6888d0d170614c42948cf928e7059468754718d123412a37c3e91a0d51b60ac8cf8a8d713c468a5467a8ce008ca34808aa8cf037ca3394698912344aa33c03708bd519622f80df01150fe67e483f91a0d518e3448d14a8bb2e0ca2d852f28b951860bc8d06a8bf11cc2388c2b28bb05ec687545b82c233e21bac3751a0d48b6916808aa8b30c4ca2bc3711a0d515620584071a163424a29c48311f9221e06f8315110d4a5e0499296a8a30d8ca27cd03225233eaa26cd0f289705fc683544982120c2414984730e21511e2b38f3487ff000c00883fea88b341c0b3816b185611d4687544382c633f40ef912b19f551060b38d068c171844305543f8c6619a493a543d89021de2a1dc3b70156076a891d25d22464822671c46b08e6338a102c0ff040950e626884c51a1950de2628a02977b2f845de942b17bd50d628084dea8672e5c9ee8b9aa8631ab480e542f83c214bc0a9477f82361c623aac7550efd50b60e59426a85714bc5a8542980c6111a8cac0f72329) (ReplayFast.packedGroup 6 0xc7468a437581ce1a241878d04866f0214234845e81cf00b4073833719fa129c68a94ad28e10cde2538d1509e204b467d81df066e13dc68684a71a2a12a4016802700f6039c07980f506ea340403680910196046401a80330e921d2c3af880d252e19e4681864521290cde19b8d0b09ee15ce686860126dd13de2538d15095200b4013807b01ce03cc07a83751a0204b467d80cb09ee182c68586050e2233f40ef85728e2303d4a30945f0e2230aa305c0e7026204bc01a8ba308ce1b0c354860d1a2515cea2290e8894f12a4016802700f6039c07980f506ea3404036812d19f60244098812f0196046401a803317461bec37f86a91a22079c2538d0d09ea15843a4874d0ebe1fbc64083910ae60afc68192970c021a1a2b9c6450bae4cfa254c02d004e01ec07380f301ea0dd4680806d025a33ec0488131025e032c01a8ba31a260cdc685885f08d212042448d091856010c1498d0518f633f40ef9143200e1cac688881b0dfe51aa19bc02d004e01ec07380f301ea0dd4680806d025a33ec04880cb023200d419b8d150c0a1a2427d8d05291a31ec6158cfd03be341c3a4874b10ba425c3af880d1a1a0e440ca85590cf219142604337806a04b4097813101ce00b4013807b01e62e8c1ba8d011a26182c44980f500da33ec04880cb02321bec35486ff1a22079c3a4874d0ebe1fbc19b8d0d094f193c9a0433783ce102c2b084a881cf0dd4680806d025a33ec048812f0196046406f84e9227a1db40738d0b23161a246828d07212e0fa4799833681cf039c1ba8d01227a1db4681823309d2037c036812d19f6024406581190a0a13fc2838d111a1a34540f385610c8e1d347df87ef07222134a2a8c2b0526341c84b8d0481cf0dd4680913d0eda340c0968cfb0262039c685850509fe141c68885731a1a34540f385610c8e129c4ed40e786ea340489e876d1a0613a4036812d19f60244065811901ce462e68a85090a06344468681e70ac2102c3a4874d0ebe1fbc254c1930afe128a073c23309d204b467d80cb01ce18143c692970fce079c2548d1108161404686476d8eda462c683476d89d2037c1ba8d0100da04b467d809101961d243a6875f0fde1db468a86891a0a51bc19f44a989d2114c419847128ba30aa253cd0d1a2a13a404880cb00da1d343f78f9b0fc2191463784a70ac234442828d0b0c0a102c229850d0949129e2748035004212a4253840b080e130c6858d0908861204689476d89d2046401985070a12140c6858d111a1a1584640840b0ed94cfe254840b267d4d062b684c09127224c68884f9267f5084685489397465084685889309e63432449c6870e2b193c37cc6f90d510dd61ba87148edb12a41c894908e2b00cc14240cb81960bf4019828528ae032a328c47328f230aa066c61d267d032e06282fd023200d40108027005a01ec680830906020c1468a8d051a06032ca468c2b019a0e4491183a7073633ec328887119fe1bfc3438d110e2a148c2608d0d1fd64d0464047159746182c68946519a020c2468a949d1a020c1468183091a2a194c6868645019a0e9c67d83910602341403d802d05fa032ca468c2b004e31ec67e80d3023200d42b08c810ed21db439787ef095200242058d0b23ea11a48a140cd9a020c04682807b005a0bf4065948d1856009c63d8cfd01e60c1468183091a2a034c062803500662e8c15f8f43066a0f5c1a986ff0ca219ec6888131284233e44498d0a819734041848d150a0634342838d0b0816142468883051a060c0468280d3019e033406582fd023200cc33f82b9057e0b4c1c883a719fe33ec117856119021da43b687150f8601042c68c2b0b4a5302328c6fb0ca21aa28c5c373288545760f481e319f2521467e500780d213bc89e94c4979700dc233936f2842118c27485051a1a34546888bcb1a0208f468186471a26121424484811a1e30ac684915d0b42101ca1288549797141468884e91a2611a424284890902343c6158d0922ba1684203804310aa32ac3f982910fd633fc25282370c8e340a2c7c293123d0e0e2d281e31a1613b468984910b1e343a1b3c09d00f614041b3830f29190d9e04e85010dfe34546858d0900f62e8c6158497289618043028d0123160c34803836719fe01948c68bcb050e340c019803729364efc1c18cf8a89713b489e88d8a4571f9c684944b1a1613b491586890a52525aa25c6891a2634549c5c61326dd4c7689e8d0d287213ac28a517d8a0e01ec188948d003e21046894f7fa8c233f4038807b1efe341408994a31a253dfe295806d012a078c27785ab227a01ec1808f7f0e9a45f47c981ab0f864e2c67d514381fe01fa865c307263941f6302947c91bf432c228480ba0ee344c389c025108234149c6946119fa041420b8d0d012a103c6848419006a01ec5d184e1287213aca258d0f0b5611dc28a88df0fe61fc43f5881b0f1607840ef855919f233ec84181591d6e4c920e3c07b05fa0c0ca468d0480f7071c615807b08d2036c683817f1a1e23f423b8d08838f01ec0e38d0b01de11f423c949f1a1d01ee03d84ef297911866478d0883f3121c78d407b83ba07bc67e81f903ea07f467c91431a22169403d8d0f0a56202c0a7407b8e2601ec048846080f7344c0f78cfd227a071c685807b1a0203bca618d150c2642a468494c7060a340c0fe89191a22)) (q (ReplayFast.packedGroup 6 0x4ce46888d011efe51320e3c1c71a0a4e34a208cf928c233f489e944d002713b40f084710a5e0dd4009941c86ff071ca38437588e20dd21b3c4890c3244b423241c7a8c233f4a4783671a2a071c6834367a8c233f403d917d06fe342ca3b8d0c838f518467e948f038e3e3c684946119fa1224685838328ee34441b38d0c838f3e3c684944119f205fc68781c70a5e14ac685880b1a21071e687847728c233f42d584f1227a510467c81e1164616dc4058d0b28ee101446f8d0d0a02071a1bfc503062252321bac1e10a5e237a17ac4ed08d60bd2073cd0b1a02039c67f837528c5039e180806f227a13a406f801100f61a2468a85030a123434688809508161944073874b10363e6c7b7872b0fc2344c228946d0a520d8c68784f7216e30aa073c1e303d233f467c946101ce30ac5c187e70e6a02121bac301063e140c68685091a22194404a913d09d2516c615804128ea1d1c0f18cfc866f0c7c68a85031a1a1424688865108160254037913d09d2004403d8235047a33fc68182ff292a3e6c3f0845128da14c41be8cf8851b2f2c4e9423f85264e147f941a18ba217f20cac40f2879039e294947281970c341ba402d83c645ea008cba3006a08fc685819519f604cc09a801109d213ec27c84f31a2a344468685670e2a1302008c02d1a2a0044a4e402d80223444146913d034208fc68580e719f2032c08c802d00f61a24682833719fa078441b8c2b291a140468680951f250cde146868907f1068689e823f1a16039c67c852f1a1e129c68080111a22065467d8119034207840a58cfd28c216bc37f8c2b02aa34546868605081620cc3f18f252962341a0d0c1a1051b0c3c18e94631a09068614681a106fe3452146c0e719f2129c680828d1a0e0d8c11f8d0b0a5e343c0088d11032a33ec03580cb00f61d147d0907d066e09b422b8d0507d244a41eb8d0307220a84160833888af0a4c3064337894e34040ca8cfb01ce33e403580cb00664a5c7918d03045e0e9c893912919fe45a416083d90f4e3412146c33708ae34540d0828c88af039c67c80cb02321c641bfc23f1a16129c68086050cde0044688819519f600d40498095120a340c68685010ace130432a927a866f129c68080111a22065467d823f1a1600d4078828d012602546818d0d062e159c2608d150caa181493d8904851b039c19b8cf882ab1404789401180660044680831929720044680831901ce33e40f4823f1a1614c40ca8cfb026a04cc065811900662e8c0aa87630fce44f47d78093012a004c6818d0d08ae0e9c3008cc3051a19541bf86a8802319e411f8d0b0ec2345430280e719f207a429880cb023244f40088fae8cf31db467e86791a0a08fc685830f032a33ec0738cf9019604641b18d0707d244a468180930fde03fc4398c2a8fdf07a42988f928edb19e4682830f0cf20fe61fc8d048ec319e468280e719f207a411f8d0b0a62032c08c8311227a3e4c0d0c19519f600d40198093012a340c0d08d0c8cf3039c67c81e9047e342c29880cb02324e143448d151f2600cc04980951a06343433c87118ca64e9a33cc195074e33ea0d0c5030ca60afc0d084c08c1b05fc6154195832a34540738cf9012208fc68580cb227a13b4988949c832b51c4187913d28e2039c67c84a71a02341c11f8d0b09f60794065809100d61d343f3874b101a1d143b3860d0c0a046401a807b07d20f5c1c88679032a19142ac887318560cfc06f84c11ff63432306c23f1a1613ec0738cf903ca0244065811906c644f438c44a780660c641bad45705090cde08c80cb0e3108fe3888c2b094e18041ba836301ce33e40658035004e00b411f8d011a0e183406181e903c207946888cfd19f614141f5912918f6340c6828233052609dc7c1872b066d18360738cf906ea08fc6808d070e2230aca4c84a70c020d8c03580cb006a0084013802d00f62e8c3b0876d1a0a0fa41eb913d0d86488c3f782911a2633fc30686130d52345409a8cfb01221d2c40686790c8a0ce41d788708fdf00d41ba80cb094e1804a4c871118560d8c683876d1a0a0fa489e92971a0644a467d80911e46402c117846919fe221c22f476d8e2230aca4c84a70c02032c01a93850526518c283845f08d20ffc8054761861e0c546828d03270a0a4c94b423f847e129a388d469006a0084a32461b81be117a254d4a10509129e01a846701ce33e4065811909d2141427f8d111a1a07a404a913d1f2644f40738cf900d613a42828d1103d2032c27f8d0d012a206c39580350a56118c687847f090e34246478c2a86eb0dd42828d1101ce33e427481e9227a046406584ff1a1a025438c4375806a0dd422f446180fe001c13e437589523c94398861b1856118468083751a0a4e146478d091d4a344a1bac033094e0c341ba44618c3630ac2548f250e621d847b784690196182c2308d05018e129a30dc4a90ec61fe423494610906121c67e8d091a1e16ac98e922b1a0a129c8be946a88c3344c240846089ef13dc040460b8526163c27bc00704e912a60738cf9095203440f28cfb026604d42538d05006a2e8c233861b28c512a60738cf902320532253c30f01ce33e40658119006a009c016807b174603cca4680f5022a30ac67e81e1029a1c64792809100061cc467d807f026604d4234885f1a250dd62788d150c460a1a073c0e706ea) (q (ReplayFast.packedGroup 6 0x1cfe0eb805903a91cce04a91c68e2b19947294713824e0692342c12703d6069233cc0590175195633192668ca31a5477746498c92194464482911c0d194614a828f190d19267018c8505263802306c3a70ac9130633282af075e0be21ffc5cf0c6648321cac6b316e20e0e1c186b30d6a1a3c35787050e022ac448789110b2a165c1e983cd07862b9458383ff09822dcc19783db0f8e1efc1c98395053a24845bb829f146231144be81b1036a358453b44c18d660ffc9da8a7688af0edc0ea43838d660e0c253845716e112a627384e30822130222bc6b316ee115c35986b515620f0c583445788ae1acc35a8ab1079a2b9222bc7050d061a1433786b308ae165c487891101e612a42b9c53b279d12a6359868d0da2214441686490c96127c14f84c714622cf4335910c88af1c142da85bb0a76115a253c6b30d622dd222bc1ff24050ffe35989d087071acc358867b16e90dd604e850122dd01ee03d8d471a5e0b0c69d42d583ee4b62169c5d70ba218e2146c07505190ae633485fc84f719bc49042778cc20ad48ed9098847f1994157865c847b12d484d42058172037479e82b8838f25ec2be8b628293198c33580e481cf495c5b140cb8cd64bd2064c31d22e501f6082837480f701ec74482c71ca101ee16482c51c89005608390a68023017469c400580220d8c0648d01047e33e400280e7002a20fc67f94b7296500560e3807d002900460e3807d01ce045c0648d01000a08fc67c80e70022340ca5b8cff046a032a008c0c91a0201ec11f8cf9038e30ac03e80e701ea004411e814919f63e5401d804119fe0b4c12f4149a2ee50ec89340c99a0e08fc67c81c7185601f407380f5019233fc0208005060234141f483051a0601ec008833905aa344c0a483631f2a33ec0ed917682930e3c36b8182819300141808d0507d20c14a44407b800a071c615807b1a020c0418282911a0a340c67f8d0707d2521a03dc00501a601ea03ec00501ce045468282ff1a060c0c68a83011dc6340200ac11701cd0016a4c80151a02001403dd457047e33e407380f501ba071c615828505163d9c67f82951a0a344c08a861919fa342c0a48836800b001411f8cf903d2344400a8d0100f60ffca3f8d04800b0054680807b047e33e407380f5038e30ac0348f8d000a010438c8cff06c60e0a03dc23f19f2039c07a80dd038e30ac008807b1746024c04880c90006003c6818cfb00fa08f41d391770e56449c66187590cca0534a1d83e720d9005611f8cf901ce03d40e38c2b002a0f6413b873108ae1dd467e81e1040a15f4105427784f6039c07a81c7185601f4253800304ed115e1f58d06802b115c682827b002a09dc11f8cf903d25202253c0e7047e33e40f08cfd03d2344407a81c71856323c0428d0928be11f46858c3d1a1d09de22b8d0504f608fc67c80e701ea037c0e38c2b00d2206c7cd8f8d254e1cac3c38007010a09dc234844f0c0211946854015847e33e407380f5038e30ac04980910192340c67d873f0029115e13d823f19f2039c07a81c71856045467e81e1002a341c1b183e907fe024c048944e87ff08fc67c80e7022a33f40f080f501be071c615806910363e343958043010a414c1ff8d0884f708fc67c80e701ea037c0e38c2b00d20a4c1488d051a2633fc683811507d233f40f0827b10363e6c39587e1191e115c6848009000a1c64139883320be342a13dc23f19f2039c08a8cfd03c2024c048945104f5115e07380f501be071c6158c8f00fe342423e83ff88e6343c8708d0a870708d4254433781ba0a120aac5af02a90a3611a913884f7039c11f8cf901ea071c6158093001e340c0a687ff1e4a34243988c8e847f520c11f42758a7e2be211fc275047e341213ac1c71856004403d815901ce0454a45423f838e039c18f9485022d039e0738d0b047e09d4282915d1a2109d611f80e71a1601dc22b827519f207940f48cfb1a22026478a946284eb0cdc0738d0b00ee115c1468d010602071c6158293002201ec0ac836307fe1cac7c18f6b04ea09ec68180070c02026c9b7904301e634346848317070634521ffc0e71a16071c6158457051a3404149938501060214684846920a908fe19b80e71a16115c1468d010602071c6158293270a08fc684804308f21d1c1ff80950ae508fe19b80e71a16115c1468d010602071c6158293270a01a4207823f1f36025468684a70c020ffc27bc4691e35129e0738d0b012a343427f9458847f039c685823f08be039c68584570a0e518a11fc1c71856115c1468d0108d208fa041c04308f2020a19bc4ef1a22039c685807709e213ac68a8d0d013a3c52073c44b08ae0a346808301038e30ac149938500f65124073847309da34542538d0301360c5c079807319f213dc4318336894f0a3468081c71856115c14994491a2a112c073831d094e13dc67c90a5013233ec0f3949c89ef07a4a4e44a7851a340404984ed038e30ac239845706020a4c9c2833780d23fa2146c4570f12344c22b828d0c2a518a146c28d1a16115c18f807b28e20a1c19b91f6851b186414644579a0a51bc8484449862620fc17c43f988e6020a1c1c4792872101c04186710e561f3c252437f852208bc020808304b21e04399427984f201047bb437586063e6a0e3cd13288233e41bf8d15038e342c24486130ef2112401b87131a1a) (ReplayFast.packedGroup 6 0x376a310c2351f0905360f0814c850b434c6c140c5891e0312070c235112a0992066c993065a26d2062c055046a0994070831b185e08d4980861d0c02188441f80cd08d2120c0628d071ab213b402a943100e210cc2fa8437050a026c7ba912d22d252ac6b18ddb1b8a367ca5281090fbe1ce46658d1b05ba279a665c0450366454a142c23501c24c04300883f019a11a424180c51a0e356427682850132025c9d58d631bb637146dd8d9f1a3652940848045058a06cc82087de850b10cc070831b185e08d4980861d107e03342418d071ab20154a18807123b60a140989238850b4c0430e860109da01bc2348ddb1b8a36ec8b48095294a042417f8d9f0fc23e6c37f93b081c320fc6838055046a01c47b380e1050e038c13291db02ae3782066c23500aa03346b48313050a03c41328411199535a6208823500aa03848c6828701e20994665c437124212f2066c41100aa01c411a8d39013a50c418d8c2f25fe033421b901c907f0314186887307da20fc1868873070e4eac6654d599bae059c75c4d079ece08d498a8d59091a11a403886010506365c2768d690ec61f9c6838f1f08aa14bc7198edf02220dd26b4c0e10c3a0d8c062848d00aa50c411a8071207209946b481510a5e45a46ff4d69a2d235a26cbc0e10c3a0a0c062848d09060154a18823500e2365c13284330bea10dc8b48dfd22de079476a84eb1dae37c42958edaa2df027428184bb1eea44b26f8ced71daa37c476dc6ff1db545a6219809923b604d491c4df18ac216846274d59891a07fc0a380c51fb20612683c4ed23690386363848300aa22548b48625203619ac2ec8446818b0314093811922e645ec0f08f6706c61234241823500aa05343ae877301c23b5c6fe85ab20c232fc0d58d59021619e421b826481c304640f08107024e0d4c02a823509da45f48c68df11a0d03160388235204601548b780c5011a02640b9917b1ece0d8c8b9848d0906041c8c58eb8818b038c8c0860101c2025c04c917b1ece0d8c8b9848d090611a406991c7018a47be160891aa38f46d43f18f25285e40e46ff51b588aa52942978edc818b03146ac8ed51bfa13240d78ff50151462e0f084ed00261c640918dfea2fb04ac8998264a2f705740b98dca9bc337843448dc4a2e705b40b98e1ea2df476c1325169a2d2407602a901ca2d3225424191cca2c316f40f885b4a2b71ac48ad515d847e140c33a515980b609928a8c0ef097544f61128116a27308cc18282a28bbf19942ef82ad0cb144b603a8039050e0a142919132819b140c98092190a460332893c6331129232e28188caa21b148c09b4c41813631027cbc0911f2d40062758107005a4002874c1f5074a5042498c473126120be8f7882f247d36d6035806d1b690cde19b808aa16f01c402993bca14f15fc4b550998282074a84bc057088d425631f8ebe8b2316442b750939e4e3422848c09305fe3e6a83ec6e3252541b61578920a0bf19ac273505b84a2458492c5053855a091a821c7890c5d23060c688c09ea3250c21b86408d733d4435c501983ee069a805c6b51eb9401e33d90ce9fe7044480c4fe9a76a26aa7edc63324ed3efe72a8e99051e39ca460c8c107b93ebe21b81a09f2b0e3c0c24f7f8a0612ea013c01d004e01c47bf4f93a4f24aaa7c7c6c9071d3e36031905a9eff05140c34f77868e0d527bac6a506a64aaa7aac5fd090217e2799c2ff0ef93c8e350869b0d4e524a097c12f296932fe0ef8cbe9647175c5914cff921e33fa74fc1df1d3d3c7e27c921e8027041c00944b189624df265dc29519753c4e04992249a2b00cc68a4d2b876a34aa689c6a31a253bbe3339102832f178c0cb4ee389e6497a752c4c529513a2638693e690b713b442d43838b3e0e0a667c5d7199d391607b93809c0f00f49d44e018aa24f426f4c5291bd12d4e0d68b528f4f1c143d34685837e1a126a3c661213106a60f981a89a7701c49b04d2f86a64c1268ac0211e3d344e290930a9a231c349004c4f989e4c82687cf1b09c5343608690de889b043422642d58ace0b52685c05f1ea932fe07c8cbe9a1307949ce4d0785120a1c1b182fd0e310fbe0fa914c87cb0f941f786ec9a0b159c78c4317862e194c8774ce38b1a203c3b74cdf99be11c46714cdfa50611dc23e8cde9a07199c21b84de86330c641454d018ae207242714cff81ca19ac9084cfd8bc618ea67dc21f080133e635f8d7d246249dc18d8c2e84fb0c2413e4ceb893a410c24d4cad8fce0bd2647c281048d322610e8c878aa64dca642d1a102b132068ac86cc8c0f11ac3034c2b843a16ea5e5c66b21f92e8e9bf81ad19d5181e2e0860696e702bc86e4b7184aa4942272c667096210d42724b3da6a2166433f8dee964719ec867865f0cca319a4e9c061088925f6a03841a92230cbc74d490f8cc64842482c57d1281068633081a092070d3442348df809210a43a080a49127095440f8f59110f4fac2f34871847a1a8c9b348638a7e240a42fc18d279921362b384e2906f13b441b480d83c2081a405c1e11fb51ffe1a391b4840b174411e86670342479411b805b05ba08123f7c61526c51e9e36185950d061c023c4c41b08bd1e1e18c90928f030784656476d806600dc93e903b0889031e2a38801100a1f743b9845101a2031c1034761a0c23dd48a7474b823a0fc23a3c4f522a1)))) (q (q (ReplayFast.packedGroup 6 0x1a9437686f50ce91dfe86383bb22551c8635483a9272d1c6635986b51179187618a8f22884b109462e461b826a49fa307c357102a1a2a27dc5d5046a17e2206cfc1144d0dee264883086cf277c4cf433790ca0b7e7e787208483191c74b418585be09041b38c6b066e0a0c1bd81131f8a0cec04583d905820ecc0108053030a05a40bd845f01de13fc28283bb03b6068c206883e830b0b7c1f6837d03090dee1b3862305be460a19bc45f01e2037c91642dfa8ca008c7c44285888a110433392768483015c241808b02a7103c241861a81a7015411a80c50116037406f918101a60d9c82a899281c33b4c2358ed681a709040388055046a50c406283370116035c06e918101a6187430a89930d8e038412f82c102a60d8c7f98c6b02e605fc6ee8e331aba434c6cd4241846a031402a808b01ba46040698615132601c4a18833701ae1b1c30e80e104823fcc70f805504be0b041b18c6b1b96434c6a84241818a015404580dd2302034c30a824102ea362a120c055018a022c06e918101a6185475f8153818a015404580d301ba460430e8615046a0cdc36380d71fe650c4038853b02a635641b786df269e14f20a9c07100aa08d4a1880c5066e022c06b853b01ba460436380d30c3a037c30a8ff31326038413285f504be036c6358153082a1aa485b9111030a0e2c29e85b7277243720a9c53b06de0d3c1a986df030a2344622853c81c30dec6ac94aa81a708d402a80c5066e022c06e91810d8e180407a80df01b6035c81a8ff318d601c4070860f01a652bc0a993ab04820a1427d82df0d1236fa16fc2df0d12345a27dcd1d05be3742142c4ed08e20d8c009852f1bc211543f087f5050a145427d8dc4850b14eca1882350b3e0a1469382df1da113ee34485151c2a134469142858a7616746ac853d06de3c3a120c0c518d640d41208d5b0d12350a120d3ab0482376412080c5206a1a249d58dc08483031481a8ff3048238c43448e16848301540628c6b046a0cdc04580dd23020384a5780d306c603d427d82411b3205cc75d4241818a31ac02a808b01ea08d419b836301a640d406e918101c252bc27d81e100d6023c278881b0e6e09043448d82848301540628235066e022c06e918101c252bc0b9891b058242ec757415382a609040b981751d6909060a980c518d609046ab817f1a9909060a9828501a60154062808b01ba460411a833701c2183c363836301ea3fcca18808f0efe35b4718811b09e21c640f281e91bce0904716477f82a60a140358055018a31ac11a8337011603748c080e1295e034c1b180f503c213ec6cc8d8d09e2134402491ef0f0513ee0f0808f0236248c38c84f11bad054e02a80c5046a0cdc04580dd23020384a57828501a60154062808b01ba460411a83370c0203d481a8ff318d6054c27d877f05ea1f8c7928cad02e605d46a74cad86c6001442286891a511dfe27d80c518d635540bf8d4a89f708d40628055066e3fcc04580f501ba460430080d3050a13b4070860f0d8e0d8ca18808f05be13ec0ba817f0efe35ac08d871903ca07a46f28e25048309041e685648eff13b40f087190236361a27dc4ed06c6388c0f087190236363c0b98eb085bf0bd44da87df0bc61ce480d82c12175054e02a815302ea3aac70c8d451d420784047846b09f5054e1b182650bc60b7c0028d231a82054c42242df89da023c4da8e151b0207843bf428580aa031404580dd230208d419b80e10c0240d47f98c6b050a0b7c6568da11a2e370c0ba82651abe17cc0db8dbf18fa436417a4cad80aa031404580dd230208d419b80e1050a0b7c3008c6b04ca178c2f986891a3a37444dac4d1009211ac20282f527be10aa16fc0c5206a059c0b489b4850b4eac6ea817f1b91034e02a80c5046a0cdc1b190351fe631ac069891b05820b7c14293ab1a690a1614283031ab63b6471890d302ea3662142cea31c2e350c0ba828485bf031481a80d31be2015404580dd230208d419b80e10c1e246c16f82db18d614ec1e68cad1ac534d66ec83031b8132b611a8055018a0cdc04580dd23021b1c7f9943127563f641bb8ddf0309034e069891a82a732b43b140d380aa031404580d7046a01c406e9181066e0384069860f0d8e50c412083771ab20b7c16d80df206a31ac13285f309ce4c6c1e68d6281a70b0402a80c5046a0cdc1b190351fe631ac0698d3502a636dc0b381691d8134d669e83070606383c69a8e8721a605d46bd4d3d9a920bfc7488d3d1c2605d48698d7e9a933aac6a48e1b02ea434c6c24db7818a40d40a98db681a70154062808b01ba460411a83370c0240d40698153275636de6de82ff1b8d054e0629035060e0c0c9d58db681a7034c06783630a5e054c3b187e708e211526f8cdf11d4e0c1c7424df185fe0c0c7474de183d214c4a5d8f1e9bbf0274354841d216d376e2b185012635375e76784d11ab5371671484d11a51358e32b8d629b771694800440d9bee3acc70f8d5103ca10326cfcf27285d103602481af0819365e27584c90a2a3f1c05344fb880a13ea310c6891d45031606282352629031631080c489f701bc27d8f989ad3146457d4621846a4c5402a86209ac7330c17b4d598d52341e2918d069a37087422b4d078a4200e24dacec10d123a62062c0c5046a264e02a82650b9e4de241fcdcf1a36367c6b18ddf1f5a) (ReplayFast.packedGroup 6 0x1282592c70319fe49ca573c59318b2490488349fd8c9219d2494c01d1fed248e25989d292132f2c487819691ff435441247c18b264d94974856e8b233c6c3174517958e1f0445d89091636145c2c88b19122e231450988d5163e0a7c52d834704aa473c3d0926b136d145e58d890911762b1c3e088ff1632145c48bc57d12d5145e57687030d563bf4509832d0a2e2c7c52d82552561145e77e8a13096a198c7fe9007162a2c7452d834704aa245c28b8d008b2346942c849178b821adc7b848ff917623fc3e04915a17215ba484c8bb0f8249cc47fc5530b6523ce3358f2e91d71c142c98c2a91d30f6c473c29d063e477a471c227269d16061a6937f1aca3d4c1ee81230362064c3b2858091c314ec2d948db803a1e9c9a84591803a164c68883c726a249042c88c35217122de12885c1068a41346b9486b8bae4d323e0c86b117622dc5638b1b14b62c5c4628a130f8215e44b547c184aa0d1c46a8b1f053e473c3e0907291ab0ed48a348d3a49e2c92466c663278d23163358e52916f22ec38186ab10d62c5c5638b1b15da296c1a3857912d63bf450982551f6e1ecc12a9251163a0d5458f86630cf622da461c663200d22ee45a8b1a916f1e8c40c8ee10bce0a742df8658916b2c8452d93b5136d228e33580b705f1228639293c50d15226e00e83c726a24d7c67d4889803a1c146f987a7063a47e243cd3b9199e3c04591465f8bae19ec32f4875a14e2c42435cb110aee2c5a34dc3af0d35202e40583a726cd202e33184b50dfe196a399d1091cd21a8c38e439f803a198490893f70ba23ff41cf82048e3b12d411e93930add0e7e11e843d056a0e7c6ac4719803a341c87a80388c9f164c351869d0ad6193c1c9464b8d52192600e902c8b67164c95645498cf6236a1c9c593226d0e3696092a484f70a7413d42bf8cf647c214cc4b50cc644242b78efb0a46068a138c59326b909b633286ec839f0ec41db89fc81d71b0c380866f07261a4432540e98bae19ec32c86e323e103661b8831281ab0e9c0d340778d8e119a03ac11519a1009e14085b2803b007406a838d004e0354469801c80e7172469040718082202a033c66f133d007600e887880571c341da8f9e803b238445a8271003a21aa014c28f171d007606a821b121203541e080d5116a1c1c44d88a311860ed40d58719039e1b3c42888570f7e1e442a4817721e6076c0c680d9016e46ec1f4801d0056111c03a80710c9222dc03a8071195222d4138846901d603a401580290c76180449182bf097a019c039857b114101ce12888ad1199019e038807700e6019c4628299193a35e46318ca51942042427682f503c2025438e40d981aa0ed40ed8707113606ac23480e901b201d4039807100ce007401482b7017a0fa4654864900ee22dc24588bb0dda199c26d88890c7621d430088c5053232746bc8c63194a3284136810903c2046c0268732918b03541ec807301fe00fc43f938f01a223646d448bb80ea01c43568875171a2f641498bda8a9306ac234854891370074014889b04bd152606a83d900ea01cc2a488bb1c7a36cc7068041271d152606a8071194e0fa42a48ccc91770a4414983e91c9d228e06a870711860ed403a807300e200740148189078214ec48488a30dda43445ee8b9505222fa2451c0d5076a100494782eb03ae063445d8ee910a21efc45188ad1189230e1e180d4916f01d403888d5116e312c1478c4c916f0a4414a8d74913703541d9801d0052434445b4889918622249db889a91ab01d40388d6f18920a4c6b848b9987e38ec7328295196901de03b807500e214cc92d8cc9051e328a45ac0d511531c341139016913b0a446d6488b8ce24a92440cf830e56163a43bc4ed08a11aee5738ee48a9301d40388295051e32da0c0c7050b7903560c085490716242443c80d511aa1aec19787230d9a1acc48b48638d62347235dc8d510f20cbc43440d581aa152436386bb0c6648ca35dc1810a920e2c46a86bb1252220419790b10d66245235dc8d510f20cbc43c81810a920e2c46a86bb116a09441ed87c7103e3d649f58c2c8d77235443c93b50d7622a206ac1810a920e2c06a88d500ee01d47268877113a218c12888e711161b1c2e7862f065e19bc9668c80911706042a4838b1c9a035443b889d10c6190406a825111ce093444586690492235403a8071197649dc47488698d6242c2431c8d50302152444e838b1c9a035443b832f10c60d6c3da8859259a1b32431c68f2161152647f80d510c623ac06a88b910d21af438194190a9121a644e80d511c6060436b80d510ee235407480d900ee01d4039833f065e419c12888e710d223cc4744d1d8ce2320247fc1811f1e23fc962890891ff48bc47f4d17868a402a47fc8631a2e03a406c8075114624249628555067e21e447f91b92469345e46a832f10f132b61db80b70cd60bea4efc0c300fd23ce1398dad1cc614bc73348639f1e060646a89df004e09c4479886310a23d6435981cf00e601c465681810272228c94691af118a0f3445d4cad83fe073c901402791c215440134c5d83c6081a013c07300e2009c0c449df93be2422013c21d004d277e78785530a91267e35a8c809327170494545558e061af431a8554924701dc03a891b8bae234633d927a917b0a5465b483f843e47fa40ac061255d1a6e332910f0d36)) (q (ReplayFast.packedGroup 6 0x2c041ab89aa8abb157457e4fc595e64644576455d84ea4cb457f86b50d9621444168f591dbe1572584d10b14e529565548a4314134ed44d147179c1a286a28fcfc514a50d7652a8a0909ae2c2200dc6b50d9a21447ac91af13de012c42787b7068a4da441685c321da42b41258ff7108e0d742bf857908121c5c00d851f0fb615042144ff780961b34428882d0b8643b4856824b108e04842049045229d3fce5b389cd1fbb09447c84fd98372491a7e3c6b51f2242c414792689f8b474c4d54fc3a2423f0665680751145390617c8e4105f53eb69318ca101953e7e35a86cb10a2207c8cc825113553e767ce89b1141a474c52c4f9da33226164c2940f049e27a27cccb390af62d823ceca2b19262b7a150cf9d0541157657f8a071f3a294a150c04f21da170c35a8345235e092c41c93690812048438d87170f3a147c2ad855d1fba43ac9bf83070541131e26391e09f2711bc66d4f8f967215dc5ac4f89a76e27e276fd2e50b864ffc12484231dbd3e160838a6491cf456c47388629eeb06e425046078ce2181a74bd1a51d2d3dc638291609ab70f046ad483f876620fa665c0fd19951db6017876c9ecf11a49f24f15820e3c52786c1071e1920de07f8836989b37c462640278bb6009a06ac1f501a9345601a8d149be3174c6f8461d87461872097c379025d3d4e384941899f318c467c4277813609da3b6c0230ed9182e180860a802b078c00a4279852209e2791d41527453c7e33293f49e2b13b48464f0d83c64eba77ac6612605150e2a18a2e80e71adc0394ee98b8647b48cc9191084609245308edf914643248624edb9d6611ac75c45439426150c5134ed99dea25ca76bc6670bf13b5634f8c409da310549034ecf8d0632d2760c427159d3aee4b78579168d3ad6552857912bd3ac642c87cd241d3abe56c857515b52d769328b5c97bb0f441e78bdc9ad335a457c4eab84464cf409393988c371aa4975861a9d4f1c143d386c30b26441c3e0819920913a863618d22932f265c2bb899c9d2f164c444434185ce0d02734c1891cd252d2748c70d1f852a9e553853f154536366c6857f0af22cc2747cb5f0afa25da743c94f0afe2982742c9790afe2ce26c6cd8d12d9062e113818a956b1acc35a8ab49cd3062c0928188966b2cd42bb8b549ccb2aa45b38c931451394e96a8b5c9b6f36dc4ba4e4da54629b271dcaa70af62a72719caa70afa257a718c05f007138b654e857f12bd38a69fe8b5c9c4b504c4e34e23942215dc50a485fa51a1b3c09c885103aa1efc42f4e1b8d5a199c8194e19954a15dc54e4e178a82270a70ac5411695384e14f88f89c1f3c643804e0d8aee2892702c3b7237537fe2ca80f29bfb50843e887009be310d489f4de78dfe16ea6f2c921210219fc25d4287a31a0a1a6f0c6690d5a10dc81982ed20bd377e4e3857b137137768728f6104be149478e4dd980b6017c0ed4dd78432076a6b6c5511ada16549564dd58b9e48c420792049ba3253c2be8a6c965b05045964dc98e1a3be26e3cd070ad52cde59b8b5e9a4326e42bf89368bf719a46904287850e0c3417940c5818a17ea6e2cad70a7e2b6a6e1c48301a648c213ac27515f9370697581869b7f034c24c4dbd8aea2d5a59bc57b166d36de2bf8b349b67008405e473f8e7e02f49cc4dad876a076a6d4d11d1339368602e81da818b031424b438582fa05941c24d9b938614fc4e343cb87a603ca1e4c3c9079603ca6ccc385079242921bec40f23e90dc61b8837d030d363e179915905ed36362bb89709b0f07f40794d858f4e0f4c6b64d7fa0de48f26bdc225019135b62a8870522c235b26bcc353268935d62a8892885030a0499d4b2d833a443252fc57d14bd2c6658c896a96272cb42bd8b12927f24fc2bc8a14963315f458c44b98972195a565c0b703ad2b16565857b158906c60d890fa9adf35bc4b54d738aee2c426b7c579162d1e0602087808cfb19f490e84ff219d16462c890ce857b461415e481d853e29ca40bc81d102e4b7a6b6d3cf01e52a6636187c90d5125764ae857d153135ae4ae8579152d359606e8f0c9ac706cc4254d5f868e10826aec1171969356e1e1940d196921fe0f0804310fd35663dd93989aaf16542cb8d55878a31126a6cf91235e09246a5c1391a89352614f8671247e381495248c3896a230a6a2d121214232b26a1c31f195935060c58187041e056269ec7af1a73223c5394d35876e02dc97b48a3876e228a694d02705e5349ea03878898831a8c3539042916b19bc1978c808a2f22d41e08516803b00746204d23803a3562683c01d1a0d342e00e8d0a9a4300747c94d1d803a3dd21f7c01d07dd2cf600e8b3c84ef007413b4375803a0dd23b6c01d0ed91f2600e87c8802300740084d01803a408a064c01d019133ee00e923899a3007487f4cbb803a4d7a65ac01d26a108a600e8228994b00749a94219803a0862650c01d1a710ef600e83bc98f7007497f4c45803a311262cc01d2445313600e903a989700748ed4c49803a45c261fc01d22992f7600e915e964b007463d4ae7803a439a48bc01d21f122ee00e8f1481e700740794039803a00e245ac8b51632245c28b88bb0d562c9245acb1b15ce25ac45a85530af216cc58b4ae795da22ec28b8b1b14b62b9c9ba83cd1426446c54a4ae78e0a1aac4848b110aee2b9c58b42038406) (q (ReplayFast.packedGroup 6 0x2bcc2bd8afc80cb021c032414b8b9e3a8200dc01b02960d5c1ae850b0a3b296c2a08a688a1736e42c0435d86ae052c3398e8686af052c00d86b506ba1b3442c87cd10a21efc7ac91af06ae142c28e879d1c36255c0da81b926fe25ac25083af259125ae563854115ad255e4b7854112d51e766dc8d03093e1ad43668851105a1e740dc90fa8f3b47844bb451d8d6a1b344288f59235e21643e68ed91b360cbc6a9879c8a170d5c0a5853b0a16146e2d98d8c8a173b642bf84499d962cca1abc6b506ba1b344288f59235e04e40a588590f9a1b241ab8d4d0a163e54224450b881a474c6cd43578d6a0d7436688511eb246bc09c814b00361b241ab8f950a1611264ab92c886af1ad436688510f7e0d5c072840d192637121abc9ef04921ad4366885710461b24334853d1fb62cdc1ab8d9a82970d74224851b02961ad44cc832f1c2207fc28e45818d6a1b3442b882314e20d5c4cc414b8a36006c2c0844906ba052c35a86cd10a23d648d78eb112824acc0dc8e108297178c0a589a9875e386a0a5c6b50d9a21447ac91af10b21f343df814b17463f644d2451b8b02112400d835d0a3626a24f8c3b71c3526a635686b50d9a1c1477e88ae8eab1b24320451b8d92112435a835d0d9a21447ac91af02723e542c088590f9a353410e81ab0036178c4d4851a8c8f335466e8647198116063aa8e870eaa112400d86b506ba36342c085b30aa221d43668eb10a1a286a2c0c35d1b1a1564382859f0d5a178c33490fd0d6a1b3442c87cd10a21efc0a5857f0b022b3a0a5c14b12c91d5622487550c5229842868a5a905f0edc81947558892087400d85e306ba20bc3aa89578d6a49ba3aac6b50d9a21447ac91af027206ac3aa8a1b247a3832417c6c90d6a1b344288f59235e04e4285cf95043a142a28dc6b514be1b32224c4491ba21124417801b06ba1ad436688511eb246bc42c87cd0a362c64288879d938e3f644b9451b9b723a3c4ab849f1a051126417801b0f3a1124072851a8893199c36488e714e236e42ab838f1d7e11242f9926288933afc05b83b7058206ac656926308924bca3cec1ab003620bc2f186b506ba1b3442c87cd10a23d643648d4d01ca293c3ce8557071e0ce474c832f065a26223cec6b50d9a21443df8db90f3920be7b6835d0d9227c42ab882f071e0ce49508dde905f39341db801b0cd21b244f885570d6a1b344288f5913de46bc124813923c6345497e8159242620bc93b943f071e23f46a0482f966e260c764882e93e306ac00d85e30d6a0d7436689f101ca393452fceb10ea9293e35a86cd10ae1c94445875493e3006c72686690d6a1b3442b882313de09247ed8b3706ae377a4c1c863166d1d560a589fe86d715ec567414b93de1ad436688511eb246bc0258345109e1edc3df8e1326fe23e47e3836b024608c412c87550279006e1ae814b0036135c29d8673129e15e42d98a6a8ce729a42a08a5b09ae18a610e862889af29a429f8a6c80371ad436688511eb21b2400d91af1c1604e41508f950d6a1b344288f59235e21643e689750372491c4e442a19c2a2c6a0a5c35d09ae052c1508a6f1d0e130c2cf86b50d9a21643e6885710a21efc4a7857914d6160452487050b2619cc457ceb113d519ce33583af21fa228434a92868a3b253c2bc934f14d50a8635a82a10d9a21447ac91af0a3a25d2150c6b50d9a21447ac91af054214760dc92028297052c537814b09ae087428e86298e0a405a28ec6b50d9a2144416881f0a3a3ba452d450b876e260c68d414b8d92135c35a835d0d9a21447ac91af02723e540d582a1068a167c42c87cd0a2e18a46a686b50d9a213c3db936910b21f3442b872512022d2c514814b09424a9428581070ce63df2314c21d0d6a1b3442887bf166a18a491e8d1b115e2b724d4c3b103aa260e0ed912b188d18a635a86cd10a21efc59a923d1cca2b7226bc9831ba2260c1ae8e290d6a1b344288f59235e21643e688570f7e0a8426b857f1e9e15f42bc81b9144e1604708866b280a0c7c1d786890c51260e4d48a6f06ba26a435a86cd10b21f344288f591ca635340728982935306ac15086b50d9a21444168e4d1dbe14760cb851b9492384c4f542a18d6a4b949ff804f0d9a214441690ed0b86213c3db87bf1eb20d148d7824b10724da4150851b0a3a411a0a5c14b06d5260e4c189f11c26293a4c1c6b50d9a213c3db88511eb227bc4c18e131f8e263a4c1c98323a626a22aed37f035a43ea28fca5f12990d76670855d06ba1ad436688511eb23c5c28f8a069e2f1ad436688511eb21ab4334896914a646bc0da870521fa3c5c5604df3a6de1252670c35d15fe338452991eb1f3d36562c98df299c311a435a86cd10a2338452986b5215a1b34428881f2332013c41690ed0b86213c3db834504964da44238af91e82048428d84c31e7d33866ca8a528abb50041aec55d19c20d72623c38f188d33866708a5323d63fdc5038f9d1cfd3fde3568fc5876e19a48194f9d849a26aa670c6b50d9233847ca435d8aba3fdc35a86c91f2a3f141ae8f9d0a82145a7cec6b51fee1b247ca8fc50d96214440f8f591f393f1610e912123d644547e28afe9f2b08742a88f952256075437285bc9fef1ad4670c13919c2294a2ffc66724ea17fa2aecafd0aba1444576455d95fa157435a82750d96215c411932d1b72) (ReplayFast.packedGroup 6 0x6c0d0895f1e3e1b2446883129e3f3c7c02e84c091a30b044a181a10bc611a4245848f071e329c7b243138036250c2e88f43188e0c4c468477d860a1df27b2ce551ce60dfc66b47558eaa250a694c9430d92190433085d12039257e00d8d291286329c805494f929e25048e9895e9e8f09344f74d299a52006c0d08f47086e1b2429e853b0e0a49b48f586cd10b21f3496d92c89e8f34a43648f651e8e14f27b2c01b12861b241c78ca71e5634827a3c53b0a35353e24585569a53006c2e886c91e8e34a229aca23144a284c51585191eca14d2694c01b128606842f186c923b234a47a18469091e0e3c653833919ae39546a78e731d320b241bf4f438d923e7c00d4d29803606844a186c90916190213fd18d04fe34a2799c32f10c53cae4a181a1091e0ce464f4c4f83d2313a783c57f12c9326e3338f32872f0e5c5604a0f9e6202aca1d87011e0e326a4dec425092e145a45ac5690195033650780cc8563250c33083391bbe2cdc79586b1231a021c45a8658848f33441238d22848b334469140e38136025c06b80e3281503a6351867b10f203a43218c671e8626f493d82b10dc63c041224f478cce3d1c2fc503b887e18fc070851681d303a46ed865ea05b19ec4904fa3a7ee1bca584cb090a2d3dae7b58fa3227133260bc85bc996714cc659828f1991283e1978a0ea017174433086c30cf6402c2c843e385960f8c92e50278aae19047544f4799ee190240bc81723312c8e21a85fe8e333d1c07944b98cca12e437646f38d0219fc07944b98e321bcc25c4aeb944e15ec50d4ad595aa143c575434180b60d024dec2bf1646412a4ddc9bb1379408e4dc857713894076361867b0626401c780862e936726cc10689b09cfb461498f47278d6a0d343934a0f8656283a189c67b06264f2c73e496f92de14644b8501b9dbe006a805c92118de18cc1899466964719ec2eb8b229ebb18cc6234b2388ba1404591927a862b1c1415f85970d8619ec1c985d71eba39f41eb86430c5e0c5449cc45b1271400625a93670ade1a8c37986549ea33d440d04ff38a324b8a7ecc6610512329c27d49bb8aea15ec4dd4fc7926e15e44e24fc39b36273a7cfc64112853cae0d08f2b091e22f27cec5930e0a4d3c0be85b49d9710cc7658de49f2b0cac6404edf8e0a19ec9e582bf05523b7a7aec6c30f0e189a7a7ce8f0ce24742799c3f70bf93c5e807868699ab335428b4e9d8dca154471e8e9c9dd3379420890809dbf165c1eb4ecd8d3a1bbc32b41f583ea069a765cf43062a0f5c01b91509d932a9c13a93a51b893a9e2cd930c87f301041fc43f7882a0fda750c68118dd2a7e28189148933126454f851689732cfc04d8649097200e274ed16101e53a162118f3c9d0725042bc8a249be737cc26f4e7d98ce1e1c0744e65a6fe3994772476b853a21c238ec1df0246064c3b591388c9f164c327871c9b7b198c8194b5f9b7a2d7a732c29d031a21c272dc1f5075538f62a886e5279d385665084e29c27279c9a140e181c211dc2388ecc9c234fcc1794dbf96b615e44bd4d898cc6139a6a9c4b32135350622d84151b7e18aa49cc45d0bae24e2670c2f105f61994a494cdd884e286a120c24123a9335631c8a94966710fc5994a9f953e4d1a660ccc108ee11f46724ccd806a1112663cccd08e63a8a660ced308f233d265bc5071bdd329e18987ef1241322e6458cae992706846509080991711cc7374c479e36184c6374b3f8cb2196c04e86489667109428b48bd917a494c65382931c9d22f673388bd1c792c7e65384731cb5191e311916c858f38dc69882c71cb9090612082930c8d090674182411d392c6e65b84731cf92c6694e8b6e8c2f185c3c44b0988be337a55bc03f007a0012550c0ff04152a7e645928891bb23749244a9599b611cc75c4a93a10645b47d948dd91ba362252fcb1f198e2d8252ad0850d99293e2888073167d1f064a0857f1435068e1ea86c5079a164c1c989150a0612f43e08035034527c64a7857914d526a6362839292af25a42bc8afa927b2d542bc89748f9344d43cec7c919f516060ce80388037160400d8aac8b03006c4ab801b127a2a3c3ce85811c5a290c551895f0d661b3442888591eb21f3470d83af150e3ee40dc9247134524f63ce8581003624f44f88957951e2a8c4fc86b324dd24f600d85810f3a2a3c70c8ff713f20cb44318ea71555239e9db893c8b031e742c0801b0d92255c7199319151e36e455588e710c60cb44fc496392c615e455b4957803616043ce8e3312ae039436888510f7e27e45218a87068e4ca24abd0f11c660edc05b906b09ca255c12e825b266e00e24abce330da221643e68cad24c60c7c21b8a950a220f6c549479d803629522c0c01b1c75142e54f8aa08037006c2858a730d6a1b344288f59145a474c4e6450b8f3a0b0400d8a7312ae178c2858581149e26a45704a4f8d6a1b3442c87cd109e1edc42887bf1eb227bc1a28f5d00963b941ed8fc71e65160600d85810afa2d822c0c01b0b0225e24abc01b14e61ad436688511eb23fca3cec58100363a12339cc6b05f5160600d86b50a161b3442888591eb21f342c08d4d14e5160600d8b390b02006c35a86cd10a23d645848d1b0d6a1b3442887bf031a4dfc00d857715c2067c5ac458180363e62285c01b16050d766358cae86af04e41248fc2810f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1672206c40d1d0d133e533850f14fd104e5ce8c01052a2f82206c0651b6e4ed469043978c86302a158c2b11a410dc6347883b1eb24822189c4cf0206237a17cc32b05a10ac69da8e8684ff093c134c25113d5091e72993b51c99068e39f83bd132d06865f18bf105222e7a0b8c42502fe3b6a032c0650b9e038c15c885f0cd23f6c18986ad0d9210340d08171076e068a0d0c6691fb6173c15c927d1e723a64803841119424d6402b867b0d8e155c1b8859082e349f43638e4100ba104c2208e1105e6103c055833f20260a0c31740e383420c4c03286c70b9e038c0b8827f1caa0ffc7ed86eb048e09a415e8c2b232623d213fc17110be1b2429e853b0b6647ac96491c11d621b3435982458aee2cba0b8c0e3062601940d086c70b9e091472a863307fe3f6c375824704d20af46158099012e46b4817817102de3afa123c0e51e760f3c6ba424580ca217c189833903421b24368885110b23d643e683cd048a155c72692731bbe091c19792470b521434727824d143d091e5039307158109163688e97265e3ac438b41a181c6068c18940e380ca19847ed894306261b1c623867b079a21aa058c0f3044a060a03acca11b8d019628d82b1076e19a429a80b110be0c4c206806510be038c03a80b104ea366c19789831f31038e29a843b0866217c058851b05620edc334831327ee174463d827f20a6312c0ab8b2d23c501d628d82b1076e19a429a80b110be0c4c206807500cb09fc15c85d50d4a1a8c33483b70342038c362806519a2091470281411af20f4c98f86f505e6283c19f40758a6a0c4c42f840d056219a428d83b701621b443aa80750baa0f4c98f82f905e602ac19f40758162478c18986c50d5a14d421d843310be103415886690a360edc05886d10eaa038c63d8a4f137e09fc42c87cd10a21efc68a8247053a377c45e831f00ea0b5c0eb818d07b60e5a3aac43b08661b1442887bf0cd21ab49fb85d118f61aa413f90531a0e3ba45318ad3053a41ca206c3cd06250ac642f80b10562068420642b190be02c4158840d92be1d54206495f8da2214442b882d0e4a3e6459b84c715e6222c50d47559f322cdc6ef832b10c50ac618980b105620f342068d9b1b8a393459b8cd7260d0ac629a85d110be0ce44a1848b0cc2293c05882b112bd09163568d152692091229ac75501621b2429e86d110a2215c4168823130d0a1e38292928163146c314851b0e0a3814647885f043a4d3c058929d23d64b241968863220902c638286d110ae213c39287fd1f1e4cbc882888b0a690196058814300c909fe13f8286826f0ec41a7819b0282055c7768136994f03f46cb4c9382863682647c1a11286146c364821d0e0a12e432041a383463db228dcf6d0626068c7b681a112861d54245851a988314cc6598ca2985710cc3568c7b0c36312a527c5fd091e17e24dfc2b909164eca0d1c1a31b19265e9928db311d51cfe11183b50e7d104e363927d0882104c2078eb719864e9c317495f92be377a15ec351191d0aee36385f105763bdc15e80f11881261e7cc9273166e131c52748eb84463aac6ac48e18e0e1bb242fc3c3062512e624585bc86270c4c71d831311d63862189c3130972377a189c4b92046238418986ad1f8a12e41898c2b0036324c4cb89bf04460ed435a83c1134a217c7068986937f30ac64984b9137e15dc4ed4997992612e44cb4c938626384c615c3130d9219844a181a111d63a6432086610d5a40cc1d88dc927ee122c7658ea1125123ae4758312929f0a74490482f8e0a30aa33fc3b1206512e625c8313129e3fdc8f144b9929e12e435686691e5e006a25cc94f0d6a0c4c1db91bb0d9a324c42c87cd264620bc356867f11a23f8c09c84b903fe491c13a44b9876e115c721943b033a066405886f30bbe12e2468c6690d5a3cba33fc1a10626253c4a18ca7192619a435686c90cfe34ac7848d4f07ca22f233fc943194e234433f4c939fee0c4a4a7ce2d23c638b41898c93003620bc35a91ab129e14ec7a5494f9c1a253a716c82f0d6a46ac57583131926384e70b801a99271b241898c93105e1ad436688511eb2474c50d86b50d9a21447ac91d30af6289a649c5d11286329c0d093f70cc21ab46e4838f0672384c7958c9f0a76190479c927d00ae31ac47e8111194200e464980dd0b7a31bc20986e50c221c840eb482f9c9a20bc00d83132662385e111934e905f385c726866106261ab441786c9062638b41c78943194e3cac28e4e2d8cc21ab44178e13871e250c65381a11e560ce479c927d1f7e327c02b817511fa384c64980dd07620ada70bc66106261ab46e48e4c9a53385c4db494f937234a450d43139c5a0c4c74386b5068a1b344288f591eda1c344a7857f1a4248248de8a1a929f0c4c7b6870d0d6a1b344288f590d5a24dc8eb894e9d331e9c33d86c3200e0e4c90c4e558c664a02694c6b5237e474a66bcf5b1f4d257e72a8cd7052a3a62189c01b12861b240d08313194e10dc33fd00b0c8115c625a8655047a0ab401c8d070ae2442409986f88627006c0d0895f1e3e19849fb86ad0d920c4c6948fdb0876363493686cd10b21f3476489211c221a0433f8e9d1f863eec13a4ec98a76006c364829d05523b24819870525e23a72764cfc31d920cbc13a4d29862614ec3648d290b6614f2694c01b0342257c78f8d288627) (ReplayFast.packedGroup 6 0x223c428881f1eb209c47db85e91d82095c2a8851684e329cc88f8665279229c201bc0371a6d095e11191a31d1209c41e08d5684972f5c6088b9f10fe2f22106c9970e7d080e11b931e8363098401541058cc61bcc9f74073856201cc00d824b0362041410186b50d9a4edc4f7824904ae14d4428881f0cc6193c25a8f3d200e108c938857d1479080e35a86cd276e27bc4288249103e095c29a8663096a3cf4803842324e22512082c1050362092c35a807300360ac43668d1710a21efc101820d0aba4fea101c6b50d9a21443df8d170c9e50042ae9402820b092c039801b0562080c85e81b100e64edc00d864504960ac4101820d0b3e4fec35a86cd109e1edc42887bf06d23b9439390fb216244e4082879b0eea2032106c07312ad080e35a86cd10a21efc3278e65280906c612586b500e61b34158801b036227c4428881f0cc6193c25a90071e7a108c938857d150106c60d8824b0d6a01cc36688590f9a0ac400d894b13e2198c32784b5047e401c1018e85041906c6039824b00360ac416c86b50d9a21443df84090af2292c52b81b126fd102635a86cd10a21efc327857d1cca293216cc24b0d6a01cc00d82b112962524366885124de1efc49d8e6512aa406c41f42578cc60ebc15784c1016a02bc249809718b2396c5ee86f3095e196a125ceb500e60ac400d864f1c6504ee52286b30d6a202c4fd407387820b64039813b0496095c2be92d3138d095e9698936849701cc719413b9ba201ce15880730cd60b6426187550ca228241a283550496095c96986b50766170c68b86cd215a04ec4288857109e20b442388230f6e43b420493691e7e1c6c7b788a10c0e48a493446518eaa0ac40398651076619ac16c85c30f021ad4366885110ae259448188a10cde0e4c4b7478192b60d1c1aa8251126501ce16c80730f0220e49db857d144d20e64738345084225023c0cdd100e721bc16c85c30562130c3aa93b70f021b444478e8310a2215c42782570496164c4ff881f0f7e208c3db8d1111b627e46778839068e310c8f686b50812048451193691e7e01cc5154755856221bc4f885931a220f1c48a84ad19690b663aa82d910be4ed44e6485f91360ac485e866b096a217c8038423041a3a3a44dc2b10c9e21e69da8fc6877b19ac8e28f2d0d2e0ef216cca7305b2374242fc707076619ac7fe91e5233a1a540578b3c85b30b64158483f9292251c4a9895912a20d347f9480b84aa3f423aac755276e4ed44c447559ba20ac43aa93b71d06193c516478191524b223aac2b114e60b6632789f0847f12d411f86a305b10ef6157915d22620ef2399c9630afa15d44b045358a6a27c237ac2490f5d19b60808085060242aa2eac7050ba917763828d6d01ba17561ea86c50de61c042ca83ca8b3b3d5c1d0420392b227cc1018a808b23152476f436d868a46bc1b6813927a514d69db8e82899f1c149ab41a38526068a15ec5db057912de2eb88cc89331b8c76644938bba354a233c3b311350e7e8d68dd686a31ab41cf42eb891e370a16cc80b0e65068e276893083430d4468e40e999ba0832015c3c300ca103407483c103423b9c364802b03460fa419a86ff03560f642ac84cf239614d476784e90c763b0c70f81e30b4a338c78641a1805603a420683b50e0e46dc0d08683196a226c10f80ab1b5a05cc6ae41a180561bfc032840d01d21b240d0863b0dfe0f1426786870a06141c2b5852104360ed4383840109262ccc24b8c93088d00ae20680e907820b640158ee70e0e0bac23383c723e212dc24c853587820f1c1da8cb50132025c8178d32896f19948478e3f19750bae032840d01d20f0416c802b07d20f1c364863b1816478c47582eb1b9100ae20683b501d246dc1e082d908ce32d401584998f4e478a015c3190d92019431d840d01d20b641da91b70782119c65a83c523c606ac2cf8223005616547448d7502d63c8c0bf843f230e39646e78ce50f02389a233c3b5043e34ac055902f03b6049c99242d987820f1c0748065081a0ed438386c9099e34540ac8467066a3b9c16c91f10b3232d404c90e285b33b9c1f482c1035618ec18c886f1b6a387c6058e571cee3b146e58cbb1df20c240f084e905b20bac7458d510126011c07c8ff888cf10341e083c501d20ed438391b708ce1b0c8f88599196a34ac41f80ab0dce1594670446786321b24032863b081a0ed407491b71c2e133c2338cb50b3237bc34f856b1d1a12dc6ef863b274632a4249c17f212e124c81d446787820ed438380df043e02aca1d840105e24c7c0bb8173028600dc23384470931133e3328d2b1e5e467434a8b3c83471bfc0d0cc3523c503a626791e30d92019420684cf01d219b41e0940d078a0f1c1da88eb1b92279c4948c350b2a068c087802b204643cc6ba93250c8600cc8a481a081d31b24032840d099e1bd437e859107820f1c2ce90030a0203a42ea89ba81d303a429a45d58e0e086c1da84010c760c642ea46f58d92019420684cf0b221c1c15f83190d92019431d89bb00ca10341da8e530436298c1288e5707d2175665489e702e6076a2c8c3c1281a0f141e388eb13ce30d46ba864310f2420c5994247848e377a29ad0070cbe1b9c9c344cf80ca103470b84cf1c9a4ed46ef44cf8782133c55a86cd10a23d643df8a8b02720ed410d81d5031a22b456a451b83ba)) (q (ReplayFast.packedGroup 6 0x25140cd819d030638e40788fc923bd16063349263086a492c0a08a1b128a3f020c1c18309ca160250dc6ad11e523a612487cd1a95230646081391f721eb47ac8fab0f8e23a483948c1816e0edc89081d903fe2302133c66b04ce3eb217cd1d3049a1ecc3d182f8941f03fc7be4a0d9b72374a504c7090b6914ce29988bc93f7159c92149938d62264c7d349f5a4aa2c6a4f9c4c91aa127b61308be3137f26fc9d049c79bb2097a4dfc9bf150629ec4fa49bf93ca2a0c51f49bb8d922c8c03249b3876a1ab438390308db71afc36d431b8b9e18c435f9205185e03c418d845f1af926c613991d306523ef24cbc2490055261e19582731f7a474a4c2c32912b5260e1e6801a92df1ab487e49658bc6145a1b8cf9506e24ada4b1c32b12b5258636385cf1be244fc21e920525520a12410c25124d61e843d8882124121a44616495f9dae01924adc24d266a40ac98349599862145a4a3c473127520fe41f894692ab2c7c23e84711945252e2398d929293320c2388c7e928f26c41958a0c87971e9c1ea83ca928b097412d803892772adc03f49339db225ea498c0ff010924b6037809509e63e6a494c301051e413a491c4d1122b11ac39d87d70fc2101417a842b0c0233f2482c6e309cd0a1e143940f14b20934506490385d647323c3c7ef0f0d23d65148c5f14dd124e5bf8abb04e62772157c66719ed08fe356823f0ba241b41578cd90926316488794171dd64bb2386c3b50e1a4402473cd2708bd0a660cc829891b7134478282f4919b184c8b640fb81f64242450c4eb098a215244ec3a52281226e04991c889f31d643ee853109f2506c1b24839a52a3c72299c8390a66226c1478cb30a5e319244dcca30a5e318a299c533052a0a4c6d2487f865e0cac503483990fe14bc6d3889d18d11e2641c878887c70ca41f1465f8cbe3c6c48d47878f0e3eca447c0f11ffd221e0108ccc90ff32cc725485f81ee4f6c3c24823a10645b4380411789c6045c411484d8136225c49646db8c621b6a41fc32f065a263a41cc5050b75208e92080f2901700d405b84e51a691e6e78b8fb28f0349e401c825d18991d5663584e08e7f1ab42e88cd90ae11c6e35587031df91066841936f08c610642b546cba6de3d8c26f46518cde181e2e886548b33104c19690d68abb10d421e8c7a8a6b14f481344c18c763942259c3390c863942255c42323c9119e33d886a888b02bc08b4401920a289a134c269049e1002134c269131110e66d4911d049e27b2200c255133102ce21c80b323c90ef633184b50166138a1afc4b321890d5e91d8dbe862b10fc21242878bc6261213fd34927f203ca138c057088904ee1388073043a04ec29d818084cf02cc679413b80e2006c331807302760edc1388267196240ca133c073027602dc1db827100e2006c2f1821d0aa2099a09dc07304e20a1c03980710036198c13885510bc6145c364864304fe108c1c782610eda04ec365885106ae0d7c1d8831486bf087426082671fde31ac54a4357903e49c403883391d36178c14493a313660cb44c842ad855a228a133c66309c6139c49181da8477099c11b823a84ff137c78d817084e301cc138807104fe119c20086cc84ff01cc1388071003609fc065c4b5019509fe039827100e243c49488e7f06ae33ba138c27f04e201c436888510f7e006c03982b106be0ef44f544678d6a2a9a209ce2b15f5100642c87cd10a23d6413a84d71a9a2a9a1f4c17d02ee44821dec8590f9a294c4ea8a6c8563198c1d882b11ef20ef21afd3b700e2006c4ff8e651f110ac60cf900084e3435c9db929084af18bc2428626849716649aa41839cf61eea038c07304ae01c41e081830436080e335870707823d1477f80b722424e6409393250caa1bfc884418383aa0fb40c141d5a3be080c65641838e0e19ac8ce88f3016e1b242f191212732049c99281831816119c32d863a83070fa42ae407180e6086c039825704e20f141e383c1281a178c13086510d920ed438384010c0e1bb40ea8f4509820f640d5827f22561b44428881f00e2076c0568d5b020a060a038c40102ee01c20c1c5e301be092c0c18c230562022c24794348497178c0bf855708d2092c2118d4f0bd22f5c5e48bbb173e012c9c7424b88d2037c29a84df049612ac6828c5123e218ea0eac3b50e0e10040d581d521e64b7409c835f00e310040b983d9082601c232dc5990d0647c2303c2570cc609c4303827f9b362a9c26b827f13dd19462f1870700e6095c1da86c907d219443768c0b0cb6044c3218f5f091639a232dc3c50675194603983b504ae430405681db0272198c138835f0c0f193c9db86071a71193e4c493b513d5181e9db824f13310d7e6cd835f09ad15768ef8cad046e436a29acd6701e5104e2008177082501c65e28b9d17c201c45e944c182864b9a204c4b50cc602b427143bd896a45fa0ccc4b5033215ba158c26117a62f8461085a506cd09c6039825704460ac405b866b273230d40fb827121ba0ef447542b180e6178c158819705b330d42c985950b2e23ac0568d5a8563198c61a85951ab602b47af933d09c6018425988a9088909c611180b7273219ac42642578056092412b82710f5e135a138c6d110a23d64015824904e2207c44342719c9a095e03985e30362095c29d802b076a088c6ec8265046e0f0412485e30da2) (q (ReplayFast.packedGroup 6 0x15ec5a441d983b20a7471742479eb24a6c7268fb70492019412341c78196478c2ac8087041e4a6c156814b0356006c71d86450d6a1b34428884f0f7e1edc0e382190e4e3b949bf83690e3a43ea0e3c19f0d35032e10781c7055a2c141d98a7506d62b8c1a380e70766052c4e7825106aa032c5b741c786a2083c15683b3029602dc0e383df04921ebc26b86d11de210021efc3b307be3fa452943df829632b418f83dc838f052c20992910f5e071c1ee4351841e0ab41d983df0276052c5828351155e2c1407383b302960edc158819f18f229d45c28acb02721b740ff91af04923d6465687c71c390f7e1078b63079a0f7c57e4419a5224ed493043df841e0ab41d983df14924ed44d343df841e0ab41d9814b14da4ed47e183de880317a42558d3c87bf0d1c3688fcb1b4623a442c43b3829605045b48aff16ba0ecc00d82b115ba230453743b3829605045b48aff076632b418f87431c162da21d9c14b02820ecc53743dd8b52169c1ef43b38492052c0a08b69079a2b741a38e0b1b450eb67dc87ad1f560d1c1db88a3195a0a7418f83991ac206340ff8aca86d74a6c073814b076e067c63c8acb027207fc1ee87c71eb241a41b0435195c6230453a42ad95d6083c50382ad1452199c51789eb0296435c15589ff06a210dc8e68a2b0d621b344288f591f6e09241b54351841e435c575814b055628bc50382ad145227ac4ff83470a86368c124835106d726245158a2f15d63d44197886314590d4635686c31186173c00d906b0bfe0aec21e855d057a348a156c64f145d09be077859b0f35083e137814b041e2bac15589ff140e262419782ad13f21ae47dd8a2b0f8e3d644f58fdd1f2228a4124866726e10ab61378339140e083c4f58989065e0ab4124826914522bac3339371145630dc31b8419144e169c5118a13089e3a5436b8ea2855b052c57582ab13fe3edc7ac87c71f7506760ce852326cd0aae15880e484df052c38d814b076e1aac6ef870304da46ec7cc8e530b86021c1979227185a3932133d2d31c9908661b58ada841f052c8f1871b21ad071e1248d4282973744712814b1c663db485e8345038e38a448992d31d1e230c8e841c7829638cc71290bd1eda1ab433382190dda071ca0083b3075a1004a02898712c63a3c8e8867b0c0d071e35690bd1eda199c0a58e331c4a08643768345065e083c0e38267280a0ebc891840084cf3db4333814b1c66419c35c824926e23a3a102c20506a210d439f83b8841f0cbc1ec820e843338940a58e331eda42f438387032802071c197820f8d6a006c3288c80829709bc0e3814b1d1e1ac436688570e4a21446e8820f0802224c71482ab0431083e1378dd1038e083c71493b51c49083e13781c702963a3c3588f6d217a1ab44799401055a218c1338c80829713ec10790bd1eda0f0ca008e25065e126429a8e9b1c52302c19c830f204a3ab483585cf0dda49e44828cd90aba052a27dc38728020ab427d8535a80209bc0e38f6d1c4a126471485351b7214f43a14535838e3db485e8e8f0c82218c21b820523a113eea00826f038e42f47b685711c521ab4333906b0d8a0ab42c085f9227e10f42ae84371a46096c27d8dd5067214d22c0c5d10b9e47444318e8e8ae3389424cc26f038e4ed46e8426f841e3db435584991c523894137892728020cbc38186ed0cd609a4272c26106723942137c4991c523894355820f1eda09bc36a83891ffa3744a0091d109633674197922684df09bc1e18e2508020cac24c8e29049e0ce41308e4684df1aac1078f6d0cd609ba24cc6ab041e3db4333826e86df199c36086ab18aa36e42e7843d0aba1aa469184fb1a25083e6e8820f04320ab61978e24841f389410c91b3055a0944714820f1eda42f4421868b0cde181c7a742ad855a10041d7940504320d7e8328fb6855b083c7478219055a38921a5c24d06520d2a156c24d06523db426182ad1c520aac1a5c83b10860ae63cf8f590f9a0b4490483611fa60d2c83d42ad8652489c5e842ab9eda42f444592a504cf19448e8420f841e08661e19400841f1bac85e8f6d041e08648e8420f84ce389437286eb217a083c2008dd1075e50141a38f6d09621b1c37482ab1c5236e42e786db26e218c466c920506de096c8358d22855709441aa42679c4a37447b681c7276a38a46dc853d0da221643e68fba843312d4803420f9c4a083c6e88e290652224c831420f85823db46dc89610c6214f40e38eb10da1066e35f86d88307252c62b41418d5a3bf40a09121076e2b2c093819b114609740c1419b8336050489083b71596049c1078099016e1ab410c8945086a13948628f8b075237348a04219828244841db8acb024e026450d8cad0432334c66882b9086a00e41558266843332b418583b702822b2c89081270336083c356819f116a524a0cdc14122420edc565812701321ab434f86a10d3a336410c8c4d05721b4c21b819a84cf3f343dd4219828244841db8acb024e02644a28df10da6096c34e8cd90d421a7c356826703372a64320418384b63eb20a0c18303360504107c20f0ba233649fb8945055a00e2107c43506bd066e0c183bf10160edc05b81d903d6060c9fb85d119b21ab47fe83bf0ae24bdc8a081350d521bbc24c8c71095e08620c1ca1b016e0edc334820f19a6498c271924b086a16040ec8fc104b6) (ReplayFast.packedGroup 6 0xaac0718363041e2b7409d8ae303aa2922033c01d0196104c0338eaf038e4a42033c0e306c6021c0a5820301ce04ec5ae806704322482033c01d01960b040a580e3010e080c073859900cd086615a8fb123ce17449fb86ad0762198c1fd8657095e334c62c80390de22f7497580ad073d080e355870319fd071e9879260833b0cb43de8e6481c7038c52180e30296021c06582c121e20aac5438347038e268c4c2824d24122ab43d984b50f46230c935819d053a2dc48408aa8838f038c00e8a8e833b038c5554149803a2c0208bc32906961a2a075c01d1605038e04380cb0296038c0a486ad01d629d43818cff25220634524906b065a071c5388d49043229ca075c1490d5a021c261801d0196052c0ce870319fe03ac5608eaf134a0d2c83581c7256e083c33786710c0e080a075c087003a032c08b80eb1356498419682198c0e19bc1c683da81d7021c06593070f661c9410c80eb0c0d086600e80cb261e104a08bc01d0196045c209919b130a498208bc0cb0582021c00e833920d6199c0e3826f0432093498387b30f221e8c392821f16d60cac95b930905360b443028079013e0f4c7779409022e297c310817d1d29087e4b180ca8433007406589ab139635244e641c78c620dba0cec0cb033a09344e7419d81ce067400e8b050432032a0cccf590f8e483a0a4c0cb0332071c0a480e716d2067412a88ff223d0526355814b010e1c0c67f81d515ba0524065801d15fe0866196835e83ab1aac0a580870e0633fc00e80cb04aa447c41287b51f6e4f0c56041c7833229bc0c680cb029226640ea911e833306645388a7514de021c06582c102961aac3818909252206341348a491186314c5394199810e032c0a5819904aa071c5af8b6d0d561c0c10783471f6e1ffc3d984230f4608642108b6a84333ff48f2809f03921dac61d420f8296021c06582c116be0aac56f41c7838e0f34043801d01962b0475788c3134a080c9e081d58652489a0e3c0cb04aa3edc3d987a3068e10843ff8893010e00740e388c3096e104c930829d25c1071e41d878f003a032c1608b6f038e0cac95b829b09ca19bc23c863512b1071e3e3801d019626ac4ea89e08333021c00e80cb0582052c57f8b5d16ca0aac4618add16ce26144e440e381c606646cd86d08333038c00e89ab1d62032a071c0cb01c60634194872309ae1b420c6c01d14a5038e04384c3003a032c160814b03560934071841305562b047db87b510b209d436840e3849a0ca405986cd1f4e1a3c90487b30f221e8c984829b05960b4447d803d10bd02ce194824d10a20ae442c40878196377c043824d1c99021e72680cb003a021c6ef91e3029602cc71d80e3261e0862071c3b1069e067c1d5829d07c502ce065801d010e377c1949066803b007405980cb05820f0c0388e3b1ca6071c071414981960b0413488f481d719bc95b401d8332052c0a480cb05820aac05989b3003a0f0c437807115ba2aa45b386b5069a0a7c8d887070cb60f143df882d01d60e642cd818d0e3106660a5814901960b0415580b3136600740cc83c300e106660658add16ce0a7c8ad8b64803b1c1c33184b508120a647a28efb0cae1974977801c816702cc53a80b31c9a052c1da8d250cce23540cc80b3019629cc53781d51331066605981490296032c1608e4d05562922059c14902960ed406582c101661ab40cc819d0e163494818866101ca08620cec0cb0582052c94d82ab15c506660a580b30d5a0ed406589b30e0e1bb43308f9912c6377a059c0b316d2052c72988d516ce052406582c105562b744b189c88167052c1da8149041e349406582c125360aac57180b31abe2dba059c14b0292032c16083b5041e349494d84b508120ef411d814b076a032c12a80b317c62382059c14b02920ed4692929b033a087c04d81990caa0b4c0598648843f067411e88710d461a9434b869d05a60264059864a8333052c0a483b51a4a4a6c04d86f30b360662108d335234e1e82107c0cb04aa0524160814b041e4a6c155866315c63ddc5b7420f841e0f040a588d50196095410c834711261ffc9288ddf0f1e20ec59b832b256e1afc2eb829b052e19bc23c826b1a3249ca107c14b01960b0407282550786083c8cc88250f6a08447c889a28423032c12a92d306564ac4543420f955a080c0658255029606ac5b089cd23a60cac17c87b30ffe20643c885e70536171428883128407052c06582c101ca2b820a4c20302924982101c14b076a080c69280e68407478c0a5841913662d720a4d1e30196052c33186670292466c5ae8eaf03ab0cac12792b08197099c10782ad0296032c12381d50cd6080c479919d043e084434b86f30ca9091e065820f055a286c12380e700e22d720eac20f055a19ac065814b11e6467434c824b1d4e0f0465d81d4855b091c10780cb029628bc1338071136628a2133c3c30195091e123820f01961c2c355814b076a40c45148cff13fe235451689eb068e09a41aa424782961c6c107c0cb15d6091c71d814b076a083c38591bb1ca61c547cc82671bbd091e0a583b5041e1c2c8dd8e530e2a3e641dd82191c9a0d1c1aa82511bbd083e94d82ad10a23d6410782191c9a265c7db420f877601c471d8e5300ca071e12489ef1c99032e0e383cd0196086410780cb055a091c42842ada5361b3436886b30892)))) (q (q (ReplayFast.packedGroup 6 0x78c05480151f361d143f8823b1f42145465784c3099213440898e711cda397c02b8e77091e071a054c0e309de032c1258caf0226397c17f8e5d047a1fd43f987e10fd61ce40548e71081613245c18747094614c46f585591b5e0e9c0d440a981ea03743298267191a38dc11b90ef0e220b041d3821f0151099e26184d111961044736423d819603d45f485150986132473b823d1ce1092e27780cb01ea08ec3fa84d30a29038e27780cb01ea39e43448e5f022632bc0718e710992145411d87f481c739e43448e5f0226045403780e30d12397c08a8e0903c6044c65784ef019603d406f867711b639b411d87f5102614542c684c30ab2486211dc0cb01cf1cbc72240e39c12023c06580150e56039a016c0d51cde39d40878e5f01c600b40cec6891cf100b6738840b021a38240878e5f021632bc0378e75019619bc0ce802d1cd9067627780431142131465587f50fe636ec14a87d70fd60bfc21588171d4900b6738840b021a38240f1810f1cbe042c657806f09de032c07a80df01ba00b472e82ff212221743f0860108a21a1c73b8529210239cc2458516805b0174738810d1c12043c72f810b01ba00b40a982dd21de098c2f98ef482a732bc64f83f91c6d00b60f1806f01ea1cac398802d0eea0672071c10d1c12078c0878e5f00de13bc06580f501c61cac39a872f0fba1fe484881530a2a1a2472e84030986232c73c40e3821a38240f1810f1cbe01bc27780cb01ea2fa407185150d12130c73b8e79047a3974848823b0fc2054a11ec8cb123218447c5423b821a38240858caf019600248a141538196043c72f86891cf213bc07a8515098647ec0868e0903c6042c65780df01b62fa422888330a6218046d789191cba3c4c403858d0ab24c6c25d86a9006a1b140ac40e3821a38240858caf019603d4001810f1cbe037c5f4830305fe39e472e865301c612f437d8f8a81c7043c72f82ff1cba0c0c73c810b047a32ba06ace750476035473881531a62043c0718e5e847b02bc26c83171cda327c04141539cea08ec06a8e710196054c39d872f01c6397c08980e682a739d411d80d51ce2105c06b8153195e044c0888e5f1c120c0c17f8e791cba232c32984c31e6a32341fa8e371aee4eb411b8e3082a7035473880cf09de032c07a81530e561cd440787f90a2a130c78085590b19087e0d78dea82a7032c72240d589de032c10f87f50fe61cbc3eb87eb0e72035472f810f0226039c69840d581960c0c17f8e791cba08f469880d51cda06541238153195d03563c58c7d0ab215840d580d51bd5091e97c8e06847b042c6578e771cf2032c0ca8e6d0086131404184071d4a10ac14a8816843f032c07a8515099213146988e6d021e397c181821e847739d40068d310216043c0868caf1cbe08ec34480e31cf239dc7388195114239b211dccaf1c12032c07a800380d21fd43f8872f002a000c03f40e38d1239e49c58e76801b39d427780cb01ea037c047800d1b5e01ac0f4881b0e9a1fc43e18515098613442648e6d1ce23c042ac858b0a5602068708e72801b39d427780cb01ea037c06e80d7001a382408894ad195e397c034803d01023e5c6f580e3195613447368689043f39e40ca8e7681c704b4657803d1cbe032c07a92f91c8a1cb439c80e30d12087a040c03d019603d439587f10102145434492f9043f134473c81951cd90226657803d00d2397c27780cb01ea03742648ca70a2a32ac16082c50fe2327c72e8f9722ce0e9c6f5400d811e39d427780cb01ba087c3e7801500d200040068caf0226397c0448e710992329c25282c105920b143228e3721de3972044c069195e022478d421f819603d439587f10a2a13442648e6d1ce23c6c2419381195d032e06f8469019639cc23b84711cda415473742199aee083e0a58e70819739dc0658469119a032c06f8e79041e4384736420f88f232bc08980eb8d12397a065c46901ea322c73781130216044403784ed08d6397c6988e091cda39dc04781990e72032c73c83030405032e06580ea84071d140f081d582d236ba065c1111c12078c06541c78822232c25e84431cba19142f9912f1c6d066602b81990986132488b8e7083330fd40ba8d768197015c0858d31022238240898e5f033239c4208817502d235dc6d7811b01961cec3ae836501d5032e06582e10be638da0ccc4ed00de042c69884c9022238240898e5f01ea066471b8047191a0b2439e87830eea1bfc73a85a5033b0c9c10541998be628ea0c6c2631cb9052e0d581af1bd6049c3164149a32a323416082c51c6e045e18b8e5c81d71bfc73a40e79c8a32ba071c0a7014a0b140d591771cb9032e22189d309860fd46bb408789da040c28a87f50fc21cbca5f406797761bb200ec14b01960b0403380e5010e2924065814b0582019c072808701c60d1400e920913490076065801d02960b0403380e5010e06645604087803a019c07380eb010e087c4d540e7810e032c03380e3065a4e94987829f1399021e0c680e300ce032c196881d2749019e071808701960b040a5806705560524073819d1491039e06582c1010e052c03382ab01ce181c0a4866f01c6130c0ce81171349052604380670196007446180e3029206344c389aa81cf021c03388c301c6007406580e7069a06740a48aff16e20632073c08700ce230c06582c10296) (ReplayFast.packedGroup 6 0x43c72f810b195e032c07a80df1b5e20343b9876f0e5e13e49eb819d1cde1a2473690a90c2639e2000c02d01ea08647048247000239b40738caf27ae1cac39887650eea03ec6f5801100a634c410c8e0901f637ac0d68d77005a04a4003942681f7000473680e7195e4f5c39587cf000e00b406d8133034a31d411e4053800239b410c80e7195e4f5c39587cf000e382401680db035e052c6f58e71026606942ac878a808f014c0a24011840e167c7988559025e064c0918dae800f06ac0008e6d01ce32bc63b80fb1a61000601682191c12091c07a8011195e044c08580571cbe34c404780011ce630f4737806f09da001c02381751aee074c022820901461cdc40d830301a9011e10c8e09002232bc02b810b1a6200047398007091a00b407a80db01ba04bc8748daf1bd63fd40cc4007835606bc0db8deb197a35da000c011195e042c69881131cbe00b410c8e09048e032c07a80db0b56011c0d581af029637ac7388209282213ac65383910752000400387ab1cb9011e0088caf021634c401682191c12091c83087770ff2098c023840f082239bc73884c91e29098e10c8e09005a091c83087710e7216ac0088caf021634c40898e5f01ea325c052826309921044738424783c2087e0978dae808f042c698802d0d421a9c06b8be9008e011471b8d77025234ea008c21900f2091c0088188829706dc0a541538a5e20da03ece9f1bd5004610c8e09048e36bc0f0807900d200b407a8c3d1cde13b410f810f00ba397c0a9872f21223974121807d012a02447388deb0266004203ec0790432382461e8e6f043e043c72f8069048e36bc0f084ed00ba054c397807d01a9054e03c802d02a6067411c913a848f04bc0164219848e39b406b80df01ba312472f80db15ce34c40888caf005a1a8435380cb17d2391439587950432130c2648e71082227ec94c8deb0c8a098c42581b31aee04a403080391a16090c71b912f1cb9098e01680dd01ae0b0416482c51c6e397411c806318b20ada123c0d701be03746248e5f01b62b9c6988111195e00b435086a7019603d45f484d1048e37ac63b919503660b041648d771c6e04a402f8d0b207a100c2f19236848f036c06e80df15ce34c426880d71892397c0888caf019608248ca423d8ab208f2104c02d0d4a1a8435380dd17d20b041628208847b1e2c73842098e4239720ceccaf019639144988d31021e4bea08bc45f0153120473b402d805a045c698402d847a39b40ce80d701be00b406e80a91c12312472f8209195e032c72291950e560b0416482c50f9e38dc72e868921de39e432286531d4a39c211ec19d01ae037c01680dd015238246248e5f041232bc10cc0cb232a0b0416482c51c6e397403182630be639da107c4eb1ce1067606b80df005a03740548e091892397c0ce84c3005a13247388ddb17d209ba054c209195e00f40548e73005a032c2d591430e5a1cc439a87390eea1fe465f8deb043239b410784c30992091a107c0cb01ea036c1fa80a50a2a35dc275820e8433082465780a91ce600f406591430e6a1fe439687390b5600b406d84d118fa22841fa82188297052c6bb4209841239bc0898e5f0d1239e473b8489119908260858d31011e044470481131cbe02a4739802d01ea0a64736823d098613247388411272227ec2ac8deb035e077c1048b53032635dc09182ac841313b403785ab0ebe1d943a4876f064e082211ec4ed022238240858d31015239cc01680cb1e2a1fd43f987e10fd61ce41fa8d77047a002422882b58a5e0ab60ae8dae847b042c69881111c120fd46bb80f501b6029411e81ab035e156414fc7131bd50a660888e09021634c42688f150fea1f843eb8dab124a36bc0ae8d76815300b405480e78226039a13ac965085502a608b8d31015239bc657827509da032c07a8e45007a1cb439a87390ff202942be851484eb00b408b80d701be03740548e6f043e38246248e5f0986045c698802d099239c46ed8be90d1239e4137d1fb0df1087e6988caf09da032c07a823b0ee61fd410f8e6d0b52145465f84c30992092e6f58247a72a39c211ec0f501b60fd40528ee30431087e0dd8c76822f00b407dc10f01cf397c34480d58dfe39e2054c02d01be2fa473b84850c2e420a016c0df17d239d401685a11ce602a47378e77090a23342328ed51e4102a673a850f015239c406d80dd01be16947048ae71a62045472f80d505820b241628e371cba0c5c0ce40d581b6037406f85a51c122b9c6988111195e00f403481151cbe168473984ef019603d4418873b0fc21cbc1238e0702a60c943c1858710b6115473686010be6122c31e40a98b4a382408a8e5f01b6037406f8ae71a62044465784ef0196102c26480a906f61cec39b87e10f9e2e0c2c284a28153132406580dd05820b241628e371cba43bc32284a50fda1cbc1958e06805b39d427780cb01aa39bc0168d31015238240888115195e397c01e80e31ce213240448ca7064232aa071c111195e00f408a8e5f01c613bc06580f501ce145465587f3193e1ce441882c1058a045a073c1151cbe044465784ef0196037c26184d104ce39b472e8411097a191407d80e70f3103ee16282ff082201bc151912f045a38dc680821f01f6079c0f48deb025a36ba10fc72f1932091a0e3c15b1b5d02a6071808f00de13bc06580f501be)) (q (ReplayFast.packedGroup 6 0x742cf81ab020e081c3b9872f27ae032a051c0491a62072c70481c51bd6077c04881ab003a167c08382070ee61ddc39787f9014639bc03784ed1efa03b46578c8b12624e7c06883251c6e0d0472f40ed814639bc27680491a62072c704801d0b3e06ac08381751ce611c407c40a38002028ca298cae8147012469881cb1c1207146f581df003a167c0d58107040e1ddc3fc87730e5e07440008079014624c49cf8e371fae3884068834125f6120485140d18986136410785148147103c0248d31039638240e28deb03be00742cf81ab020e081c3ba81d100b2025c2348e7726b23e3402f8acb01da00e2024c01d0356167c04f80491cda028c65780d11c1200f4234812319161b8c2078d0f26b100f607b8e45007a1cc473a877518b9048e2de85bb187a322a068c0a3009239b40d5801d037e084c1118deb038e32bc07b8069011e39dc06880a509da13ac7378e7109023c6a068ccaf01ee1cdc39591551c8a39c42348f1b191502960f287590eca206c81c819105fa0d8c1c883d68147028c00e80491cda02940ba8e730356167c0ff85b701a239bc23884ed01f30ab40f0880d0a5e043c3b740d1890641e2052c0f9043a3822024c04901ee03e40518cae809301247398175035631dc6574049824636bc02480d11bd600742cf847b1c8a1cc43ba8cbf02b63822024c1231b5e06ac0528e6f08da1344024814b01a3057465740a5837e382404c81231b5e049402481ab003a167c0008be901a2130c052873d0eea081c0f18e750a0a44ac09783810792050c965841b0aca1e72068c1bf1c12026402481ab003a167c00084d1014a1cdc39e87cf0eea081c06881e31cea141490583ef117639c48ea94a6824701240d5801d0b3e0664297852b1cde39d409181bf1c1220343b88739014a130c266920b1ce1048e0248423013e06ac00e859f17d237ac0f28123033a130c05287370e7a1d943ba8193101a156470481cd1b7a3cd4270419d9bd6048c0f280490356135405287370eca064c2ac8f010abe39c20ccc1ab03321cf463e4199835600742cf8f250eea34244068deb037e38220a5ce4501ee4272099c125284d04ae17e80f282531324698411190e6397a087c7dd0eb2114400b814e821b041c000809722ca19e426184d91ce213ac28a87f50fe61cbc3f59143273e002471b84a505ba22ec8ea403d820e00f4722872d0e621ce43ba80a522aa32fc261824a8007078c08387f50fee000c39787751c8a02149cf8aa11a620c8c71b8fa51cbd03ee849885a81eb000426184d10cf234c206ac92d270619dc06a405f825604a42078be900bd03b639880ff00d202440008e370eda03b40ca8e5f1cf20cec27882fd0e91039e29590771ce9038e9eb87350ff2228406740db800211dc23e8e6d195e018404540d785be1382067cf1b1ce1032e0ba8cae814f4f5c2628407248a1cb2051c16d1c1102261ec8caf02062fa41f3805d00023f5c26e8e37231244941718e5f193e4dec72e40818cee39e202fcf2108c5014e0b28dae805b13c42778e79194a39d2003c4d111bd000602f8d31021632bc034810f1cbe000473a80531c12078c2d2800709de00b406580f501b6022472e808105ba327c498872b0e621dd444e820b1bd60c9c7cb408980d2078c2d284ef1e2642443ba872f04160cbc4984081805a037412183a3056d017e0008e7500a638240f185a509de032c07a805f0a2a1fdc3ba8207010235dc0298e09000e036c0d581af053d017e268805f1cd902060008e7500a638242d284ef019603d402281b701ce39b402f8c5b0149017e00380df0986132490c8e7080a7000473a802d01be036c06e8ae7022a34c472f80531aee017c3b4808105820b141048e5d1bd6079c12182b70366047481f408180be1cec06d80dd01be2b9c6988111195e00f400380f521760dec0538e6d1ce2130c90c405f81b6037406f8ae71a62044411d8cae80a7036c06e80df15ce34c40888caf007a045400380011cea00b435086a70196035c5f481290d0a37ac0f3805300be08e4685840301024bec132825f0bc617cc1608e6d09a242ec3a0842a810300b402f823901b6037406f8ae71a62023c0888caf007a045472f80011cea13bc0658e07201a1cb418182ff0e7239e472e861d07460adc32982c106f639c202fc0db01ba037c5738d31011e0444657803d022a397c0008e7509de032c07a8c9f1c6e381c80682c90e5a0c0c17f87391cf239741bd80a704ce39c2029c1151cbe036c06e80df15ce34c40888caf0196017c0308c9f1c6e39b470382c9001b3f5485d4007800200b435385590ada001c0d590e90059001e0008e7509de032c07a80071a62014c7048111022a32bc72f800d0b4239cc04081651b5e028c9cd80891bd5028e01e8069011e1da43af872f0e7a1d2470383210145022608a8e5f022232bc0658209109502060008e75005a079c0f48deb1b5e0de4895400d80a6382408a8111000e34c40008e750102033c00680891cde038c738408181ea032c0008e7509de001c69880531c12044465781151cbe03ec0738e6d005a162c040821e81f700f440988110e5e1ce4703832b014502060008e7501be14c429580811cdd039e2688c5b18f9014e0008e7503c6169407a8207000239d40f185a509de338a008c80f0b19001e016812f000239d40868e090b4a) (q (ReplayFast.packedGroup 6 0x400c22f403d81f2039c1608caf000e00246bb806b023a37ac022814b09861324738841113f639d401e90af1c1103e600380d7000240dc73b40d79cee035c00380011e11035e06b810d01cf32bc0048d7700d6046c6d7811d1bd6001c04f884b08d2322c23e840f1ce6117c0b29003111e1dfc1db81da80d7001c0048d77008a01ac73980e7082203dc07c8caf0296212c26182c1021e0434031901f088217cc24d410f801235dc022800700d639cc07380f701f232bc42582c10296130c746810d00c6407c2f6810f1cbe04461628fdf1cb9043e330800126950436160809f0002035c8b582c681f30434261800700ae039c20880f90881043607e80091aee011483f40fb962a03e62478e7681ef11c427b8e6e81cf03f40048d77008a39c4264907e80d7001c0048d77008a01ac65780e71ce213240a58469191603b661e8e77032a00b47d9855681cf01ac657800701fa00246bb8045013e036c7378751128d01ae00380091aee015c246817b1c1205a46d780e71cde13b40768e71082201ac0f085e507f901ae04e859f0b4a39d428082d51bd6143c03580091aee0114000886101eb0bf46c340ed83c213242d483fc81cf001c0bd8e0902d236bc0f080091aee30f473a80db0b4a39c426483fc800f00246bb80451cda31dc63e8caf0e761d4c00384771ce6039c09e40079cda00240038d7681cf00246bb811b03a9001e63e873b0ea603f48a78017000d036e23f8f1a81af32bc71b8e5f193e45d201ec0091aee06dc2d2803c819f37a495a914e814714a429881d51ce500b6016840f01523d8c3d3845e808f00246bb81fb03e207dc6d78e091bd606b4406402d8b3e39b40168047019e028c65740cf82f6133a023c02d1cda167c02380a302f632ba051c0591ce2018678d805f890a39da023ce09020e00b40048d771cda01342cf80471cea078c02f8caf090e3c6c73884c507fa34c40b48daf14ca06ac19b405f8b3e017a023c02d1cda167c0238daf02d232bc02fc05900be39c202cd3d71fe22282023c5051c12041c0048d771cda0134000806b03c229940d581b7035a34c46f58d1f01e60bf40248e71008e11e419b8cae80933c6c9b79447090a333a023c09509d61314781402d830200240168187043a021c7368e7308ee3c6c73884c501ae2c42016c18102c2004e73680090b3e000465793d701c61cd424e87f9114239c404e841709fe4dbc81086131cf213c4344818b10aa397c261830b06724f2c25e40098092002473680131b5e049407a815d195e00b4030401380b232bc02380131cde00247368be9014613c430f8e7880b3011c0098e6f00b2021e2448e7680b3004c737801d00b205b42db85052111011e0a38049010e033c0238cae819f016403c8188810f0024736804901ea05b4657802d285a34c2030d4271a61004e02480131a6201840998dae80c301840008049002634c48b2866b003a016473980091cda11b4225852f162a137c24a80fb1bd605b40938c752185018600080490cf234c4009c0591ce60024736846d009200742cf84ed01ea03f40518515195e1fd40ae87e11b5636ba004c0091cde01647398049000213b423880130fea1fc439780871ce201846988e45195e05740b68daf1c1214bc0f0810e80c3136433c4013801239bc07380591ce611c42768061009200742cf8013195e040c06780db0a2a34c473884c31c8a4d64223873109361dd43fd85f3081a152c294852f1cea36bc4fd815b1bd632fc7044013801239bc02c8e7308e213b400e859f02ba05b46d78e911c1214bc00981e1020e0bf4087876f1f520c9c08840e780b239cc23884ed009200042088e71010e1fd406d8caf11fa05b42188e0921be04a478a40db803a167c08180cf02521452043c0591ce611c4024801d0b3e1f843978b830a5214bc15a8e751b5e32bc0ad8e451c120434698400980b239cc2078009195e120c0ae8daf01ce036c58a4009801234c4043840f005a132473884ff022d00b602c8e7308fa391439a87f90e621dd4396873901ee012400e859f0a2a13bc27884eb1cea39e47388c75013a05246f58e5f197e00b4704400980b239cc024800122ca19e426c84c31ce213ac0768caf020611f406787f50fe61cbc3f5939f00fe021471b80091f4a0b7425292fb032a0902076c0610002120c0454087881e01647398001023204940938daf1bd607940438d310152039c0a787630ff2033c47e8cae819f0124000867900b239cc00e859f020611f40684087881e02a40928daf024e37ac0f2811900b239cc00e859f01ce053c3ae8f250ee61cc465f8e0902da32bc23e8e4480b3021c02c80cb019e39b4030840f1fde4d643338d0e819f032c0438175195e028c27580ce80b3007400080490cf2459404380591f9e017e2a88f1a80b303b40248059010e103c23f94231ec6017c14240ed803a00040249165010e05d46578be901f239d427780a31cda3e3473b4087800200740248175195e167c73780cb191613b408180a31cda03b426180870a2a18043fa872f1cee39149cf8d311c6e459426e85f305da388431f40f98b5a0bba076c0a31cda040c024801d0b3e000486f93591a6210447228e710e6a1324a6440cb8aa20072051c049003a167c07a93d71fe22152024c0491a62072c00e8181014639b40248d31039638240e28deb03be) (ReplayFast.packedGroup 6 0x382400580091aee01440238e6f1e023c6c9058559090e37ac74f8cae808f018401e800b00122fa40238caf10ca279c1db806b0b5a115c1368567257101ae0238caf13ce2194030803d00120b5422b4047807a38242d480191cda4f5c398877509da01bc030803d1c12041c04e80091aee000402380f305fa01ac6f5856713f612fc01a8025083e1bcc9928675017901ae04881df035a283a030c03d1c12041c0048d771cea078c2d2883500b70064736800b0ee61cbc9eb8caf00b607e4737405b803239b43b9872f27ae32bc3f08e7500a7028c42d4051803239b4234846b1e3639ba01ec00b007a0184737403d8016014c276800b00a20064736803d195e4f5c39587590e5e040c034800106ca39d42d782d506ea37ac17e809103ca3e6a028c0091aee046c029403d82f6002a019c46b09da0d9429887630fce422a00cc00b001235dc00c8d3101b639bc00380fd036e06cc7048deb02f632bc645893b0e5605946d784f902aa39d200cc00b2232004e2458e768017035c698801900a200cc0058e6d09b2120c88b400b807a06ac00c800b1bd6004c73a81e7001235dc08e8e73229e1d3c3ac8e6b1b5e1d84035403d8066035c698801900a2004c73a800b1bd639cc0048d77000202ec26c8e6d08ee168401e85470a9a14ac364802d1b5e24cc0b081ad1c1100f60048d77023a200c4008f730eb2453c73581ad00ed00ce06b8d31003201440098e751ce600246bb80011cde14a401980bb09861364736885b27be2492019c0131cea39cc7378529003200246bb800b1bd604740d580cf1cda03dc07d4019802639d424f803c802700246bb800b1bd6047406b8d311ce600045f480190986136426d8e6d00b602dc0198caf27ae040c39683f10faa06b44928e091cde0dd40c380131e5e3592019c01901ae34c426c8e6d098639cc0048d77006639bc49287d30fae1f743fa8dab1e2a01de6d7806b82c23822019c01901ae34c402d80b5082e39dc24488410ef200ca02dc00901ae34c400c84d91cda00046bb800b1bd60474261805b017206ac0638e0909b62fa410085b10039016e0048d771ce6013423b805100b632bc71b93d70e5a1f547b9842f2012325200cc501001235dc0058deb023a035c6988e73000201ac7368019017e02f44f381ab004a32bc8a7874b09761d3c061855920e900660048d7700d639b4280800b1bd6035c6988e7300020b0400c802500a2016c25d9299195e38dc2ac864508f63a7c704837505fa0aa472e823105461e6439793d6803301ac7368501001235dc0058deb023a035c6988e73000202ec0d5914f0e9e1d940638e0900ee12fc2ac8193018607941f88018818f00246bb8e73001637ac08e81df0ec101de1db8be90dee09b2035c00b01ae34c404e80090002462402e841126d6437c22b844706ea07c43798c70806703ac73c40199b5e003e0b08cae8017035c698809d0002002c73a85010ace07dc079800f035631d40d38033004200d405d80b91a0a136c15383af11760c3c6388d8e801f39cc06b8d31001639d42808567243639b423b80091aee01340fb8001013a03cc0078daf0236453c3a787570f2a1f743ed8dab1cde3c04a2384c3085200640359019038238242d58f8480d7191417e839105660a9472e400f801639d406b8d31125e4c4c06b8d31001639d449781c11c12159c0d4812d0a02486c73681f7000202740798e7300a2003c26184db00d6341415988bb167d01ae23b80091aee01342018417085239bc00ac7d70fea3c52007c0d71a6201440058e750ace06a4096850103ee027400089e7097e1bcc4fe400b81ae34c4739849f001235dc2d0803d00ee038c0e08e0903c6031c08382070ee61d744028e6b1b5e07cc096800b1cda136407b806b013a000407980f90979002e08385a103c6081c3b988050ea61dbc04e849f001235dc0008477229e002c007806b02560052071c07701ae34c424f803d00a239cc2d08583001235dc43284d91cda25cc2db911302c225a449b8daf065e038c72f8e77108239ba03bc0d71a62127c01e80511ce61684277809d001235dc00081ab10ca130c26c8e6d009a11dc08685150fea1f843ae87d7100a37a47358429085e15347378daf080601cc27f90c700ee31ec6cc410d9ce6127c01e80091aee168427781071c1205846d7852b0af2313a01eccaf020600f207cc05113ce00e418e85de818f168c2018411082e39b4737846d0a52031a073c00128a5038e7358f271bd1035e0048d77037a001a03ec0091aee01160db8006807b39cc738809d001235dc657803f000211f42d084ef00fe1cac39887350fba1d643f487fb0ff239ac28a8daf098601ac0228e6d1bd239bc7468f0101c64dbc3228559093a1804309803d1cf203cc17e84fc80d7168473884ff1cde14a42a340459ce61684657847d09de00246bb803f00fe1cd43fc851509861cac3ac8e6b1b5e1cc43fd809d00d2000490c8559007a03cc17e8f971bd604b4022843f24fa3c6c6808e6f00ca14a42a54045995e39cc23e80091aee00fc03f872b101e168427780a91cde14a42c4403d801235dc0f681f300fa3822003c00701ae018c07c8caf007a397c02292fb0b9a0b040884045807a397c07c8caf000e035c03185f3008a212c16082c5031901167c68c8a807b03e400380e7058200f42348c8b081e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c2948e75003239b400081ed04562fa40ab803d1a62343402e84dd1e5e421a01ec00b1c1200440f68e6f000639c40048d77199613246f593891dc500b673780131ce6001c0058e090022000c73884f30b3e11c40078015801638240018e71001235dc01f810300b201fc73687350ff2145426184c91a1a34c2009c00b1c12059400840078016382400881650356004c0038d30802700240058e091cde39cc0098caf08ea35dc01f81ab038237ac08e81032289004e0058e0902c20046737800b1c1236bc00980110a5e05ec7394011802600446d780031ce239bc00a8b83001638240bd84711ce500560048d770236000c738840b09e600045f487df0fc61fac79284a506ca34243228e751bd6026445d91d50c1a0e9c37e8e7c802736bc73780031ce200246bb8caf007e005464580131705005665780111b5e39bc298852f1cea39cc645800b1c1216bc0f880091aee00fc0018e711cde102c279810300fe1cac3ee87cf27063b8c00a84a48033002c70481f1000639c427993d702061cac46c87cf1d4a1e2c00ac6710ab24afc73c4011802236ba009c7e30fce3c9439a89df2641004626180091aee046c0018e711cde102c037800b1c12025400084c9098a34c4736805d1a1a462422681ab1bd607940088103021232bc72f817b05ae0b9c7398e5d1c6e14bc794823120b100460f280091aee046c737800b1c12000c73880110eb61d743b3892d03260bf42b08e7503e22b9c2848e7906060c1c72f82d71cb900460f280091aee046c0018e711cde13cc037800b1c12025499083650a5e39d473981f102f632bc645803f00fe0224052872a801701f46988011001601a41ae400b8016169408380031ce213d40f18095001235dc00981b91ef9004e0098e6d002200b46d7803d002a0df473c8303008a397a00ace6f0032322c23880148033000c738840b0e5e1f8408380091aee21dc00c8cc5195d00f603e8d31002639b402e80970016169408381e30b06000c0048d7700021dcc103820b035606b419380b91bd6397c16b82e7025a36c403a92170ad500b617e800b0b4a041c0f18001005a397c0228e79007a1d743b98f7a807b00246bb811b002639b4008803d0015011617e807d1a62004c736805d00022fa41838e5d22f20b5c26e83e5067900b6344802d1cf100f61b2837d1cdd00b60048d770236004c736800b0b4a041c0f183271cee082c0ca87731cde1d741b24013802201f4698800b0b4a000c738805906b9004600585a5020e000c73884f5001235dc23480111cda013420384c50a2a1fd43eb8428802300440548e6e802311a403e8d310016169408381e3000639c4000840b005a39b40098e730a5221dc3f187e10eea1fd40089060805b000c738840b0016169408384f5098a016428a8caf0fea00643f088768033028c005401582d239ca008c1ab01a2437a005c00b1ce639d40018e71001235dc000807d020e16ac6988097117639e40088caf007e016423e91431cda1cac39a868900ba1e543fc8e5f01a202f48bc83410582397471b82312195004603e8d31001639cc73a80031ce200246bb80111cde006473684c5002a00b200cce77091e0062016c4c51249006603e802c8023000404b88bb1cf207f428280f3061e03aa005ce750016004400c807d191600b66358d30803300246bb8e75005a32bc01f80ff00fe1cac0058e6f00fa34c400c8daf03c207f401e40199cea006403e8d3100ba025c0088b15001639bc0018e7109e6102c0048d77005a32bc01f80ff00fe1cac3ee84530d6e01bc29d809500022fa40fd803d03be091c6f5812d225622ec1c08e79082a180c01c822d0e1e047c09086930a6d00f604b80031ce213cc20587dd08a601bc04a800110360bf40798509010100b600c8011000223f200cc0031ce2002c73784f30816004473680190e5a00b4229806f012a4f5c08384c5195e080c30080091aee01340018e7105fa19dc73c85090d0e191428b85e3140500b600880031ce2002c737840b0fbe00660048d77009a000c73887d5098a09d2008c0130022004c73680031ce2167c02c8caf092239da008ce6d08d2000c738800b1cde102c2798107098a39dc2488caf27ae2364395872f0fba1f3c3c584a50ab219c473c85090a360352005c05f005a141422f80252106000461e8e6d0aae1c0c36d8517011611e46574003801235dc01e8e09000601146984003807a38240248e7503c6012402381ab002200f470480491cea169427780191cde041c261800b00a23c6c28a8487000632ba024c0191cde00f4704800b001235dc78d804908d2121c242936f1bd632bc74f8559199e3cd2023c03d1c12041c73a805b0b4a081a00cc0091aee00f470480531bd606b40ef80910032011c04e800101ea13b403781070b523df2029c0190022136c0058be900a6072437685ad05a9014e0238001013a00640fb80f30ace0f3c80c401980220064736846b09da00f47048107098639d402d81e30b4a081c28a81ab0fea000c3f08053195d011e00880191cda11ac276803d1c12041c26180091aee14042568e7500b6078c2d282070a2a06ac0d687f11bd613e46d88dae802300f470480191cda00246bb8001020e011c07784e90a0239d402d81e30b4a081c0d581ad10ca02ec6f58caf00424f5c0d2872b0ab20042023c061007a) (ReplayFast.packedGroup 6 0x437441340e181c24cc49da902281c709145a340e18bc6036c00e870501c2038c2a0923b0a2d038e53493b71445038600e870501b63bf49318423215a1acc5a840db8186036c43c89f081b7030c75d80db018600742a080e10afe15e46b7893d166222a46dc89571f8e3ccc5ab40e192e215dc6b7893d12da22a46dc89571f8e3ccc4bb40db81862d642bc897881af22f462085330a8a20043ee8b831171035630990771f6503464db832b2575033e4d7898c81971afc7c040c9876e09b2063c7b110a647a41ad400f801e4dc2061c05d003902fe2a792c2805b0ac401640bd92063f6a05cc0fd22a902d6036889a8153176c14040a78d5a326a052c5d91a81028e375861a813305c4070400f8c620c6c6f8800f1ec102460208881125102268d0801c810f278c55e4081828208fa03ec6cd10a2215c3cf807b8e4a01de770827b2549005e1e0801680eb10cc8e6406f851e0042035c06b04aa0cb4168806f037a0d82037cf590f8e06ec250406b84aa1e843d187b10f963dd41b040699be21e0202fc42704a217ac7ee405d80ba1e9c6ca91a51af64d3a02ed34f00ba26a42c983cd07aa469410e8a9f1af50176112805d234a164c382805f01920c7428385b51ada154c7ce806182f6335202fc1ef00ba017c1e783930d3e4d942c9856b26de3ecc02e8705043a3da403087050b6a154428b8639110e109202fc59307261a7c2b5936f1f66469438280f304fe4bc42a8817b0a2e18e418a405d91c61c1402e8115216646ec1d78ee680bb1ab447185930e0a01742d9856f0ad607ac34f8521209237f4894839d21021bb4880801b0aa615440be817b00d249f42f7828925f6273a02ec8e30b26017c7d9839326de1a7c9b2912912420172034c8dd1641017600d870500b901860bd85b480bf140c02f8687044a085c7d1405f91c6164c382900f0d02006c9b7805d871e16d42a8817b1642190454a405b8a0a32da029c631033501467af85d4809f153c00e404d8b9e49dc6ee8049a64e17e2023ce831f8e27c47a38eb4808b0acc1dc40178e0e1ab433d83c5057e1b0c00b403f8d923d44032403d9f5e0192016c6670d5a05041558dc900360d3c58540198cc23a646a340178b9e1984816886b1c7e319c9cb91671eaa3b52009c3b7016e076445140118d622954304400f8cd231549b88cf900c63fb2005c671065e183a004c33904c2004c00b800900164edc00c8e47071e0d8c25984691ca2130482b800f0bd239248b18867104a120424786b309e21e4c7258c9d1336115408182970fca1f9c1848f6f0e6a1182007d3b70032003c2e38ef30bce1acc41287930f4a266c14b823324d5003e723838f06c63944008868d0d66179c412881f0f2620ec345800f00590046723838f06c639443668c8110ae00440078791005b0a6c4cd4019865a0cac4ca40178026002c00487af13d500562cf801c802709a400540118d9a214440f8e471ca217a4779838f0b8e0d8c0078c9d02fe12240b38e4f1c9614bc6d3400f8c0213c408188d927ae392c39586191f0609f471a400b8012098419c883f0022190c005800f071e0d8c47a8e0302de058c0bc8d711b4e327400986b30d9a21643e683e115fd004e01f846902a23c94398810300fd003e41f83390029002e0088643001620fc00482610672003c0098015071e006464e802d002e0dcc6d3401788d2450c39687d50e561d640a6942f002e392c240842d1c9100b6021803f1c9235c4240815f1c96054c6d3401983fe14ec2d5818106cd005613088f51c8d004e13083630d6a0e3c3668e4710b246cc143400f8022190c234863b0c0220fc1308339091e1224009838f06c6003a009ce471d263a5402789b505ea101469f87df20a2279a007c83f04c20ce40b3800f11ea369a007c3390022190c244883f02e6123c31d86010016098400988450ec61f9c0078e4905ea392a007c8450eb63dcc08d804b001d004e6c08d831b3e0bd2008c83f0672098447a8e50801f06e409e400b907e00240058743050d002e41f8261067212cc0658e4e80130ce413080cd137e12cc260801d0012033419c8e47071e002c44c8d848017033419c8e47071e002c4428d8480171544727859f06c611a4300854d10123dbc53a889310421e3c47d82968013033413089bf067212cc723801d071e13044958d84800f33ec90a4003812e026c8c7807b113100060058001000602a47364003801611a40048d77000e32bc01f8003014e39c2005c0031ce2002c7368407000e32bc0818479098a259491b400b800e32bc000800b1c12103c22f91f501e213a42828e791cea003c739847d0b420054344821b1f92397a007c0ed0001001e00080e70002021c73680031ce213140038e7308ee1d545884007801605ec70440018002002c704801102c2322a000c00b1c1200440008103001d00060018e71000239bc5c187e70e6a002c7048011001235dc662800e800339bc0098e730022002c7048007005a05846578475001235dc01f800103da08ac2948e750a4e14b40018e71081613cc03780950032040c00a8e6d00fe14fc395872d0fba1ce47b99383007a05648958021023237ac387813f1996172c1a48d310e3e211c68690870f5a1ee4462836d155d00f673780131ce600440058e09000e00b40b08caf08ea00246bb803f020601fc395872d0e72)) (q (ReplayFast.packedGroup 6 0x12ec07c8df71b163bd47f082c11ac6354209bc633026619bc6dc845d08b6188c0008137199e036a09bc4690bc60d8c75f847f090e351c7598cdb097a010c75e8407098a1b4421588570fb21f6c3928f6f0e6a182c34541338b9e023c3198db908d2178c3638ec50c4e225401380d308ba116c66d84f1025e3afc23f93771a8e3acc2f884bd0086225ca1b8ebc825f1ab429d80db093a19849fb8c6f087606846918f00821b0434490412d9d663e4c75c412b8b2a30fa094c0e10c75049e36d86e326e1027e35e81ef0b2e16dc36b8f52809f027c02741259e1e04760bc9372813f038438186bd002e11a42a991a11ea6014c5498319013e04748d08aa515f61c0c8d0855300a60c6400b89c516ae113c139832f1cc5047600b8a7713a22c1c5588b7513620cbc139800b14621ae47338e6316ee2b9423683a10be6398204fc55301c2223c8cb8b2526e5023667486d719d9013e0468a6a802f005c027809f003a047c382811d162e38140918de104920e0c36688511eb23edc4b3857f15a1048e38286ad007a023c03286a50d3a174c68192d71c1d0476382866912dd027e027811f0a2e00745aa862910f1025606e80df1889013e0278b2b003a1c141ab401380261ca46a2402b809e005c08f8b8100562df458784b113b900ae33486ad1b7e0edc819814116f5005e08f804f002e00ac03e8b2b013e04745b683cd012904766dc88b2813f013c004407d802e027c08f802b009e01f44db824d13de0f3454b407d8012047403e80651ec2048c1c1839507ba2bda091c06504921b34428879f05960a746f2898280fb36e403e8249049a00f4093407d9b72130c4f784a700fa0f34548410d853a433203ec07d0d9a02cc093409f802e2854505809f146604740868db910d228d2086ca1d0af60e54858409f802e013c086402b809e047c58b8009013e048c032803d023a36e4093802b146e218c51a402b849a00ac092412793b6218c4ec4123813e28e45748b0f065a4a141088b810ba20abc459409f8492027c51c8ae9161e3edc19687b304221e8c39280771701027e124809f14023edc3da88591416047409186cc813f027c092cac3065a0f741ca926e813f09244d6802b9f6e1ecc3d1821105a2027c9b6802b161a2bd4330910280573edc7ac87c70f6a216425085a90055048e1ee8394802f047c0278017162d00ae1ca86cc802f048c00b83c30782049c01589b3024900ae015824913de142a093c3830d9a011c42889b31eb200ac1248fb713de2a22092c9c5144a09344f78732802f0f0c4ee8a390656247455d809505f22db400b83c51b722e045a0895b01422ba44bf8d7501c9048e0918a3913ba2df41958821053a224c3c7930904d60f0c55d849325a62e0433d89391235048e09184390f5d048e4eb8a33049a27bc1e18ab8823f013c08f8a5c824300742c8801a823f01ac00e870514fa267408f923b12a5047e52b832f0afa00741ca87050d9a21643e683e103fe405a035c8a90039013e535811f138a013c961806a823f02244db811f0a2e1af454b8121164e18c47a9801c8243297419786b90016261c5648b29142a0efc6b7411f8d7a2bbc6fc88d2823b26b44c58a0a822f3aa41498e80812b2aec4ee89871471024e124803e811f0abc032408d938a01ae5aa806b15b20d1c1288fb7003a244c3d987b51eb22d5c40c88590f8e179c34686cd16b61afc6fc8fbb15f501ae5aa806b276a2d6a035cb5504a201ac0448aa5068a007480a925116ad01ae0358089154901ae00e8b170d562d54384834504a20d5402f8b591662198c484897123e62f2c57d806b1449020608e808110a2024c36686b30f8e3eec43e408182420f34040811d02461b32040c7bf023e0234092808f11da025446381170102240208bc08f10b21f34452811d0dea047c049859d0241023e448808f022e024a092c01d00ba15dc47b411f823e214408e809307b2006c1e681208247049408e4093823a048c04981258d6a1acc45f4093823a024c366409598862292049c8510f7e235c08e812300e2024c46888b118860f04467409390a204944168093012a193434888910f7e0f0499488c6824b241c448811d00e221443cf808f01260b34167832b0492220c00b803e82470f0c46b4121914a1efc62188c6823f047406d86d0823b030c08e886d0af223da08ec90b1912007208bc0930f3e43da088c6c90011043e77283691f7620aa086c5e30011041e45e8471188103fe7f282fa81fb00e462c93ba81f7190c4de40f98cb23dfc32e40f791ca2f2207ac923217503b611a915881d7125458440e7a0ee14143e886351091038e4148f631981038600e8227190d036e00e805d014b14ec00e80db01c2038c1c191c116b21b3410e88511eb220b407380a520fa209c86e80b716aa10dc68185011e3237d492640a5a38214ec4778b3500ca4cc435682491f6e0d6c1a18b3115b2131c1d88137220a37643e486c70c66029429240e79152006a071c0e10aee039c59a806501c609243598a6113de1b3454e88511eb23edc1e68ace81cf038407380db003a03ac15081412592147470d89b3076247ac4b589851a5103ae00e862901b5039e2bb80db003a1b245b38b19169e2ce435981411152273453986cd145a02cc58140e181b6007436480e1163229cc9db8b590aee28b459c866b016e) (q (ReplayFast.packedGroup 6 0xc582402d807a004458086310672281c95e838b1d3500460088a530ce22c0c0168aff0c0200f41e68ac100922c1403a88511eb2024c7db401180922c143588049160a004434885c9160600f403a88511eb2294c0168aff0c023b1c01f4049811200f2008c011190200f403a88511eb2294c4d5828f1f6e0f34560402d807a26ac1e6802c807b00f457f805100922c0201ec03d15da017c2868af280bf0144580805f140e2a3c4d5898714a5017e0a089690cce00e458286ab00a22c0401e8aed151e00744d5831900ba40cc1398afb075e1b2c57c8ac103ea113c0c78dec80732a3c5298345007a014458086c9007101460288b05151e1ad401e86cd109e1edc42887bf1eb2006c529834524d209ac32f829d20e62b042a48a07241226aa028c01d007a2bb40288aff151e294c1a289ab00de281c210882100be2c0c14e84b715e501be02889ab15fe16445818a5325a62a3a028c01d0c621afc7a9403d807a2c149628050807b014400d803d04922a3c4f78a5280a301445828aff151e1ad4366884f003a01745298d69068a4edc38f8a070b820484580405180a21554580405195fe01265478a53259e26aa01cc9ab12262bfc3008b050c823e9c4288f5906b609244af89430b7e2c0c338806f10c500b6529905b1581000e1e680028033001c00c801d005a0174741402d8d8e000c35685cf069e1aa41d8802d1566087477689c7014d0066003804900060f0c03a88590f9a21447ac80650492281c1b081390f8235fc38b4007800619a4356801d075e40ca001c0030032470c00c86670b9e012403a88511eb201447db82490bfa157400380030282007421e89bb12c21ab436380391eba119a01cc6c70d520aec15e8d23007204d444483cb1e324772028c049000e00640a0807513fe007426189a501661c3456040198032012403a88511eb201941248fb7159d0066024807510a23d6403282491f6e000c2868ac6800f012403a88511eb2001c03282491f6e3c1c56740078092001c33386ad00ea21643e6801d0032014449b824d12823cb47dd896880a301d442887bf1eb23ee40da88ac8033030c9fd40078186012403a88511eb23edc9fd40038032001c2e7808f000618cc6dc80490d8e01441a79133070e3d84872852500fa020479b819f1e8102063568ef504ee3f9a03ec0490b9e023c0018db9000e01441c383b11e81014603a88511eb209241c38fb71581006600c8048800f01240038019803a01d44288f590b9e023c124836102720d6c1a18fb7003230e446440198c661b1c89985cf011e096c0288db90d5a17ec69181351a363632003c007003a36e43198018800f012406d83d90b9e023c872919f0c6636e4003807510a23d64124835b06920d0c23486ad0d8e0d8c19c801d0aa23b74754807d1da60bac1468cf51d02045c336407d899621fc4dc4049803a0f0c382805d00ea21643e6804913e238144c08fbb13d101d603a807d0f4e1b4406d867b24420f541e980f30e0a15ca03ec6cd0d621acc5a640758d9a1ac43598b4d00ea1b4470586d101b619ec2eb86cd0d5e1b24330902d0a7a449c01e8db90c6602f411b812e80eb178c36880db0d9a1ac435986c900ea29e403e86cd0d661b4406d83c311561b2400484d70baa0f5402e8383012a15e44a8407d878615240044075a76a1b3435989c280a3097466c8064809b3e4454340158492031c3d0804d00a2005403a40518492031c41e89210cde4a94345804d0ba2198435682c10d8a439400a80510be64b1c06183f680a31744330902d27ee1b242fb864108d2030c7b080f900fa15e41e180cf00a224d203ac24905820a747ef8fe100c60f0c16082cb1dc2033c02e8d89265d01361b880c70cde1e84086404980921b447588a528093007402e80a50a3a229c2ee4027930e273a003ce8d112a140c7b084bc800718cc6dc85cf0d5a1b1c05c802701524cec0248007024e39547ed83ff276610cc2f88003189631ec05180c1266628ba003c5cf0c66009c99d80d300923ae405480070142125a024c0270c6601d44a140278102001c31985cf0d5a1b1c300836308b6188c0008d2f00da009c33093f71286012405e894519f63f7c66d804d1dea3a2c08185630ad20c1447d8ec31f6a37da013c6331b723a3475e84690bc6009c23f84871d66336c20384c5020648da013c6330172001c6dc8e8d1d7a1b1c2e786ad0c4634bc36f80270bf6025c4f988f0804f03143198483000e188c05c8ebf0dbe009c74d92fb019a3a447e140c58c661b7c05c8db91d1a3af42e793771d6613144e08a2106563a6c013c3c30671001e05c86330b9e1b1c3138895004e0a0c062845b0b9e18cc3138db90d5a19849fb8c6f0092001c6838f00818b18cc22d85cf0c4e36e4746811908fe120c06241198c663af46dc85cf26ee17dc75985f10dc6131444b86db168903162e786330c4e1ab436f849d087621340038c4b0262370205cc133026e173c047863301524cec75c8075018a028631980d319b617d40508ebd0a062832050c4ed08d218049c1840b0fbe1f8c3f587391e4a0ddc31985cf0d5a1b1c899811918960fdc04b85591aa2128c1bd80a1017104661b18119026204d46e58f871bed01d631985cf2676034c66d8283015236e423486ad0d8e19849fb8d470cfa012403a81a1000e312c691813525d6) (ReplayFast.packedGroup 6 0x17408f400b8016145c4db802b005a0f3455f402d800e258c9838af10f6617443d18725219a4c5c95b402b936e0f34015824d0a2e4adc445866f261e0f8c4a78acc8057210c3e6925c8017001c00a86ab136e002c4fb8a41151a145c381824d0dda005c1d88a8512c64c1c54d87b30f4601ea00bc95d00ba35aa005c9b7000e005435586bd0a2e1c0c37680d1002e261c4468a0500161ae450c81cf10ea081449f4017802a1aac00387030dda145c35e889f14a2002c35c8a73148e0ec443a894d040a15e400b401981120052003ca5b005a005437585170cce1b8c8dd866100321b2443a800700ba35cc0154007962603940038ac4805b145c33386eb0dc646ec5088e230af6017450b40278bc641c200cc0e1002b00045904011870e302a003c963136d000600e80070c52001c00a83b72326004400c80db0e0a381436480010a2e08740168643004e3bf421f8039079650ec0bb8173198100e63828e050a2e208c04c4027876e464c10e87051c0a145c0008c2307d205dc0bf843f28762e7c60883cb08de208c60c40118022001c00a8705004e03242c88e050d9218a431c941e805b0edc8c984690e0a3814000802d18163bf421f83cd0e0a08741ea8469076e017404a91fd0796208c635812c805b1c14702864280330f341ea805d012a175200ac019007a00b42f18015002200e40138645000e06ac02e859f0d9a0114428884f10b23ac402482490f7e1edc3e689f90246043c7dd8050807b005435986b51545006600a8027000e0064016c015002200e401686b3007a49bc514403d802a017409d86cd007a2142016ca2314d24edc5a540198d5a198433f4015879a01d402e8011005a28940088075007e011c00a8049005a0d1c516804d003228aa026c07510a220b40e1855b23c101264ff802d9d62000a00ac047007e01d44288f59000e00b40328249002a3edc4ff402d8cce1ab41ea805d000217449fb85d5044202b47af855d005a0fda023c075002222bc001403f8022044201ed331166a224c38b40078e0a00fc0088007007a011c88083cd0771011e02e893d000e00fc03a885100ba27c44498e82807f01cc02e893d007a009c38291010022001c1dc803f073612da01fc027007e49b40138011000e01741248047007100f602e8d8c800f01746c68049007a1c1436491c50baa037c026800722023d4416d89211af6379a026c049238a199401e85d5015e138c273841100221c1402e807510b21f3411285bd12ae0f6c18f8445091a09c2024c0db00ba000401e86c90092001c6c6804d0c8249e433483d50e0a492c034835307a64c540378595255a0e142dd404d80ba3784091404980ba363401e87050d9219ac9258049009a35b407885510c7633ac6648ebe809b00f4335924b00920f5438286c90002208c28b805f00de165402685bb02fa0182037c66b0e0a017434380f316e61c0202fc3d30079013631c80e30b7a05e484a40498f4e19ac02e83cb015e12a201ec03d00e6017449e403d80ba3ad400880270b2200fc124805d13de27c2013c0110035000635e86c50d86000401e8b6d14ea2abc0138a2e807b007401e805d0d8a1a54008801b0cc20124026867f1b19013601e804900ca092436280110036000401c86af008b1b3442888570f3e3d64392804480930004008801d007a1b1401c801b0e0a1b0c35786950d9a214442b879f1eb21c94024890f012601160228fb700990146366884f0f6e21447ac805113d64b244ff91af11f20da4025877c80a31b3442c87cd109e1ff442887bf0d7612844b58a4915b22b5c563851319de094c28c844f14ca14e2024c01d00221abc00086c50072017436688590f9a483c74140478d9a214442b879f0e4a01144f78eb4808b01dc4f54001803a00f4382805d0d8a1b0c35e86af058238140228011003600e43228fd9007e0e3c00082490d9a21447ac8d8d1c36378416d82e50c823a2c4888f6b1f222662022c01d0e0a00f4702805d0d7a36fa01ec01d00ba1af436286c3007a2db484f8a75155e2da445b89ce807b007402e803d166a1b1400886af008a1b3c428803d00360074382805d0d861a5403980470192145c0248893266101260748a2a808b1b14008801b003a1c1434a804500e6032402392c9276e1472023c03d003a1c143628011003601cc34a80c900ba1abc23480170d9a21447ac857726624b4470c4045807a007402e8b34807b0044362801b003a1c1434e8695238a04ec6de803d0a760a847b890171c7a041410e86f301e6452c1548044807b1b14008813b003629bc55480390d5e1b3c73f8cef10a221643df87cd008e2b7401e88f4808f2e8c35d8975118228a201ec69d0df619d2016d099228237ea008c01111a20f0c00880c3005a26cc023402d803a030c1e0802d01be03bc1068d8c805b21bc008801d00ca00b435680c3045220e46c683b5138d00b6024802d0079012600e86fd186900f60618d8c805b00444d980c30d8a011a008c01d0022030c8d1802d007a30d42ca83c11aa900f611184ce805b00448d180c303620f1c1e283c111d630d40568dfe8023030c1e180711279000e01e8049160a000c0088b01005a001c57f402d94a601247f48b04800700b40018aff140e00f44d58339257a093c130838b1c8d00b60018aff140e2c149db8a5280070044580803d005a)))) (q (q (ReplayFast.packedGroup 6 0xb45c78b95172201b45cf86430072006c2118109089613b417a84950fc205ac0be9091171207845c5403988d22e7c3568037172e4f6424593dd28522e645ce8b9b09864e0ca1587e117121fd40b18f15171500b637380110dd21ab41308d8f00460bdc01b8bb70d56040c1498bf10c8600a62348bf10c0200a45f593d70e561f7417a8bed0c261a245f940298d5a3e349ee942917da2fbc05b8ffb028a1f9c0148bb28033003437380110dd21ab4007801704c2363c01182f7006e2edc00486010d562e4c5fa8be717f2040c601864308d200645fd900527ba50a45ff80b71ff605143f38bb500531cd466240198c020044021801917fa13b446c401988d21ab45db860100221aac3098c0509e201fc3958f83016a23ec0ee836302b20e3c5df83eb03c22f3a006c0110d5a006413082371fc20b048688063001a2e4c5d4802d17f500360068019046e434403186ad04c20b047f0800f00520a4c5d38beb005b134423c9194805300647f0823721a2018c01d86ad04c20b0400486ab0051006e5cc86890c262e82006c0191fc208dc868806300761ab413082c10012003c355800d003600a65c38b970d1242ec2688b9f174224543098b9880371804344801b18222fac60981a30c26303200dc60101061cac39687dd0e720bd485d8bad175e184c5d5400d80222e4c5d48bfb001a020a00cc0110016300c008800b17b6003c5f38b9302061aac00b80090c021ab43218469216a09e43958f832452267c4e7400b8d56003c00b80090c02004435686e90dce006c00c8b8f0d124f8c5cf8ba10f1a190c00586130fce11a417d801f97324e0c17a943280330024355800f002e006c30080110d5a1ba4373810300321a245f88bf30c86002c309846905f62fb485a872b0fba3fec17a8bef27ba2faa00cc0090d56003c00b801b0082180435693e30f0a3e0c39c872b0b1e11a401e86430032020c9ea8c10803718040078b8d17b2068c3448bdf17c6184c5f24017802e006c5c6829317b1006e14a8028802f00445c98bdb05222f9a005c0090c021ab4355864308d2003c008800b17262f6c5f3810304f242d44df86b50e5632047c1922880171804344802f171a2f645f281a30c262f7a004c00f00221ab4355863b173e300c5f882930d1230a400584690012246460e801717c602441b1806b283d005e35682611fc20b045d68e071faa0dea004c6ab0d5a18ec0088c0305260c040818bf7003608cc004824900022db44f2911f104a1ed400b836328f5005e35589a10022300ca0f83d91f6e1e5a004c01b0022300c35686e90d561b9c5f182f306fe26fc048800906c601c2007c0110d5a1ba435586e704d6003c31d918d173e300c00d801717c60bcc14a89bf1322263c3448992802f004435686e90dce08d400b401b8d5a0b04130801118062f8c1618bf6801f00b400f80390036003c016403d8d5a1aac23486432351003e01e86150002003a01ec6ad04c21a245f28295217e266201cc02d0c32188c3448c28803700b400d801f973e18543448ba0803700b400d8c190c2a1a2460d401b805a180400886e90dce00f430a91a9000e125c00f82fb17c64f74020801b0072307201ec2c1005a180435686970d2a1aac312864308d200f401f8c1300860bd43ef87e70e721cd485d801b175e03b45f2403f8d1200b201ec0110dd21b9c00f82fb27ba1a245f28c1f0082006c01cd0111ff500b600886e90dce300c30c8bfd005a00e417980d917f100e60088c030c322ff40168bdb005f1ab43558001137d00b600886ad0d56007ca1880ed04c22fec01d8ba9058203d200fc0632861006e14a891e80332f8c0088c030d5a1ba435586e705f62eb400489bf0362130c64640179b1e0982008c0110d5a1aac3218011003e0064323801b002d006600d80110d2e1a540168019240a2e7c0128f0a805b007c00d80110d5a1aac8b6863f002f30645cf8c6b206a005a00fc01b0022001c35686ab003e18fc5cf81131e9a022c608802508c630642368c23005705fc605401f8032006c00886970d2a189c6308b9f0226022c01281848037004400f8f1b0dce00ac00d8d0e80570064008801f1e3601e400386ad0d5610fc66085570b3e307402c8c10803f004435686ab003e190c60c401f802211cc003401ba7aa137a00cc01127e1005e00386ad0dce2e7c2358c11087e221c3b680571c290046008801f013600bc04b8c91231d004601c802b00221ab434b8695061a0c4409482571d22007200ac161091212445e08c0728563022008c019002e32d400a800f06660044016801b05161a0c630401b802a003c1998011005a306434b86950d5618ac5f88b6d0c0a0fb46b68c290dfe32e4043401588d21ba437086e70032006c1b18011181600f400a817f02fa05dc0b58b9f17ae03dc033403d8d2e1b9c01e401b80321a5c373801d1152006c01ed32b067d00e66b6801c805b000401586e1005a003c199803901e6007410a901680731a5402d402d866a003a015c0170033380400e4017911e3f3418780f2802b036c611400f8d5a1aac4f6400b973e001c8d4902908f23042003c00b163a00640038015001e145a009c1390025002e00380150016145c4688d25076a26dc509802b130e005c1c4935b0039002e00580c3002a1c0c28b8e051add002e509800b14b500ae4a6851f0af2) (ReplayFast.packedGroup 5 0x30fc6368f0f01c21c24364859f23420f3c3c38027000e18dc065800f0dd60044664921b090212e40b180d71f8d004638480cb18da18dc78780110e12032c7a481791be500462ca86bd0e12219405d80251bfa03aa007c0190f5202ec0118021004a003c1ac8525002100be5739372804f11a463591a1255a16542cb8f0f18da0384160805d0d7a1c240fa8787003600bc90d85bd020e27d44aa816f02c62b9c17e802708fa252400584710abe339a013c22f00da11a46638183009600cc0808feb0e561cb47c1877b27c6009c12c4033811a33c46398c83081613cc28982e8805f468435e8469255a165400d8c6b19bd00b65498f1101a900ae02e800a800b00144be4029800a1e2200fc0051071006e00288e6803300141364017800a3b4200ac0052065004e0028efc80230014354400f804600942f0400b803a013c0008b5a8013004c1d640058016001400b853b002a002435686970d2a1b84355800f02f216f400884890c7618bc9f480d31779002e002800902c2002c00e4011802a004461486891805005e00b8c23002e00ac004401780121ab435580170922190a00bc015002230943448c00802b0024007800502ce05fc00b80190912123c5e1801b002a2f146078c21023600ca00dc00f001205fc0b38017000a00642448bc302f21b842dc80010d562f545e38b788033005c004800f02fe059c6118bc9182e309a00bc0090dce1ba400b86ad04c20154868801101fe042c6f188ba802f003c004817f000a000400486ad0d56005c2448be322ae29d200bc0190002005c4868005001e002400886ad0dd21aac3738be1184612242478c15181e26fc17d810b02ce2f1408d80331176308200cc00f00121b8466493e902ce2ef200bc00f002e0056004817f0029005e29d800f00121b840b98bb119924fa2002c00900221ba437380170ce6001200bd3ed001100160048c6b0012003c0b9801700021ba435581db003200140178bcd174a06dc4bd400580222ec45da82c9000900663558a2e802f003c0bc8008802b05cc5dc400f803a003c35686ab072d003e00486e11816124400a85bc801b141c82e400b8dc2405a004c00f00221ab435580090c02003400b800b17262fd45f38103253e3e0c395808508d2190c601400b802e0034004800f00160064081801b000e1b9c00886e90d5a09846c7822d00460bdc01b8bb70c0202143958f8327c200a200dc6ad0d5611a43218f668033003437380110dd21ab400582611b1e08b417b86ab002e0024300800f171e1a249f08b9f17421e3432186130fce11a400f4017801a0024300800f00221ab437486ab0dce005c13082f70032)) (q (ReplayFast.packedGroup 4 0x960008b428047000453a4021800228ba00fc00115c5006e00089ce803300040cb91e716d100462b6800a801f1f14005400d802a0072003c66b002900162a9937300220084504800d01c2001443d8c891e1e001c63687ef0672006c0078179044a041c1988019003d00460088021801a001443d8c6d19121c24065848f0036003c787805d1e92058c18c80e106723f1c2998eba80230034787800f000a21ec00d8fb30b2e1654003801106324dcc0bc821d044a42bc61f8331020e007e4c48d2d08fa30ca008c0071e1e1c24664800d00a6006c007805d001616f410e801112a9006e0028c6d032a103c0118fb2802315e41f94005824a3c3c35e87092342006c065801f013e32246fe8031006a009422c8005190a0514008401f824a008200dd1a1024a31b478786bd013e282464480210b2a008c00d8031006a00b46428011879e02c2007cc6d1e1e003413085f3003e0474010400d8022154c0078c6d003e00dc011800d1f65008e38480e6803f1c2402980bf152500462a980110042003c031855318da17cc132805d0d7a007a010ccdf092a001a008c5530249003e2a9800f002204549b94011801e0c3c070833e801f003c17880110032154c95640198b2e04aa008c7090aa6364489e800f8aa6322402e86bd255a165c2ca802f01ba) (q (ReplayFast.packedGroup 3 0x3edc7ac87c7003a1c140018013241e0082004c2490006002400d4007800e0032005c01d004e00aa003c6e3000e198c00c400780160ec4003400b803a003c37b86fd07a20f3c00583b10b2a00448c980f3015650ec0eb83a5002e00546ba943b005205d407d40158dee16f2008c5950056245c2bb802c801f20bc00e400d87620032005c3b1001619a400a81410049002e1d891bb0dee00bc1d8800b001e004404e86a3083a19a407e8945102a17f2005c02f0015009e2bb80268037008c010824d003500962ba85770049002e2b7800a805f067c0054007800e0072000c01d00ba00046df402d800223c2013c0011675) (ReplayFast.packedGroup 1 0x2001400e40018002000c005800705b20072001c0010016001c00f80230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35216 : (runProg 6 (evenMask 217) (s35216,get4 s35216 0) p35216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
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
  have good : Claims4 f s35216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z5227,Z761,Z761⟩,⟨Z1658,Z6518,Z1658,Z1658⟩,⟨Z2613,Z7398,Z2613,Z2613⟩⟩,⟨⟨Z164,(R Z4166 u84 84),Z164,Z164⟩,⟨Z958,(R Z5398 u90 90),Z958,Z958⟩,⟨Z1847,Z6773,Z1847,Z1847⟩,⟨(R u127 Z2866 127),(R Z7628 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4567 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5612 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z5057 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u95 Z1386 95),Z5833,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z7120,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z5266,Z799,Z799⟩,⟨Z1706,Z6690,Z1706,Z1706⟩,⟨Z2657,Z7461,Z2657,Z2657⟩⟩,⟨⟨Z267,(R Z4270 u90 90),Z267,Z267⟩,⟨Z1044,Z5457,Z1044,Z1044⟩,⟨Z1883,Z6798,Z1883,Z1883⟩,⟨(R u121 Z2957 121),Z7708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4654,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1183,(R (R Z5670 u42 42) u106 106),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3328⟩,⟨⟨Z644,(R (R Z5086 u84 84) u90 90),Z644,Z644⟩,⟨Z1481,Z6026,Z1481,Z1481⟩,⟨(R u40 Z2459 40),Z7191,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5315 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u106 106),Z6728,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7505,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z298,Z4342,Z298,Z298⟩,⟨Z1076,(R (R Z5511 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1923,(R Z6819 u28 28),Z1923,Z1923⟩,⟨(R u121 Z3048 121),(R Z7765 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4927 u42 42) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5730,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2250,Z6984,Z2250,Z2250⟩,Z3380⟩,⟨⟨Z680,(R Z5146 u84 84),Z680,Z680⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z6194 u28 28),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u57 Z2509 57),Z7241,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5363 u42 42) u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z6749,Z1814,Z1814⟩,⟨(R u126 Z2803 126),Z7580,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4474 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R (R Z5547 u42 42) u106 106),Z1110,Z1110⟩,⟨(R (R Z1972 u104 104) u110 110),Z6857,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z577 76),Z4958,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5770 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7046,Z2310,Z2310⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z5174 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6386,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z7292 u52 52),Z2556,Z2556⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3730,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z782,(R Z5238 u107 107),Z782,Z782⟩,⟨(R u1 Z1668 1),(R Z6554 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2635 u52 52),(R Z7413 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u76 Z185 76),Z4194,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),Z5423,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,Z6782,Z1854,Z1854⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7641 u52 52),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4582 u42 42) u106 106),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1148 7),(R Z5619 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1427,Z5962,Z1427,Z1427⟩,⟨(R Z2422 u63 63),(R Z7130 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,(R (R Z5271 u42 42) u106 106),Z804,Z804⟩,⟨(R Z1734 u42 42),(R Z6710 u52 52),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2662,Z7467,Z2662,Z2662⟩⟩,⟨⟨Z271,(R (R Z4278 u90 90) u107 107),Z271,Z271⟩,⟨Z1053,(R (R Z5467 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1897,(R Z6804 u52 52),Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7728 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1193,Z5683,Z1193,Z1193⟩,⟨Z2194,Z6945,Z2194,Z2194⟩,Z3341⟩,⟨⟨Z651,(R Z5109 u84 84),Z651,Z651⟩,⟨Z1490,Z6058,Z1490,Z1490⟩,⟨(R u46 (R u40 Z2469 40) 46),Z7207,(R u46 (R u40 Z2469 40) 46),(R u46 (R u40 Z2469 40) 46)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R (R (R Z5330 u42 42) u90 90) u106 106),Z864,Z864⟩,⟨(R Z1764 u106 106),Z6734,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7514,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4384 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z5524,Z1088,Z1088⟩,⟨(R u40 Z1928 40),Z6832,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3071,Z7799,Z3071,Z3071⟩⟩,⟨⟨Z506,(R Z4938 u90 90),Z506,Z506⟩,⟨(R u57 Z1244 57),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6991,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3386⟩,⟨⟨Z686,(R (R (R Z5151 u42 42) u84 84) u106 106),Z686,Z686⟩,⟨(R u95 Z1590 95),(R Z6226 u52 52),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 Z2518 57),(R Z7250 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z7586 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4494,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,Z5564,Z1116,Z1116⟩,⟨Z1977,Z6865,Z1977,Z1977⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z581 76),(R (R Z4981 u42 42) u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5777 u42 42) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,(R Z7066 u52 52),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u7 Z723 7),(R Z5195 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1637 95),(R Z6410 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7313,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,Z5247,Z787,Z787⟩,⟨(R u65 Z1692 65),(R Z6622 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z7427,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4215 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,Z5435,Z973,Z973⟩,⟨Z1864,Z6787,Z1864,Z1864⟩,⟨(R u57 Z2946 57),Z7684,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4592 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5653 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6898,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3318⟩,⟨⟨Z620,(R Z5068 u84 84),Z620,Z620⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨Z2429,Z7152,Z2429,Z2429⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5277 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,Z6716,Z1739,Z1739⟩,⟨Z2694,Z7473,Z2694,Z2694⟩⟩,⟨⟨Z290,(R Z4291 u90 90),Z290,Z290⟩,⟨Z1062,(R Z5473 u107 107),Z1062,Z1062⟩,⟨Z1902,Z6810,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7744 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1203,(R (R Z5709 u42 42) u106 106),Z1203,Z1203⟩,⟨Z2207,(R Z6961 u28 28),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u46 Z656 46),(R Z5121 u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1536 126),Z6114,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2490,Z7220,Z2490,Z2490⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R Z5340 u90 90),Z879,Z879⟩,⟨Z1787,Z6740,Z1787,Z1787⟩,⟨Z2758,(R Z7520 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),Z4414,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5534,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z1937 40),(R Z6840 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7812,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4943 u90 90) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R (R Z6999 u28 28) u52 52),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3413⟩,⟨⟨Z695,(R (R Z5157 u84 84) u107 107),Z695,Z695⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6322,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2538 121),Z7271,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4094,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R (R (R Z5377 u42 42) u90 90) u106 106),Z924,Z924⟩,⟨(R u40 Z1823 40),Z6758,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 Z2826 56),(R Z7591 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z5594,Z1123,Z1123⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6870,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u127 (R u95 Z3244 95) 127)⟩,⟨⟨(R u76 Z585 76),(R (R Z5013 u42 42) u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u95 Z1372 95),(R Z5789 u107 107),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7084,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u71 Z740 71),(R Z5202 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1642 95),(R Z6442 u52 52),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2599,(R Z7341 u52 52),Z2599,Z2599⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z5254,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R Z6646 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7440,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5447,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1868,Z6792,Z1868,Z1868⟩,⟨(R u121 Z2952 121),(R Z7693 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4614 u107 107),Z387,Z387⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5665 u42 42) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2095 57),Z6910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324⟩,⟨⟨Z629,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),Z6002,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2441 127),Z7157,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z6720,Z1751,Z1751⟩,⟨(R Z2713 u120 120),Z7494,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z294,Z4322,Z294,Z294⟩,⟨Z1072,Z5482,Z1072,Z1072⟩,⟨Z1914,Z6815,Z1914,Z1914⟩,⟨(R u57 Z3033 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4915 u84 84),Z440,Z440⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5713 u42 42) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2213,Z6978,Z2213,Z2213⟩,Z3373⟩,⟨⟨(R u46 Z665 46),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1547 u90 90),Z6154,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2503 u110 110),Z7231,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,(R Z5346 u90 90),Z887,Z887⟩,⟨Z1792,Z6745,Z1792,Z1792⟩,⟨(R Z2767 u125 125),(R Z7544 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4434 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R (R Z5543 u42 42) u106 106),Z1106,Z1106⟩,⟨Z1957,(R Z6845 u28 28),Z1957,Z1957⟩,⟨Z3118,Z7829,Z3118,Z3118⟩⟩,⟨⟨(R Z545 u107 107),(R Z4947 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1282 u90 90),(R (R Z5764 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z7020 u52 52),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R Z703 u110 110),(R Z5167 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,Z6350,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7277,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R (R (R Z4150 u42 42) u84 84) u106 106),Z141,Z141⟩,⟨Z941,(R (R Z5385 u90 90) u107 107),Z941,Z941⟩,⟨(R u40 Z1831 40),Z6766,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2851 u63 63),(R Z7596 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4560 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R (R (R Z5608 u42 42) u106 106) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z589 76),(R (R Z5017 u42 42) u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 Z1379 95),(R Z5800 u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7100,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3488⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5212 u42 42) u106 106),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1649,(R Z6494 u28 28),Z1649,Z1649⟩,⟨Z2608,Z7370,Z2608,Z2608⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,Z5229,Z774,Z774⟩,⟨Z1659,(R Z6526 u52 52),Z1659,Z1659⟩,⟨Z2625,Z7400,Z2625,Z2625⟩⟩,⟨⟨(R Z165 u12 12),(R Z4167 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z961,(R Z5406 u90 90),Z961,Z961⟩,⟨Z1848,Z6775,Z1848,Z1848⟩,⟨(R u127 Z2868 127),(R Z7633 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4570 u42 42) u106 106),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1139 7),(R (R Z5613 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z594 76),(R Z5059 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1387,Z5845,Z1387,Z1387⟩,⟨Z2401,Z7121,Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R (R (R Z5268 u42 42) u106 106) u107 107),Z800,Z800⟩,⟨Z1712,(R Z6694 u52 52),Z1712,Z1712⟩,⟨Z2658,Z7464,Z2658,Z2658⟩⟩,⟨⟨Z268,(R (R (R Z4274 u42 42) u90 90) u106 106),Z268,Z268⟩,⟨Z1046,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1046,Z1046⟩,⟨Z1893,Z6799,Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z7714,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4658,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1187,(R Z5673 u107 107),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z6935,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨Z646,(R (R (R Z5092 u42 42) u84 84) u106 106),Z646,Z646⟩,⟨(R u95 Z1484 95),Z6030,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2461,Z7195,Z2461,Z2461⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z6729 u52 52),Z1761,Z1761⟩,⟨(R (R Z2718 u84 84) u120 120),Z7508,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4346,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z5513,Z1077,Z1077⟩,⟨Z1924,Z6821,Z1924,Z1924⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7766 u28 28) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4931,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5736,Z1235,Z1235⟩,⟨Z2259,Z6985,Z2259,Z2259⟩,Z3382⟩,⟨⟨Z681,(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),Z681,Z681⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6206,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u57 Z2512 57),Z7244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3903 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z5365 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z6750,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2806 126),Z7581,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4478 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R (R Z5549 u42 42) u106 106),Z1112,Z1112⟩,⟨(R (R Z1974 u104 104) u110 110),Z6859,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z578 76),Z4959,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1341,(R (R Z5772 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2332,(R Z7051 u52 52),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R Z5176 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1633 95),(R Z6394 u52 52),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2560,(R Z7297 u28 28),Z2560,Z2560⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z783 u12 12),Z5239,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z6562 u28 28) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z7416,Z2640,Z2640⟩⟩,⟨⟨(R Z190 u84 84),Z4206,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),Z5425,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1858,(R Z6783 u28 28),Z1858,Z1858⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4583 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5625,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6894,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z598 76),(R Z5065 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1430 76),Z5970,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2423,(R (R Z7135 u28 28) u52 52),Z2423,Z2423⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5272 u42 42) u106 106),Z808,Z808⟩,⟨Z1735,Z6713,Z1735,Z1735⟩,⟨Z2663,Z7470,Z2663,Z2663⟩⟩,⟨⟨Z287,(R (R Z4280 u90 90) u107 107),Z287,Z287⟩,⟨Z1054,(R (R Z5468 u42 42) u106 106),Z1054,Z1054⟩,⟨Z1898,Z6806,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7729,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1195 56),Z5685,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2196,Z6952,Z2196,Z2196⟩,Z3351⟩,⟨⟨Z652,(R (R (R Z5117 u42 42) u84 84) u106 106),Z652,Z652⟩,⟨(R Z1498 u125 125),Z6074,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u40 Z2472 40),Z7208,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z5332 u90 90),Z873,Z873⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z7515,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4394,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5525,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1929 46),Z6833,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7800,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4939 u90 90),Z512,Z512⟩,⟨(R u57 Z1245 57),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2267 u12 12),(R Z6993 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3388⟩,⟨⟨Z689,(R (R (R Z5152 u42 42) u84 84) u106 106),Z689,Z689⟩,⟨(R u95 Z1591 95),Z6266,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 Z2522 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4082 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R (R Z5374 u42 42) u90 90) u106 106),Z917,Z917⟩,⟨(R u40 Z1819 40),(R Z6754 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2818 126),Z7587,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4506,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,Z5566,Z1118,Z1118⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6866,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z582 76),(R (R Z4992 u42 42) u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5779 u42 42) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7074,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1638 95),Z6418,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2589,(R Z7322 u28 28),Z2589,Z2589⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z788,(R (R Z5248 u42 42) u106 106),Z788,Z788⟩,⟨(R u65 Z1694 65),Z6626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7433,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4226,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z5436,Z976,Z976⟩,⟨(R Z1865 u104 104),Z6789,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7689 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4594 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5659,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6899 u52 52),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3319⟩,⟨⟨Z621,(R Z5071 u84 84),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5986,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2430 127),Z7154,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5286,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z6717,Z1741,Z1741⟩,⟨Z2695,(R Z7484 u52 52),Z2695,Z2695⟩⟩,⟨⟨Z291,(R Z4294 u90 90),Z291,Z291⟩,⟨Z1064,(R Z5474 u107 107),Z1064,Z1064⟩,⟨Z1903,Z6811,Z1903,Z1903⟩,⟨(R u57 Z3021 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4906 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R (R Z5710 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2209,Z6964,Z2209,Z2209⟩,Z3357⟩,⟨⟨Z657,(R Z5122 u84 84),Z657,Z657⟩,⟨(R u126 Z1541 126),Z6118,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,Z7223,Z2499,Z2499⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R (R (R Z5342 u42 42) u90 90) u106 106),Z881,Z881⟩,⟨Z1788,Z6741,Z1788,Z1788⟩,⟨Z2761,(R Z7524 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),Z4422,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5535,Z1103,Z1103⟩,⟨(R u46 (R u40 Z1939 40) 46),(R Z6841 u28 28),(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,⟨Z3102,(R Z7813 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R Z518 u12 12),(R Z4944 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z7009,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3415⟩,⟨⟨(R Z700 u110 110),(R (R Z5158 u84 84) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z6334,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2541 121),Z7272,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R (R (R Z5378 u42 42) u90 90) u106 106),Z926,Z926⟩,⟨(R u40 Z1825 40),Z6760,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2829 56),(R Z7593 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,(R (R Z5598 u42 42) u106 106),Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z6871,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u76 Z586 76),(R (R Z5014 u42 42) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u95 Z1373 95),(R Z5790 u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2347 u125 125),Z7088,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨(R u71 Z742 71),(R Z5203 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,Z6446,Z1643,Z1643⟩,⟨Z2602,Z7346,Z2602,Z2602⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z796 76),(R (R Z5258 u42 42) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z6650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7443,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z5450,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1869 u104 104),Z6794,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2953 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4642,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5666 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z6915 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3325⟩,⟨⟨Z631,(R (R (R Z5079 u84 84) u90 90) u107 107),Z631,Z631⟩,⟨(R u95 Z1475 95),Z6006,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 Z2443 127),(R Z7168 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3522⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u65 Z847 65),Z5292,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z6721 u28 28),Z1754,Z1754⟩,⟨(R (R Z2714 u84 84) u120 120),Z7495,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R (R Z4330 u42 42) u106 106),Z295,Z295⟩,⟨Z1073,Z5486,Z1073,Z1073⟩,⟨Z1919,(R Z6816 u52 52),Z1919,Z1919⟩,⟨(R u57 Z3034 57),(R Z7753 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z446,(R Z4921 u90 90),Z446,Z446⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5715 u42 42) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,(R Z6980 u52 52),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u46 Z667 46),(R Z5140 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u95 Z1580 95),(R Z6162 u52 52),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7236 u52 52),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R (R Z5353 u42 42) u90 90) u106 106),Z897,Z897⟩,⟨Z1794,(R Z6746 u52 52),Z1794,Z1794⟩,⟨(R Z2769 u125 125),Z7548,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4442,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R (R Z5544 u42 42) u106 106),Z1107,Z1107⟩,⟨Z1960,(R (R Z6846 u28 28) u52 52),Z1960,Z1960⟩,⟨Z3119,(R Z7830 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z573 76),Z4952,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5766 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z7021,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3424⟩,⟨⟨(R Z704 u110 110),(R Z5168 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6358,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7281 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩⟩,⟨⟨⟨Z160,(R (R Z4154 u84 84) u107 107),Z160,Z160⟩,⟨Z942,(R Z5390 u90 90),Z942,Z942⟩,⟨Z1833,(R Z6769 u28 28),Z1833,Z1833⟩,⟨(R u127 Z2862 127),Z7605,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4562 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R (R Z5609 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨(R u76 Z590 76),(R (R Z5019 u42 42) u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1381,Z5821,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7107,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3489⟩,⟨⟨(R u71 Z749 71),(R Z5213 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z6502,Z1650,Z1650⟩,⟨Z2610,Z7377,Z2610,Z2610⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z5235,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z6530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7404,Z2632,Z2632⟩⟩,⟨⟨(R Z166 u12 12),(R Z4184 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),Z5419,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1852,Z6779,Z1852,Z1852⟩,⟨(R u127 Z2869 127),Z7636,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4571 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z5615 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6890,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u76 Z595 76),(R Z5060 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1391,Z5848,Z1391,Z1391⟩,⟨Z2402,Z7127,Z2402,Z2402⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),(R (R Z5269 u42 42) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1713,Z6698,Z1713,Z1713⟩,⟨Z2660,Z7465,Z2660,Z2660⟩⟩,⟨⟨Z269,(R (R (R Z4275 u42 42) u90 90) u106 106),Z269,Z269⟩,⟨Z1049,(R (R Z5465 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1894,Z6800,Z1894,Z1894⟩,⟨(R u121 Z2962 121),(R Z7716 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1189 56),Z5680,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6939,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3335⟩,⟨⟨Z647,(R (R (R Z5105 u42 42) u84 84) u106 106),Z647,Z647⟩,⟨(R u95 Z1485 95),Z6046,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u40 Z2463 40),Z7202,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5318 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u106 106),Z6731,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2719,(R Z7510 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4382 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z5521,Z1079,Z1079⟩,⟨(R u40 Z1925 40),(R Z6829 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7768 u28 28) u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4932,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1239 57),Z5748,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2263 u42 42),Z6988,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3384⟩,⟨⟨Z683,(R (R (R Z5149 u42 42) u84 84) u106 106),Z683,Z683⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6218,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 Z2515 57),(R Z7246 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5366 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z6751,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2807 126),Z7582,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,(R Z5551 u107 107),Z1113,Z1113⟩,⟨(R Z1975 u110 110),(R Z6861 u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z579 76),(R (R Z4969 u42 42) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1355,(R (R Z5774 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R Z5181 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1634 95),Z6398,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7299,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z784 u12 12),Z5241,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1680,Z6602,Z1680,Z1680⟩,⟨Z2642,Z7419,Z2642,Z2642⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z969,Z5431,Z969,Z969⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7667,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4584 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5628,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6895,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R u126 Z3306 126)⟩,⟨⟨Z599,(R Z5066 u84 84),Z599,Z599⟩,⟨(R u76 Z1439 76),Z5974,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2425 u63 63),Z7145,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5273 u42 42) u106 106),Z811,Z811⟩,⟨(R Z1736 u42 42),Z6714,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,Z7471,Z2664,Z2664⟩⟩,⟨⟨Z288,(R Z4286 u90 90),Z288,Z288⟩,⟨Z1056,(R (R Z5469 u42 42) u106 106),Z1056,Z1056⟩,⟨Z1899,Z6807,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7732 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1197 56),Z5689,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2197,Z6955,Z2197,Z2197⟩,Z3352⟩,⟨⟨Z653,(R Z5119 u84 84),Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z6094 u52 52),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2486,Z7216,Z2486,Z2486⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,(R Z5333 u90 90),Z875,Z875⟩,⟨Z1770,Z6737,Z1770,Z1770⟩,⟨(R (R Z2744 u54 54) u61 61),Z7516,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4398,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5528,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,Z6835,Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7801 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4940 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6994 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3390⟩,⟨⟨Z690,(R (R (R Z5153 u42 42) u84 84) u106 106),Z690,Z690⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6294,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 Z2524 57),Z7265,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4083 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R (R (R Z5375 u42 42) u90 90) u106 106),Z919,Z919⟩,⟨Z1820,Z6756,Z1820,Z1820⟩,⟨(R Z2821 u120 120),(R Z7589 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4515 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R Z5588 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6867 u52 52),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u76 Z583 76),(R (R Z5002 u42 42) u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),(R (R Z5781 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7075,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u71 Z736 71),(R Z5200 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1640 95),Z6422,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2596,Z7325,Z2596,Z2596⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z790 76),Z5250,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),Z6638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z7436,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4230,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R (R Z5444 u42 42) u106 106),Z982,Z982⟩,⟨(R Z1866 u104 104),Z6790,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7690 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4598 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u40 Z2052 40),Z6900,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3321⟩,⟨⟨Z625,(R (R Z5075 u84 84) u90 90),Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5990 u28 28),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2435 127),Z7155,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5287,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z6718,Z1744,Z1744⟩,⟨Z2700,Z7490,Z2700,Z2700⟩⟩,⟨⟨Z292,(R Z4306 u90 90),Z292,Z292⟩,⟨Z1067,(R Z5475 u107 107),Z1067,Z1067⟩,⟨Z1905,Z6812,Z1905,Z1905⟩,⟨(R u57 Z3022 57),(R Z7750 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4908 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5711 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2210,Z6971,Z2210,Z2210⟩,Z3359⟩,⟨⟨(R u46 Z659 46),(R Z5125 u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1542 126),Z6126,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7225 u52 52),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R Z5343 u90 90) u107 107),Z882,Z882⟩,⟨Z1790,Z6742,Z1790,Z1790⟩,⟨Z2764,(R Z7527 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4430 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z5536,Z1104,Z1104⟩,⟨(R u46 Z1942 46),(R Z6842 u28 28),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3115,(R Z7821 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z519,(R Z4945 u90 90),Z519,Z519⟩,⟨(R u121 Z1279 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),Z7012,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3417⟩,⟨⟨(R Z701 u110 110),(R Z5165 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6338,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2542 121),Z7274,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R (R (R Z5380 u42 42) u90 90) u106 106),Z938,Z938⟩,⟨Z1827,(R Z6762 u52 52),Z1827,Z1827⟩,⟨(R u56 Z2831 56),(R Z7594 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z334,(R (R (R Z4556 u42 42) u106 106) u107 107),Z334,Z334⟩,⟨Z1125,Z5600,Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z6879 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R u76 Z587 76),(R (R Z5015 u42 42) u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1375,(R Z5791 u107 107),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7096,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3472⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5206 u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1644,Z6450,Z1644,Z1644⟩,⟨Z2605,(R Z7355 u28 28),Z2605,Z2605⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z797 76),Z5260,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z6666 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z7446 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z5454 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1870 u104 104),Z6795,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2955 121),(R Z7696 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5667 u42 42) u106 106),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2099 57),Z6916,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨Z632,(R (R Z5080 u84 84) u90 90),Z632,Z632⟩,⟨(R u95 Z1476 95),Z6014,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2449 u107 107),Z7181,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z5293,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z6723,Z1757,Z1757⟩,⟨(R (R Z2715 u84 84) u120 120),Z7497,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z296,(R Z4334 u107 107),Z296,Z296⟩,⟨Z1074,Z5492,Z1074,Z1074⟩,⟨Z1920,Z6817,Z1920,Z1920⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7757 u28 28) u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4922,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1232 u120 120),(R Z5717 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,Z6981,Z2247,Z2247⟩,Z3376⟩,⟨⟨(R u46 Z670 46),(R Z5141 u84 84),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u95 Z1581 95),Z6178,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7237,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5355 u90 90),Z909,Z909⟩,⟨Z1797,Z6747,Z1797,Z1797⟩,⟨(R Z2770 u125 125),(R Z7568 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4450,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5545 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1969,(R Z6847 u28 28),Z1969,Z1969⟩,⟨Z3120,(R Z7838 u52 52),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z574 76),Z4954,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5768 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2302 46),(R Z7032 u52 52),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3425⟩,⟨⟨Z705,(R Z5170 u84 84),Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z6362 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2550 121),(R Z7288 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4155 u84 84) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z943,(R Z5395 u90 90),Z943,Z943⟩,⟨(R u40 Z1836 40),Z6771,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2863,Z7614,Z2863,Z2863⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4564 u42 42) u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1129,(R (R Z5610 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R u76 Z591 76),(R Z5021 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u95 Z1384 95),Z5826,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7111,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3491⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5223,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1651,Z6506,Z1651,Z1651⟩,⟨Z2611,(R Z7381 u52 52),Z2611,Z2611⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R (R Z5237 u42 42) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R Z6542 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7412,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4190 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),(R (R Z5421 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,Z6780,Z1853,Z1853⟩,⟨(R Z2874 u120 120),Z7639,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4575 u42 42) u106 106),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1145 7),(R Z5617 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6891 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z596 76),(R Z5062 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1426 76),Z5954,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2408,(R Z7129 u28 28),Z2408,Z2408⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R (R Z5270 u42 42) u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1724,(R Z6702 u52 52),Z1724,Z1724⟩,⟨Z2661,(R Z7466 u52 52),Z2661,Z2661⟩⟩,⟨⟨Z270,(R (R (R Z4276 u42 42) u90 90) u106 106),Z270,Z270⟩,⟨Z1051,(R (R Z5466 u42 42) u106 106),Z1051,Z1051⟩,⟨Z1895,Z6802,Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z7717,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4674,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1191 56),Z5682,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2191,Z6943,Z2191,Z2191⟩,Z3339⟩,⟨⟨Z649,(R Z5108 u84 84),Z649,Z649⟩,⟨(R u95 Z1487 95),Z6050,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u46 (R u40 Z2465 40) 46),Z7204,(R u46 (R u40 Z2465 40) 46),(R u46 (R u40 Z2465 40) 46)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5328 u90 90),Z859,Z859⟩,⟨(R Z1763 u106 106),Z6733,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4383 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5522 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u46 (R u40 Z1926 40) 46),Z6831,(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,⟨(R u121 Z3059 121),Z7797,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R Z4937 u90 90),Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6990 u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3385⟩,⟨⟨Z684,(R (R (R Z5150 u42 42) u84 84) u106 106),Z684,Z684⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6222,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 Z2516 57),Z7247,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R Z3939 u107 107),Z88,Z88⟩,⟨(R Z915 u90 90),(R Z5367 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),Z6752,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z7584,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4490,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5559,Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u110 110),Z6863,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z580 76),Z4971,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1361,(R (R Z5775 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2336,Z7061,Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z5194 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1635 95),Z6406,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7300,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z5245,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),Z6614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z7423,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4214 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R (R Z5433 u42 42) u106 106),Z971,Z971⟩,⟨Z1860,Z6786,Z1860,Z1860⟩,⟨(R u57 Z2941 57),Z7672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5630,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6897,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3317⟩,⟨⟨Z609,(R Z5067 u84 84),Z609,Z609⟩,⟨(R (R Z1442 u84 84) u90 90),Z5978,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2426 u63 63),Z7148,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5275 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z6715,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,(R Z7472 u52 52),Z2665,Z2665⟩⟩,⟨⟨Z289,(R Z4290 u90 90),Z289,Z289⟩,⟨Z1058,(R (R Z5471 u42 42) u106 106),Z1058,Z1058⟩,⟨Z1900,(R Z6808 u28 28),Z1900,Z1900⟩,⟨Z3018,(R Z7741 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1200 56),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2198,(R Z6957 u52 52),Z2198,Z2198⟩,Z3353⟩,⟨⟨Z654,(R Z5120 u84 84),Z654,Z654⟩,⟨(R u126 Z1535 126),Z6098,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2487,(R Z7217 u28 28),Z2487,Z2487⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R Z5334 u90 90),Z877,Z877⟩,⟨Z1773,(R Z6738 u28 28),Z1773,Z1773⟩,⟨Z2757,Z7518,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5532 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 (R u40 Z1935 40) 46),(R Z6837 u52 52),(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7802,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4942 u42 42) u90 90) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),(R (R (R Z5757 u42 42) u106 106) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2285,(R Z6997 u28 28),Z2285,Z2285⟩,Z3412⟩,⟨⟨Z692,(R (R (R Z5155 u42 42) u84 84) u106 106),Z692,Z692⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6306,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2535 121),(R Z7270 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4084 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,(R (R (R Z5376 u42 42) u90 90) u106 106),Z922,Z922⟩,⟨Z1822,Z6757,Z1822,Z1822⟩,⟨Z2825,(R Z7590 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4516 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5590,Z1121,Z1121⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6868,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5012 u42 42) u106 106) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R (R Z5784 u42 42) u106 106),Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),Z7082,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5201 u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1641 95),Z6426,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2598,Z7336,Z2598,Z2598⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),Z5251,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),Z6642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7437,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5446,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1867 u104 104),(R Z6791 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7691 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4602 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1171 71),(R (R Z5664 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,Z3323⟩,⟨⟨Z628,(R (R Z5077 u84 84) u90 90),Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5998,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2437 127),(R Z7156 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5288,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z6719,Z1750,Z1750⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨Z1070,Z5481,Z1070,Z1070⟩,⟨Z1908,Z6814,Z1908,Z1908⟩,⟨(R u57 Z3032 57),(R Z7751 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R (R (R Z4911 u42 42) u84 84) u106 106),Z436,Z436⟩,⟨(R Z1229 u84 84),(R (R Z5712 u42 42) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6975,Z2212,Z2212⟩,Z3372⟩,⟨⟨Z663,(R (R (R Z5128 u42 42) u84 84) u106 106),Z663,Z663⟩,⟨(R u126 Z1546 126),Z6142,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7227,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z5344 u90 90),Z884,Z884⟩,⟨Z1791,Z6744,Z1791,Z1791⟩,⟨(R Z2766 u125 125),(R (R Z7529 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4431 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1105,Z1105⟩,⟨Z1956,(R Z6844 u28 28),Z1956,Z1956⟩,⟨Z3117,(R Z7828 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z522 76),(R Z4946 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7018,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3420⟩,⟨⟨(R Z702 u110 110),(R Z5166 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u95 Z1600 95),(R Z6342 u52 52),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2544 121),(R Z7276 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R (R Z5382 u90 90) u107 107),Z940,Z940⟩,⟨(R u40 Z1829 40),Z6764,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2832 56),(R (R Z7595 u28 28) u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4559 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,Z5601,Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6880,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨(R u76 Z588 76),(R (R Z5016 u42 42) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u95 Z1378 95),(R Z5792 u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7097 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3475⟩,⟨⟨(R u71 Z746 71),Z5210,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z6486 u52 52),Z1646,Z1646⟩,⟨Z2607,(R (R Z7360 u28 28) u52 52),Z2607,Z2607⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z5261,Z798,Z798⟩,⟨(R u65 Z1704 65),Z6670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R (R Z7451 u28 28) u52 52),Z2656,Z2656⟩⟩,⟨⟨Z247,(R Z4268 u90 90),Z247,Z247⟩,⟨Z1032,Z5456,Z1032,Z1032⟩,⟨Z1871,(R Z6796 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4650,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z5668 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z2105 u42 42),(R Z6922 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3327⟩,⟨⟨Z635,(R (R Z5081 u84 84) u90 90),Z635,Z635⟩,⟨Z1478,(R Z6022 u52 52),Z1478,Z1478⟩,⟨Z2454,(R Z7186 u52 52),Z2454,Z2454⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u106 106),Z6724,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2716 u84 84),(R Z7499 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z297,(R Z4335 u107 107),Z297,Z297⟩,⟨Z1075,Z5509,Z1075,Z1075⟩,⟨Z1921,Z6818,Z1921,Z1921⟩,⟨(R u121 Z3046 121),(R (R Z7764 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4925,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5718 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,(R Z6982 u28 28),Z2248,Z2248⟩,Z3378⟩,⟨⟨Z679,(R Z5144 u84 84),Z679,Z679⟩,⟨(R u95 Z1582 95),Z6190,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2507,Z7240,Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5356 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z6748,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),(R Z7578 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4469,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R (R Z5546 u42 42) u106 106),Z1109,Z1109⟩,⟨(R (R Z1971 u104 104) u110 110),Z6856,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3121,(R Z7849 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4956 u42 42) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5769 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2304 46),Z7042,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R Z5172 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6374,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7290 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4162 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z954,(R Z5397 u90 90),Z954,Z954⟩,⟨Z1846,Z6772,Z1846,Z1846⟩,⟨(R u127 Z2865 127),(R Z7616 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4566 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5611 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6887,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u76 Z592 76),Z5034,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u95 Z1385 95),Z5830,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7117,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3493⟩,⟨⟨Z758,(R (R Z5225 u42 42) u106 106),Z758,Z758⟩,⟨Z1652,Z6510,Z1652,Z1652⟩,⟨Z2612,(R Z7393 u52 52),Z2612,Z2612⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35216 ok35216)
