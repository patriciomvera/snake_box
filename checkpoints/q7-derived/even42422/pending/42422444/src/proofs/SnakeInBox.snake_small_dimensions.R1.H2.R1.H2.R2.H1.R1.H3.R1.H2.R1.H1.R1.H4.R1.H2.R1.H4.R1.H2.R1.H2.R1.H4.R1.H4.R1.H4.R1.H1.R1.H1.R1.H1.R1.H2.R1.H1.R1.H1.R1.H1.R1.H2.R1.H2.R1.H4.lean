import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1138788) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 1035930175722176566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 8560027917512914272268) (lf 14966972615) (lf 14966972615)) (lf 2040055)) (node (node (lf 918828891447050372) (lf 94561490010152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 135254024700054) (lf 909828289731313684) (lf 135254024700054) (lf 135254024700054)) (lf 3490077)) (node (node (lf 10256524826167014998022) (lf 136347495727144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197744825) (lf 13691027532) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668560) (lf 828755800930730020) (lf 140752589668560) (lf 140752589668560)) (lf 3490121)) (node (node (lf 2617548835) (lf 119852807667764) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1103509462121775126) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644907238) (lf 7305793463174249873470) (lf 16644907238) (lf 16644907238)) (lf 3441021))) (node (node (node (lf 1597579) (lf 837753097467363352) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 13690830902) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 7674728317161321299980) (lf 114912724066449) (lf 114912724066449)) (lf 1007675)) (node (node (lf 1695903) (lf 119852807651368) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 112163071557696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297449857048) (lf 8191264177221939052564) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3195179)) (node (node (lf 1269787) (lf 837764092583657516) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1008922873220038740) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 828759099599880230) (lf 59930162274341) (lf 59930162274341)) (lf 3178841)) (node (node (lf 29139809902627) (lf 954868679756480564) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 16443179096) (lf 1663051) (lf 1663051)) (lf 7315693613) (lf 327687))) (node (node (node (lf 11074117765) (lf 7084387477402337886232) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 819254) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 6125012668180596998164) (lf 14295916739) (lf 14295916739)) (lf 14093884496544365527102)) (node (node (lf 1204243) (lf 1116994970222805032) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 1008911878103760960) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 936849887629803542) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473717)) (node (node (lf 6241345557) (lf 864785693166534700) (lf 6241345557) (lf 6241345557)) (node (lf 97926681115943860034904068) (lf 14630764634) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643271) (lf 8191264187117543702566) (lf 128108608643271) (lf 128108608643271)) (lf 3514795)) (node (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 5682263784414951669772) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 116553870131211))) (node (node (node (lf 106507) (lf 918817895323631640) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 864793391492759610) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726246480931749908) (lf 828753600833699860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244301)) (node (node (lf 1677893651) (lf 112158642372648) (lf 1677893651) (lf 1677893651)) (node (lf 96111964126363120197550110) (lf 1008916276150272072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932668928030) (lf 792718202718519322) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3350935)) (node (node (lf 12819095707) (lf 1008900881242652716) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 15436071014) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266164902) (lf 104465953390654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309935)) (node (node (lf 57727649128487) (lf 1117015860944044084) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 7305586270103599759372) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 1008916274136809479)))) (node (node (node (node (lf 286731) (lf 16644137080) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 918839882200645686) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 828755799320117260) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583272)) (node (node (lf 647179) (lf 918828887084204072) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7231979442191768993812) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 10671562903) (lf 16643981352) (lf 10671562903) (lf 10671562903)) (node (lf 9445602264933595545776) (lf 136353133035596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 792723700276658212) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 6644097059) (lf 136347495350324) (lf 6644097059) (lf 6644097059)) (node (lf 12101532535098593321030) (lf 134701180977188) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16644907208) (lf 891817185730150462) (lf 16644907208) (lf 16644907208)) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 954846689523826712) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8707655931444491223180) (lf 116554944118838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 891789697939456012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1711434936395595868)) (node (node (lf 139277) (lf 8456142888) (lf 139277) (lf 139277)) (node (lf 16644571321) (lf 8265096213702441074752) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 8560226080294565445652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440941)) (node (node (lf 85232590957989897410068490) (lf 981879282806997036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 126458065109076) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 891813892429758502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)) (node (node (lf 29139809902597) (lf 1035933474257109044) (lf 29139809902597) (lf 29139809902597)) (node (lf 12175256455500754599946) (lf 134703328460868) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906480301) (lf 11543863340))) (node (node (node (lf 13221798021) (lf 102264782405656) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 126452293746742) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 7231817312605183361044) (lf 1728659) (lf 1728659)) (lf 141303889002688)) (node (node (lf 1812127763) (lf 105559827677224) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844155546) (lf 105561572802624) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761947) (lf 6272631660065350516762) (lf 761947) (lf 761947)) (lf 3408183)) (node (node (lf 1302559) (lf 7822338316140471222316) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1117015860944076896) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 909828291207708714) (lf 131407277777063) (lf 131407277777063)) (lf 3539301)) (node (node (lf 88858040197222780681601030) (lf 1008922871206674484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (lf 811059) (lf 123151745204235))) (node (node (node (lf 1155211) (lf 9150539907251877609496) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 112162668904506) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098995421161226388) (lf 7674593213570546450452) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 5704458261) (lf 14227767336) (lf 5704458261) (lf 5704458261)) (node (lf 106115691405471) (lf 126457259802696) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 101165405241370) (lf 15101321423) (lf 15101321423)) (lf 3473729)) (node (node (lf 14966841503) (lf 11543543852) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 666609718919331852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498697) (lf 107764488273988) (lf 57731273498697) (lf 57731273498697)) (lf 3391859)) (node (node (lf 1400875) (lf 8456536116) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 6125012663782550487052) (lf 6375989323) (lf 6375989323)) (lf 958549) (lf 981901276328181844)))) (node (node (node (node (lf 548899) (lf 10200875032) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 105559827677238) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396576851988690042896) (lf 909828289194442764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905775456441)) (node (node (lf 1187979) (lf 1035922479140667432) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 7822320312737077985344) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865689) (lf 7305793440084505690132) (lf 66526426865689) (lf 66526426865689)) (lf 3211559)) (node (node (lf 48929945346069) (lf 918828887084269612) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620096901296) (lf 981901273710936148) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 936849888569327652) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 15235063971) (lf 954865381221548084) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 134701315194918) (lf 128107132035271) (lf 128107132035271)) (lf 15235375275) (lf 3473791))) (node (node (node (lf 2483200005) (lf 10200973336) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 14630469686) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 8781559983183671934988) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007277)) (node (node (lf 663569) (lf 6711328808) (lf 663569) (lf 663569)) (node (lf 1531963) (lf 954868682575216704) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7453178242589612261398) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 837756402512576650) (lf 11543167020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 1117009264277127252) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 999900283486847014) (lf 61029942616103) (lf 61029942616103)) (lf 3490139)) (node (node (lf 88253503491431971867082756) (lf 954873077803057204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 134704133767248) (lf 14698520779) (lf 14698520779)) (lf 1648378493358686254) (lf 123151745187851))) (node (node (node (lf 10268844165) (lf 105563317338136) (lf 10268844165) (lf 10268844165)) (node (lf 12819226795) (lf 7379562422871689527354) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 693635712381304852) (lf 48933972369429) (lf 48933972369429)) (lf 3260675)) (node (node (lf 14161191059) (lf 1035937872303685672) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 1116998269160849472) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 828753601236353050) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 778271) (lf 918828890439909420) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 136354475212896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 882806693846089776) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 127005338427555) (lf 116556688949300) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 7305577262904345001996) (lf 130306155323533) (lf 130306155323533)) (lf 2007267) (lf 12482723851))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 954865382295502906) (lf 105564995961004) (lf 105564995961004)) (node (lf 14161600663) (lf 7453250299084138692628) (lf 14161600663) (lf 14161600663)) (lf 3211543)) (node (node (lf 117108257235077) (lf 1035947767908483112) (lf 117108257235077) (lf 117108257235077)) (node (lf 864796144299262110) (lf 954875277900152908) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 7453376403172240179226) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 532505) (lf 1035922480751755308) (lf 532505) (lf 532505)) (node (lf 1035941177416278210) (lf 1103472078591655956) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 57731273269289) (lf 1044943977549987910) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 10994520702000933650442) (lf 1032244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 7010456379322219577356) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 116557561708628)))) (node (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 13422362678) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 7453340366678639755276) (lf 114912858317001) (lf 114912858317001)) (lf 1121531563521933496)) (node (node (lf 1302667) (lf 3624304680) (lf 1302667) (lf 1302667)) (node (lf 65425170161687) (lf 7822338327135587500096) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426767385) (lf 7674737328758622568468) (lf 66526426767385) (lf 66526426767385)) (lf 3326247)) (node (node (lf 101715094462613) (lf 1035922479140732972) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 1008922871475208276) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520101) (lf 855774095059959844) (lf 59930162520101) (lf 59930162520101)) (lf 3391829)) (node (node (lf 12013887651) (lf 12482723892) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 134703329247300) (lf 14027399365) (lf 14027399365)) (lf 129757540335786) (lf 83572212285464))) (node (node (node (lf 1220741) (lf 864774695634255896) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 15033172022) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 7453160227091591118868) (lf 6107586627) (lf 6107586627)) (lf 69826438225983)) (node (node (lf 14026940557) (lf 954865381221548072) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 9150566950839874437184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244874) (lf 7453232285785140805654) (lf 122060489244874) (lf 122060489244874)) (lf 3326257)) (node (node (lf 221205) (lf 8043618180232095678508) (lf 221205) (lf 221205)) (node (lf 55531042021381) (lf 14630551642) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 8560145025396877279270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277151)) (node (node (lf 94569074278532) (lf 954875276826345524) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 134705744511064) (lf 44535388921925) (lf 44535388921925)) (lf 131407076245678) (lf 136348770959412))) (node (node (node (lf 109961364504708) (lf 109961363914776) (lf 109961364504708) (lf 109961364504708)) (node (lf 16040583343) (lf 8265006138411358617658) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 7010501419716539875348) (lf 51133264076821) (lf 51133264076821)) (lf 3547567)) (node (node (lf 12013756563) (lf 1008918473160097832) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 954873078876897352) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 828755800259641370) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965060) (lf 126452293746788) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394310) (lf 7453340386469849055280) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162479)) (node (node (lf 15436464295) (lf 119855223881780) (lf 15436464295) (lf 15436464295)) (node (lf 1062962225558880396) (lf 8191020978444014092300) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023635) (lf 12885426187))) (node (node (node (lf 112711552835717) (lf 1116976278525476888) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 981886981804605498) (lf 1466419) (lf 1466419)) (node (lf 16577519767) (lf 7305703368091958116372) (lf 16577519767) (lf 16577519767)) (lf 3326231)) (node (node (lf 116558232961156) (lf 1035951066443415592) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592305) (lf 1008918473428697164) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 8560199061995336056858) (lf 6510338129) (lf 6510338129)) (lf 3227975)) (node (node (lf 794689) (lf 102258474139700) (lf 794689) (lf 794689)) (node (lf 57729259987013) (lf 134700107235348) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 999913478834339920) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)) (node (node (lf 11611234467) (lf 954865381221548086) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 7674539165976971395084) (lf 16040730831) (lf 16040730831)) (lf 8523800679) (lf 123154631262304))))) (node (node (node (node (node (lf 155653) (lf 15435874311) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 12482723894) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 828753600296828940) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 253969) (lf 94561624227880) (lf 253969) (lf 253969)) (node (lf 3691405347) (lf 1008908579568877626) (lf 3691405347) (lf 3691405347)) (node (lf 135254830006422) (lf 936849887495585812) (lf 135254830006422) (lf 135254830006422)) (lf 3522845)) (node (node (lf 10256632915856673923078) (lf 8456536104) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 141300197744817) (lf 112158642569292) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101313232) (lf 828759099465662500) (lf 15101313232) (lf 15101313232)) (lf 3162443)) (node (node (lf 2885984291) (lf 123151745204276) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1103509462390210586) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249672) (lf 7674728344649111994430) (lf 15638249672) (lf 15638249672)) (lf 3473789))) (node (node (node (lf 1335443) (lf 864774695634239512) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 112158642372662) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 882782498684698636) (lf 123709085556881) (lf 123709085556881)) (lf 1007725)) (node (node (lf 1695919) (lf 123151745187880) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 9150503900445091135552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 8560199058696801173524) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 3959676955) (lf 864785690750533676) (lf 3959676955) (lf 3959676955)) (node (lf 15235326147) (lf 1035944469373681748) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 7453277330577507614758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211609)) (node (node (lf 55528088969251) (lf 981890277923356724) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 134705745166440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315497005) (lf 327691))) (node (node (node (lf 13221601413) (lf 7527109335172172431384) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 136347495727158) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 6272586620770541846548) (lf 14295916691) (lf 14295916691)) (lf 17249018081)) (node (node (lf 1543675923) (lf 900825483422728232) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 1035933474257403968) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321755) (lf 1044936278686892054) (lf 6510321755) (lf 6510321755)) (lf 3506485)) (node (node (lf 172045) (lf 105564659515436) (lf 172045) (lf 172045)) (node (lf 117111478853827) (lf 1117012562812010586) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643239) (lf 8781559997477323096102) (lf 128108608643239) (lf 128108608643239)) (lf 3391845)) (node (node (lf 30239321546787) (lf 1117004865827602484) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114897932) (lf 6051198665889813790732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1007715) (lf 116557561364534))) (node (node (node (lf 221195) (lf 8043735262827291246616) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 109963645616186) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400518164) (lf 7231871355800711905300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162383)) (node (node (lf 3556941843) (lf 1008922871206674472) (lf 3556941843) (lf 3556941843)) (node (lf 96114251527134608588390430) (lf 1035937872303915080) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 855785094605422618) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3375425)) (node (node (lf 14966579355) (lf 123156845821996) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 16644030584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1044939579503476798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 57727649128485) (lf 123153758814260) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 7453160222693544607756) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450) (lf 954875280517398604)))) (node (node (node (node (lf 548875) (lf 774702701744554008) (lf 548875) (lf 548875)) (node (lf 59926403964965) (lf 954868679756480566) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 7453250294686092181516) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264583256)) (node (node (lf 385055) (lf 954857684640038952) (lf 385055) (lf 385055)) (node (lf 102266595197074) (lf 136351925076026) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287332377) (lf 7453340371076686266388) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 86871620378770) (lf 1032232) (lf 86871620378770) (lf 86871620378770)) (node (lf 1153027620231151800) (lf 13691240524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 855785095276511268) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 11208532131) (lf 8456159284) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 1103509463061299236) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960227) (lf 936853182003937342) (lf 16040960227) (lf 16040960227)) (lf 3383707))) (node (node (node (lf 1089541) (lf 981868287690702872) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 14227767350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 7674755338759085572108) (lf 941365585509941392) (lf 941365585509941392)) (lf 2105589)) (node (node (lf 3288473613) (lf 102258474139688) (lf 3288473613) (lf 3288473613)) (node (lf 16644513944) (lf 954868680830386240) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357961242) (lf 8781587009179482718228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457325)) (node (node (lf 120407194820755) (lf 1008900880973873196) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613893) (lf 1035944470984310868) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 909828290939273254) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359067)) (node (node (lf 55528894308389) (lf 12885426228) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 1103509465208782916) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 3624304651))) (node (node (node (lf 188423) (lf 837753102030815256) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 16643981366) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7305604288900155785236) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 10134659219) (lf 1035933474257109032) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321749) (lf 6493992588950267789338) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 253979) (lf 8265060173910305767468) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 123153758847072) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288199) (lf 936849888971980842) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 88859811084653856798556166) (lf 116554944118836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 828743704692031500) (lf 130305886871693) (lf 130305886871693)) (lf 679987) (lf 9328951350))) (node (node (node (lf 1269899) (lf 954846692342661144) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 918836587021303866) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154714382484) (lf 747678907909849108) (lf 134154714382484) (lf 134154714382484)) (lf 3293455)) (node (node (lf 46732801155093) (lf 116556688949288) (lf 46732801155093) (lf 46732801155093)) (node (lf 864796144299262110) (lf 136352864600136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 7453340374375221149722) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 253977) (lf 1116987273641754668) (lf 253977) (lf 253977)) (node (lf 127007486189767) (lf 1103472078054785036) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 909835988728627270) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 90067113590792198824411146) (lf 15435874356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (lf 958517) (lf 1008922874092453972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702702281457688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 12885426230) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 936849886958714892) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 141303956185273)) (node (node (lf 1302673) (lf 11543085096) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 8043681241621995257920) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 7453367392674450538516) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 5972893719) (lf 954857684640104492) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 119860995244116) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 101166076330020) (lf 1859779) (lf 1859779)) (lf 3293521)) (node (node (lf 11476983971) (lf 981886979388424244) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1103509463195516966) (lf 14027399367) (lf 14027399367)) (lf 130857723248842) (lf 3506559))) (node (node (node (lf 4630683653) (lf 1116976278525083672) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 1117012562409111606) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 936825694213242892) (lf 1728595) (lf 1728595)) (lf 2007229)) (node (node (lf 5436219409) (lf 442408) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 8265123235300205346880) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 693636811892932630) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 981871590588432522) (lf 1116987273641377836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 1008926170010091610) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1044936279760633894) (lf 57731273252903) (lf 57731273252903)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 1008916274136809524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 1103503968455868496) (lf 14698537163) (lf 14698537163)) (lf 13503584176538181550126) (lf 123154631229492))) (node (node (node (lf 13490135173) (lf 9150449835259330035736) (lf 13490135173) (lf 13490135173)) (node (lf 16040452267) (lf 7527136375461634375738) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 6272631656766815633428) (lf 51132995625029) (lf 51132995625029)) (lf 3318163)) (node (node (lf 10403111059) (lf 13422362664) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 8043699260418551283784) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 7453232287984164061210) (lf 761941) (lf 761941)) (lf 3391803)) (node (node (lf 2080595991) (lf 8043735273822407524396) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 15033417824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941383) (lf 909828291610361904) (lf 135805726941383) (lf 135805726941383)) (lf 3506535)) (node (node (lf 11678310562) (lf 1008926169741606964) (lf 11678310562) (lf 11678310562)) (node (lf 1062963875027697860) (lf 7453151215494289850380) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007251) (lf 12483387450))) (node (node (node (lf 5167751181) (lf 9150593950447406153752) (lf 5167751181) (lf 5167751181)) (node (lf 97318457409680) (lf 116560715481146) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577716423) (lf 765693306419363860) (lf 16577716423) (lf 16577716423)) (lf 3227927)) (node (node (lf 83572884127876) (lf 14630469672) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565935485086) (lf 116561923440716) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 891797394520850458) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 794649) (lf 136350985551916) (lf 794649) (lf 794649)) (node (lf 1646665) (lf 1103478675661520916) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 936859785516154954) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 102816082665643) (lf 136347898544180) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 7231817308207136849932) (lf 14027448523) (lf 14027448523)) (lf 8523817079) (lf 1008926172627337306)))) (node (node (node (node (lf 1597573) (lf 774702705502683160) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 109959619084342) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 7674701295563557027852) (lf 123709085573325) (lf 123709085573325)) (lf 1153058410180968632)) (node (node (lf 1433739) (lf 105557411659816) (lf 1433739) (lf 1433739)) (node (lf 11437260579116744491030) (lf 8043699256020504772672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210304249880) (lf 891794095985967124) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3457321)) (node (node (lf 12416393367) (lf 11543150636) (lf 12416393367) (lf 12416393367)) (node (lf 6644359235) (lf 8486511196778003169364) (lf 6644359235) (lf 6644359235)) (node (lf 59930430971973) (lf 8560226089090658467876) (lf 59930430971973) (lf 59930430971973)) (lf 3424597)) (node (node (lf 15235113123) (lf 102263037575220) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 134703463465030) (lf 15638012101) (lf 15638012101)) (lf 130857051963562) (lf 864774700667502616))) (node (node (node (lf 1351813) (lf 83569595039768) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 1117015860944044086) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 7674521155976508391444) (lf 6107586579) (lf 6107586579)) (lf 14093884496544902529118)) (node (node (lf 1450129) (lf 981886979388424232) (lf 1450129) (lf 1450129)) (node (lf 103916399648923) (lf 981890280339488832) (lf 103916399648923) (lf 103916399648923)) (node (lf 122060489244826) (lf 7453250300183650320406) (lf 122060489244826) (lf 122060489244826)) (lf 3375413)) (node (node (lf 221197) (lf 102266124582956) (lf 221197) (lf 221197)) (node (lf 97926090784102505085681668) (lf 119855223963738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 882796792335859750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 11074289796) (lf 981896874993221684) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921869) (lf 1103509466953613406) (lf 44535388921869) (lf 44535388921869)) (lf 1007735) (lf 8456142859))) (node (node (node (lf 13422952580) (lf 918817893578801176) (lf 13422952580) (lf 13422952580)) (node (lf 1450033) (lf 864793389747929146) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7231862348601457147924) (lf 48933972254741) (lf 48933972254741)) (lf 3383707)) (node (node (lf 14161240211) (lf 112156897542184) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 116561655005256) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 7453250302382673575962) (lf 69825364451407) (lf 69825364451407)) (lf 3211583)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 16643981412) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 891817192172601406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244399)) (node (node (lf 126455515504802) (lf 123152013983796) (lf 126455515504802) (lf 126455515504802)) (node (lf 1062963875027648652) (lf 8559955859918876213260) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023603) (lf 105561572507659))) (node (node (node (lf 774698310208405636) (lf 83571340247064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1008908577824047162) (lf 3691421747) (lf 3691421747)) (node (lf 135254830104774) (lf 7453277320681902964756) (lf 135254830104774) (lf 135254830104774)) (lf 3195163)) (node (node (lf 116558434312324) (lf 15033172008) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028272) (lf 123158993305676) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288977) (lf 8781559990880253329434) (lf 6510288977) (lf 6510288977)) (lf 3260743)) (node (node (lf 6510092313) (lf 105557411676212) (lf 6510092313) (lf 6510092313)) (node (lf 48933703852103) (lf 1103509461987557396) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 1044949475108126800) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375485)) (node (node (lf 12550774955) (lf 981886979388424246) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 693631314334793740) (lf 13893198023) (lf 13893198023)) (lf 8523800631) (lf 15033171979))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1116994970222805046) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 7453232280287582666764) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 385041) (lf 864785690750451752) (lf 385041) (lf 385041)) (node (lf 3691405331) (lf 12483067962) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568218308758) (lf 101165002588180) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178785)) (node (node (lf 10256632915856606773254) (lf 15435874344) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115557171377) (lf 126457528238156) (lf 106115557171377) (lf 106115557171377)) (node (lf 17181712606) (lf 7231916400593078714404) (lf 17181712606) (lf 17181712606)) (lf 3195211)) (node (node (lf 2886000675) (lf 6711328820) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 134702523777060) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 882809986475393086) (lf 136355080093896) (lf 136355080093896)) (lf 3506557))) (node (node (node (lf 1597587) (lf 900803493190074392) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 981901273039798326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 7453376395475658784780) (lf 123709085524113) (lf 123709085524113)) (lf 958573)) (node (node (lf 927837191354318986) (lf 426024) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136902151184537) (lf 918839885556187200) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 8781559987581718446100) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 3959644179) (lf 918828887084285996) (lf 3959644179) (lf 3959644179)) (node (lf 13624729795) (lf 14227898452) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 855785095410728998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993)) (node (node (lf 29140078370853) (lf 1008911876090232884) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 134702925807678) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941709) (lf 1138728))) (node (node (node (lf 11074183301) (lf 7822257240352062128152) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 8456536118) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 828747003763834900) (lf 1794259) (lf 1794259)) (lf 17249018049)) (node (node (lf 1812111379) (lf 918839882200645672) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 12885721152) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241869909) (lf 7453340372176197894166) (lf 6241869909) (lf 6241869909)) (lf 3522869)) (node (node (lf 761877) (lf 9150449846254446313516) (lf 761877) (lf 761877)) (node (lf 117111747289283) (lf 1035951066443448416) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 828759099868315690) (lf 135805726957799) (lf 135805726957799)) (lf 3424613)) (node (node (lf 56627600613411) (lf 112158642372660) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (lf 1007667) (lf 119852807667719))) (node (node (node (lf 352267) (lf 954846690597830680) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 8265060181606887161914) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154714497220) (lf 7305658332095684329492) (lf 134154714497220) (lf 134154714497220)) (lf 3211535)) (node (node (lf 5704425491) (lf 116554944118824) (lf 5704425491) (lf 5704425491)) (node (lf 96114251522628260181950494) (lf 13422592072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 909828290133966874) (lf 15101321435) (lf 15101321435)) (lf 3408193)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 666609718516678668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 909834889216999492) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 10920940892388331929636) (lf 819252) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 675616915825278988) (lf 7449747535) (lf 7449747535)) (lf 991349) (lf 981896878281670732)))) (node (node (node (node (lf 286739) (lf 83566373699608) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 981890277923356726) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502292552) (lf 828759097855049740) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1693419988130267224)) (node (node (lf 647215) (lf 1008900880973791272) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 12483280954) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 855765298966937620) (lf 66526426865737) (lf 66526426865737)) (lf 3227941)) (node (node (lf 1253401) (lf 94561624293420) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 1117004866230616140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892579) (lf 882806693040783396) (lf 1892579) (lf 1892579)) (lf 3211601)) (node (node (lf 11476967587) (lf 864793387331960884) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1044925281758674980) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040878251) (lf 936856480538820676) (lf 16040878251) (lf 16040878251)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 1008889885857579032) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1117009263874179126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 909804096448970764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105581)) (node (node (lf 5435957261) (lf 116553870131240) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261784) (lf 116561118134336) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357895706) (lf 8781695095570539806740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506477)) (node (node (lf 120409073901723) (lf 94564711317548) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042021443) (lf 136353669906516) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 936849888703545382) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 55528088969221) (lf 1116998268757737524) (lf 55528088969221) (lf 55528088969221)) (node (lf 120410282221763) (lf 134703462678598) (lf 120410282221763) (lf 120410282221763)) (lf 69826438291535) (lf 116557561364532))) (node (node (node (lf 319495) (lf 7527136356769936703512) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 1032246) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7453178241490100633620) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 7453223280784909303834) (lf 6510321741) (lf 6510321741)) (lf 3473719)) (node (node (lf 253975) (lf 918828888695078956) (lf 253975) (lf 253975)) (node (lf 117111747289221) (lf 126458870415456) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288167) (lf 101166478983210) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)) (node (node (lf 88859811120685952419553286) (lf 14227767348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 7010429357724455305228) (lf 130306155323589) (lf 130306155323589)) (lf 111830139851395718072385586) (lf 1138742))) (node (node (node (lf 1400971) (lf 981868288362102808) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 8043735281518988918842) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 6494019607249497178132) (lf 14967005383) (lf 14967005383)) (lf 3326223)) (node (node (lf 5704687637) (lf 1008926169741606952) (lf 5704687637) (lf 5704687637)) (node (lf 105565935583406) (lf 13422805064) (lf 105565935583406) (lf 105565935583406)) (node (lf 14967070927) (lf 855768597501820954) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 532511) (lf 94566456524844) (lf 532511) (lf 532511)) (node (lf 15503794375) (lf 134699570364428) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 936857586492899398) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 10994466657705893576714) (lf 126452293746740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 6493947545257412608012) (lf 6375989319) (lf 6375989319)) (lf 2040053) (lf 116557561495636)))) (node (node (node (node (lf 1138821) (lf 7084324427007554584600) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 1116998268757737526) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 101164465717260) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1153058410315284712)) (node (node (lf 1433745) (lf 1116987273641295912) (lf 1433745) (lf 1433745)) (node (lf 34638307680279) (lf 900825485301841984) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287234073) (lf 7674728321559367811092) (lf 53332287234073) (lf 53332287234073)) (lf 3260711)) (node (node (lf 5972893717) (lf 1008900880973856812) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1044936279626416164) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 12013854883) (lf 1008908577555300404) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 134701986283568) (lf 15638012103) (lf 15638012103)) (lf 130857723248810) (lf 3539327))) (node (node (node (lf 4630814725) (lf 83571339853848) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 119855223881782) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 5682272796012252938260) (lf 6107603027) (lf 6107603027)) (lf 1941693)) (node (node (lf 1187981) (lf 136347495350312) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909034) (lf 981890278594658368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 828752501456273430) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 981886983952621706) (lf 94566456148012) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530236715013) (lf 123159932829786) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029808365607) (lf 1071957877524906022) (lf 61029808365607) (lf 61029808365607)) (lf 3162463)) (node (node (lf 94569074278532) (lf 13422362676) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1103509466014089296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911055) (lf 425991))) (node (node (node (lf 13490135185) (lf 864774699795087384) (lf 13490135185) (lf 13490135185)) (node (lf 12819226791) (lf 7822284280641524072506) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 6493992585651732906004) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 12013723795) (lf 954875276826345512) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 918844281857867848) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 747682206444732442) (lf 761933) (lf 761933)) (lf 3440955)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 1117015861346893920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 936849889374634032) (lf 131407143297191) (lf 131407143297191)) (lf 3539303)) (node (node (lf 126455515504802) (lf 14630469684) (lf 126455515504802) (lf 126455515504802)) (node (lf 936861435992506508) (lf 7674512144379207122956) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007219) (lf 954868679756480519))) (node (node (node (lf 81000834017446539126980612) (lf 1008889887871205400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 954865384040333370) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966907031) (lf 828759098391920660) (lf 14966907031) (lf 14966907031)) (lf 3277079)) (node (node (lf 116558434312338) (lf 119855223881768) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015844126878) (lf 981896875664425036) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 7674755346455666966554) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 532497) (lf 11543756844) (lf 532497) (lf 532497)) (node (lf 44535120453701) (lf 134702523645972) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738601) (lf 1044946176573243466) (lf 66527500738601) (lf 66527500738601)) (lf 3539321)) (node (node (lf 11745468587) (lf 864793387331960886) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 7305604284502109274124) (lf 14027448519) (lf 14027448519)) (lf 8121147495) (lf 14630871130)))) (node (node (node (node (lf 1204363) (lf 94568200896536) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 981896874993221686) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 855760900920426508) (lf 123709085573321) (lf 123709085573321)) (lf 1040507)) (node (node (lf 1695883) (lf 112155286732840) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 8265060184905422045248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987481624) (lf 7674755343157132083220) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3522857)) (node (node (lf 12416393365) (lf 1116987273641361452) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 123159530176596) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 828755801064947750) (lf 59930430971941) (lf 59930430971941)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 900825483422728244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 134703731900490) (lf 15638077641) (lf 15638077641)) (lf 1941613) (lf 954846693215076376))) (node (node (node (lf 1613957) (lf 10200989720) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 123153758814262) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 675621313871790100) (lf 1745107) (lf 1745107)) (lf 14093884496544902529086)) (node (node (lf 1712273) (lf 102261292744744) (lf 1712273) (lf 1712273)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060489179290) (lf 7453277321781414592534) (lf 122060489179290) (lf 122060489179290)) (lf 3391797)) (node (node (lf 761883) (lf 9150422824656682041388) (lf 761883) (lf 761883)) (node (lf 97926681079912863791333380) (lf 126458467762266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 7453376409769309945894) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342687)) (node (node (lf 94569074278532) (lf 1008918473160097844) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1103512766159634536) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 109960491499574))) (node (node (node (lf 13423018116) (lf 112160387203096) (lf 13423018116) (lf 13423018116)) (node (lf 35737416622121) (lf 105565599039546) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 7674584206371291693076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1035940071326973992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 119860189937736) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 765696604954247194) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244351)) (node (node (lf 6375858207) (lf 954857687458938924) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 1032292) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 909831590682116158) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260783)) (node (node (lf 26940786663461) (lf 1035951066443415604) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 8781316788803793485836) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 918844280247222279))) (node (node (node (lf 918813498284261508) (lf 126454038577176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 8486511182484352008250) (lf 3959857203) (lf 3959857203)) (node (lf 122059885166742) (lf 7674638249566820237332) (lf 122059885166742) (lf 122059885166742)) (lf 3326235)) (node (node (lf 1237015) (lf 126450683117608) (lf 1237015) (lf 1237015)) (node (lf 106115691421873) (lf 9150593979034708475980) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 828753601907441700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 10625756967207314849808) (lf 112155286749236) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729796874311) (lf 1103472078725873686) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1071971072872398928) (lf 136904835915977) (lf 136904835915977)) (lf 3391869)) (node (node (lf 12550791339) (lf 1008908577555300406) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 828752500785184780) (lf 14966972619) (lf 14966972619)) (lf 7986798647) (lf 819207))))) (node (node (node (node (node (lf 155659) (lf 16643981323) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 102263037575222) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 747674509863337996) (lf 1712209) (lf 1712209)) (lf 13872496543863466164312)) (node (node (lf 385035) (lf 900814488306286632) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 102263037919290) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1044936278552674324) (lf 53332287332425) (lf 53332287332425)) (lf 3244321)) (node (node (lf 10268893331) (lf 126452293746728) (lf 10268893331) (lf 10268893331)) (node (lf 869299194305118384) (lf 1035940072937799756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17181712592) (lf 7305703376888051138596) (lf 17181712592) (lf 17181712592)) (lf 3342667)) (node (node (lf 3422871587) (lf 442420) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1103496268921569316) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 7674737351848366751806) (lf 136355080093896) (lf 136355080093896)) (lf 3539325))) (node (node (node (lf 1597603) (lf 918817891967991832) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1008922871206674486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 7674737324360576057356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 893021)) (node (node (lf 1187857) (lf 136347495333928) (lf 1187857) (lf 1187857)) (node (lf 12886417560) (lf 8043735284817523802176) (lf 12886417560) (lf 12886417560)) (node (lf 50033349713947) (lf 936830092259754004) (lf 50033349713947) (lf 50033349713947)) (lf 3326251)) (node (node (lf 6107389979) (lf 954857684640120876) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 116556689080404) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 882806693175001126) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3277145)) (node (node (lf 55528357437477) (lf 105559827677236) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500821782538) (lf 1103509464806129726) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1941677) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 8043618169236979400728) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 15435874358) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 7010456383720266088468) (lf 1728707) (lf 1728707)) (lf 17248821441)) (node (node (lf 5570207763) (lf 954868679756480552) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844221082) (lf 1116998268758032448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869901) (lf 882787996242837526) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 1279072873453092876) (lf 109962706092076) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747322053) (lf 15033204832) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777095) (lf 7453277332776530870314) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 56628540153895) (lf 981901273039798324) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 119856096297014))) (node (node (node (lf 614411) (lf 116558433779736) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 918836585276473402) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497172) (lf 7453232284685629177876) (lf 134154714497172) (lf 134154714497172)) (lf 3244303)) (node (node (lf 3556974613) (lf 1035944469373550632) (lf 3556974613) (lf 3556974613)) (node (lf 106115691405487) (lf 1117002666804543560) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 936849887898239002) (lf 123710025195679) (lf 123710025195679)) (lf 3440961)) (node (node (lf 14966579351) (lf 1008900882987483180) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1103463281961631756) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 936856486981271620) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 1333122667058085924) (lf 136347495727156) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5302214727) (lf 6051225687487578062860) (lf 5302214727) (lf 5302214727)) (lf 958565) (lf 112159514984524)))) (node (node (node (node (lf 548883) (lf 83569594925080) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1008911876090232886) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 7453277316283856453644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303956299961)) (node (node (lf 81605370723245044590002182) (lf 94564711235624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 1116994970625966138) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972287513) (lf 8191210134026410508308) (lf 48933972287513) (lf 48933972287513)) (lf 3162407)) (node (node (lf 1677910037) (lf 864785690750517292) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231119024) (lf 8265123246295321624660) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 909828290805055524) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 12013838499) (lf 918836583665713204) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 134702523793446) (lf 13490512069) (lf 13490512069)) (node (lf 16040681643) (lf 8191291228506517274698) (lf 16040681643) (lf 16040681643)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 83569595023384) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 116556688949302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 8560199054298754662412) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105533)) (node (node (lf 401425) (lf 119852807667752) (lf 401425) (lf 401425)) (node (lf 136352328261784) (lf 9150539929242110165056) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584816600607743361050) (lf 828747003898052630) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178801)) (node (node (lf 120409073868947) (lf 1035922479140749356) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 14228111444) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 101166210547750) (lf 61029942616135) (lf 61029942616135)) (lf 3440987)) (node (node (lf 55528894341157) (lf 105561572507700) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1103509465343000646) (lf 13758980291) (lf 13758980291)) (lf 69826438291503) (lf 123151745187847))) (node (node (node (lf 581639) (lf 7822284261949826400280) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 136347898544182) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 7674539170375017906196) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 12013707411) (lf 1008916274136809512) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 12885934144) (lf 12953559227) (lf 12953559227)) (node (lf 794717) (lf 738675007189975066) (lf 794717) (lf 794717)) (lf 3522871)) (node (node (lf 516127) (lf 112161729380396) (lf 516127) (lf 516127)) (node (lf 954875284611965122) (lf 1035951068054077536) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608413863) (lf 7453340383171314171946) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 88859811120685952352403462) (lf 1117009263874179124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (lf 2023669) (lf 9329164342))) (node (node (node (lf 1663115) (lf 1008889886126374936) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 8265096210403906191418) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 7010528441314304147476) (lf 14967005335) (lf 14967005335)) (lf 3162391)) (node (node (lf 117108257235091) (lf 119853479051304) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565935583390) (lf 8265096220299510841420) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070879) (lf 7453367395972985421850) (lf 14967070879) (lf 14967070879)) (lf 3178821)) (node (node (lf 204817) (lf 126455380754476) (lf 204817) (lf 204817)) (node (lf 15503777987) (lf 1103509461450686476) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 108863999901766) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 10994520702001000833034) (lf 16643981364) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 828747003226963980) (lf 7449731143) (lf 7449731143)) (lf 2007253) (lf 1117009265149542484)))) (node (node (node (node (lf 1204357) (lf 7822194189957278826520) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 105561572507702) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 7231979437793722482700) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1153058410315284664)) (node (node (lf 1695889) (lf 94566456066088) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 109964048269376) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 882786896731209748) (lf 66526963769369) (lf 66526963769369)) (lf 3309863)) (node (node (lf 10268893333) (lf 94564711301164) (lf 10268893333) (lf 10268893333)) (node (lf 5033730115) (lf 981901275455766612) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 7453340379872779288612) (lf 59930162520133) (lf 59930162520133)) (lf 3375445)) (node (node (lf 15235080355) (lf 102261292744756) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 134702926594110) (lf 128107132035269) (lf 128107132035269)) (lf 130857723052202) (lf 83572212269080))) (node (node (node (lf 1155205) (lf 837753097467379736) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 123152013983798) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 7305586274501646270484) (lf 5704933395) (lf 5704933395)) (lf 140753864851644)) (node (node (lf 11879456909) (lf 8456159272) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 119859653066816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 828753600967917590) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 8043618172539877081226) (lf 7822257251347178405932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 9150593986731289870426) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 7453340380972290916390) (lf 61029808136231) (lf 61029808136231)) (lf 3211615)) (node (node (lf 11544076450) (lf 1117002666804314164) (lf 11544076450) (lf 11544076450)) (node (lf 1679437) (lf 134705073340504) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 425995))) (node (node (node (lf 10201727108) (lf 8265042148516679974936) (lf 10201727108) (lf 10201727108)) (node (lf 16040452263) (lf 8043645209526441345082) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 828752501322055700) (lf 51133264076869) (lf 51133264076869)) (lf 3449251)) (node (node (lf 14161207443) (lf 981896874993221672) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 112163608428616) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 6494019610548032061466) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 6375596059) (lf 954857685714108460) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 15435874404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 101166881636400) (lf 135805189808295) (lf 135805189808295)) (lf 3309929)) (node (node (lf 15436406946) (lf 1117012562409111604) (lf 15436406946) (lf 15436406946)) (node (lf 1062963875027697804) (lf 666609716570521612) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023651) (lf 954868679756480523))) (node (node (node (lf 112711552868493) (lf 10201366552) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 119859250413626) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577716375) (lf 7231916391796985692180) (lf 16577716375) (lf 16577716375)) (lf 3293463)) (node (node (lf 954846693886673028) (lf 123152013983784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 9150566957436944203852) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 909811793030365210) (lf 6510338137) (lf 6510338137)) (lf 3211591)) (node (node (lf 794641) (lf 1116987274044571692) (lf 794641) (lf 794641)) (node (lf 48933166964805) (lf 1103489670777962516) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 114361558040656) (lf 57731139051561) (lf 57731139051561)) (lf 3187075)) (node (node (lf 102815948431523) (lf 918836583665713206) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 7453178237092054122508) (lf 14966989007) (lf 14966989007)) (lf 8121147447) (lf 119856096591962)))) (node (node (node (node (lf 1335435) (lf 9150359763266782461976) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 112156897542198) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 7453367388276404027404) (lf 123709085556937) (lf 123709085556937)) (lf 1007707)) (node (node (lf 1433759) (lf 116553870114856) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 918839883811356736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987383320) (lf 909808494495481876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162411)) (node (node (lf 101165338640532) (lf 94566456131628) (lf 101165338640532) (lf 101165338640532)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 7453250308979743342630) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 1351717) (lf 918839882200645684) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 134704134553680) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315693645) (lf 1008889885857349639))) (node (node (node (lf 10000375941) (lf 83571339870232) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 126450683117622) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 6051225691885624573972) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 12482723880) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 9150593972437638709312) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 909828289865531414) (lf 120410617757850) (lf 120410617757850)) (lf 3424565)) (node (node (lf 1812111373) (lf 837764097147093036) (lf 1812111373) (lf 1812111373)) (node (lf 97926681115941660810297348) (lf 136354072559706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777123) (lf 7674755353052736733222) (lf 131407277777123) (lf 131407277777123)) (lf 3408225)) (node (node (lf 11544076420) (lf 112156897542196) (lf 11544076420) (lf 11544076420)) (node (lf 59928551710733) (lf 5534689831825006821388) (lf 59928551710733) (lf 59928551710733)) (lf 974931) (lf 112159514787894))) (node (node (node (lf 13423018128) (lf 9150503878454858579992) (lf 13423018128) (lf 13423018128)) (node (lf 35737416605737) (lf 9150449853951027707962) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 738671708655091732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149)) (node (node (lf 1220629) (lf 13690830888) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 123158724870216) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664121374) (lf 7453277323980437848090) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277119)) (node (node (lf 10671579287) (lf 119858310889516) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 136354877866086) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 936853188446388286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3285391)) (node (node (lf 57727112241189) (lf 15033172020) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 5682272791614206427148) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 954873077803057159))) (node (node (node (lf 7527046280383705464964) (lf 136349643374616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (node (lf 135254830104726) (lf 792714904183635988) (lf 135254830104726) (lf 135254830104726)) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 819240) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389105) (lf 1008918475173527628) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 7453232293481722200100) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)) (node (node (lf 1335331) (lf 116553870131252) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 134700241453078) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 127555697705048) (lf 136355080093896) (lf 136355080093896)) (lf 3416479)) (node (node (lf 12550758563) (lf 102261292744758) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 7453223273088327909388) (lf 16040714443) (lf 16040714443)) (lf 16712130791) (lf 819211))))))
set_option maxRecDepth 524288 in
private def p27676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9040aa82b31c6a0b94187c6930ed61b72183c30f0c5e0c1a383c6e10e0d37f601d8dfc9ddf00e47774f138186043c07f4f11845a3c3e05b82749e1b0e4c2404f0b849209ca784c11709013c1e08484809e0b0db42404669811e19a43af873909b939fe73f81f09b6f00f46db4f038076016a780c4010ac53bfe334808e9dfb046c73e4efb871e11ea77cc0bb00323bde1ca805a9deb02fc1fa80a49de702fc1fb80a49cd339a403a4ef1880611ea777c11700ad3bb612682749dd7019435b4ee9876e10aa343c68702f93b9e18c83a89dcb08ec71a4ee3817e3b7a770c6f70e0b1de43824edf80da091c0524edd84960bd276dc0b71db309240524ed7812e028c1394ed5852e1ada769c4f309c13b4604b82748cdb19b404744e38c72138a767c0cb01f13b36049809f04e53b2e27c8eb6853339941b3429585320a546d746638cc6023a0dfc1bf03951da63bf87690b993b2615982e09d8f0be41344ec589f2105236fc75f0dbd3b0e049809f04e93b0618a83e11c8b004c0478e450c951a9639d86a48de71dac3794ebf831a08aa75ec0cb1d051bfe37086fe9d770bfc13a4e699cd2023a75cc665011d371e0478dc7081d3ade04784151b8f371c3314eb5819203fa0f5c2b303d53ace03281ea9d2b179474a4eb185b20bea757c78d0da71dfc36946879cae1a1a756c0a704e93aae124827484cf080c1334ea980d202dc10e8e6e8cab195438a4ea789e210042404ea5843a09ca751c24903a53a863048e9f8c521dbc3bf877c9d3b1b0434dc7650d353a6e0498e589d330db42424e97849238b274ac5f30c113a4e0f68e3f9c7e1a8a396c77f0e593a462fb8609053a078417d4e1989ae11fa3b8c7730ee119ae335808e8e331dfc38c4df38bd609f4147469f8d3e37cc13146d185f638643684e8f84fa0a32746c5671b553a2e14082dd056d1e263c587891c413a261fc80a49d0f058417a4e85816a399a73cc5eb1cf13a0e0b2810a9cf309f473c4e8183da39fe0478e450d4139f605a80569cf71dac34941018096040235bc04b0d6d39e61468e11056d39de3c586d09ceb17ac1468e1f0c1139ce3508e5b04c9197e3bc865e9c5338cc1324daf8b9a18a46d787668c7f38a431f4e718bca38a4710465b8cb61e2470a4e6f808201ea730c065009a061473081ed0d2239b63bc86a09cd701347304e698cc61ddc32e4e6780d200dc03d4e658dfe195604786550cd9199e333808e8df31dac37c46978d2e1cec37e4e638ca60992730c1850395397e18c83689cbb00ec6e64e5b8ef21ac272cc03900ad395672a808e9ca7394c0474e578ed619ca72ac6730ed6199a729c6691bce03fa728c3930ab11ade04786670c9f193c33981048ca7194c35b41b9831606e2727c7770cdd39360d5891a9c87012c7214e4b821a015a724c25503a5391e08d84808deb1ddc37a467b811e19ec722c7790cc904d603581349c870324720c08f0cce38fe3278673020138f608e80568ceb19d43af86949c770e4c23d4e398ca61a5a71bc03700ad06fe34b808f0ca619aa0dbc1b7003206fa71ac185039138ce04786af0eee198a718c09505e938be12a8e2d8316074a6ddc03d1b7538ae31e8e298f12196c3bdc77b0c5104de03581369b3f0d6c24042ef8be6367a176c2ef013e0bb2367c5ef068e119232cc6590d9d384670886d09c4f17bc30b4e25832a065c2f14e238bda15f430a4e218be63852704ce090da1387e3b786bd8efe1af232bc7710cae1b9c17d4e1d84b60bea70dcddb0051386632d86e2837301040dc4e178bf618fa363c78b0d8d385630e863e9c271e24708c78b0d75377614786bf8c52377435f460b8bca182a707c27b038e0a7238dc7730e35383606c85e29c171cc43a086d68e571e2c3954e098f161db2703c6570d960a7a33fc67f1c0b1dcc35f443184a20802213c427012e10c2701c5fb05b60a72700c18f031a0b2a6ffc47508da03726fec0bb00ad37ee06780f29b870c946e14df9819603ca6fbcb011612159c582461b8c86186a6fac0f3004606ea347c2650d1e37ce3bb86ae9be30b441654def8126025c2784ded8c0218626f5c2d30c6d0016301837080030014001800107c20dec1b081011bd31bec6f3c75f0ce937961b8854b8a82152c2f14de3813a00a26f0c5e70a56377e31487451bbb1dcc3c04ddb831e06442f1447d8c0611f41fd83709bb3180430a4dd792e60b445454dd5880a02926e9c5d70bba11fa6e8c6450c35373e2ff86188e6b1ddc39a4945928a0b4452f4dcd873a016a6e5c0bb00b537261cd805a9b8f1ddc3854dc5849a16e26e1c06f07f60ed2241c4830bb211f227fc4ff0c6d37061fb842f012613c26dfc47f08fa180c6df4db580de0c7c6da4dbf87ea0e2c6dec31d06e136ce1fa8db29b7702f41cc805a9b730fd41c983709b6f02f41cc80589b6b0f141f983b49b670e4c2174db18c520bec3be877f0dc911be237811e9b5f1e2c3bd4dad832608026d5c5e50c1214946d4c76f0e871dfc3a14da78c521aac3b287829b4b174c6d1c5a90c6d109626184aa883b107421280a49b4317942f9861d0abe158c2b285ab1b3f182431e8d9d8eda366e3c587889b33036c0994d978bba17642af855904ae074a6cac5e50bee182a221c441088600a26c9c62105020b5c15a41db8326093c0ed4d91838e0792303c5e50c0d) (q (ReplayFast.packedGroup 6 0x33e41f0839519e132861198065006e02d4034808f03de01340c280af197a0474739814b1cda328475c4e5f84b216e272dc1ef030a00dc72f80af1be9329605a808f03de396c6524e93830a08cc3374e7383da397e101807a9cb700fc71e4ca5997a04340578185046639cc08d8e5f02961a8c72b8139045230e2650c13907ba32741f183e5194232940b48e5a9d1f376c0de4dbd880636f272fce5f03e13a2e2e686ba87a30f4403f4e7d8196042a73cc153045303240804225845218d41124e7380ca0bdc34f8e7184063a12734c70b081d399e6f381009cc3169431b4e5f85620bb26fac2331be939766ef85289cb709640524d41840606da67fc31d06a919ce339869e83df023c0f78cba9973169c11541ef80d202d465e8d2b021a02bc0a5823300ca046c65c804b0192350467f8f0303de39026a0c233040a060c337ce3f03d907be0f781691a820f8c3374e279cae040270bc233030637d673981ec86430c8c19085e29bdb09641794dd98d8e1aea346c68d0d45374634a8de70209373e34b83629b97055c721469f84661a7a3c5c0611cd106fe02681be8c7f187431f447d88fa11fa36ec04d0db907ae03281ea8f0f0f8c7624785846e3b1a3c1c0671dcd138e1f884e28eff0fa472f477d8c3a39c2177c61d05dd1de62f68dec8eef01146fa4773829a3c4a3b5c0bb1c6d1d9611d8e608ec7188473c47618c423a2a3afc61d1c2d12b630f84ac8953187c25445278bce149a294c5e70a51072602681c880eb018403a41ed80ca07b2094c06302510d96027836486c7013c1b143a580ce0e921b0c04f06c10da6027836886cf013c1b341cf809a073a0e5c04d0395073602681cc820b012c08241038096040a07fc04b01fd0e8e03383a2874f019c1d342918bd60a42147c5eb051d0a4e2f5829288c717a423144618bd2118222fc5e908bd0a362f5828c83e301940f843a980ce0ea2304c5e50c1118ee30e863a856b188415a44af8c3e12ba255c61f0955109630f84248573188415c42b78c420ada306c5e50c1911762f4845c8c7b187431e46418c3a1902295c5e70a55148e2f385228a4b179c29247598bda37623a7c7730e9d1b2e3b986ca8e8b1dcc3a247418efe1df2326c76b0c991c963b587248d1b1dac34646638eee198a381c7770eb11bb63bb87028dd71bb437546d98dda1b62362c6ed0d891a76376869c8d071bb434147318e821cc238ec7410e391c063a087008d031d0434047518eca1d42384c7650e111d1e3b287468b9b1e2c2e6474b8f161d2a370c6e10ec51cf6370873c8e531b8439447158dc21c5239dc73b0ec11d5e39d87568e731d7c39c47278ebe1c9a344c75f0d11192e3bc864a8de31de4378468b8ef21a2a314c7870c511e063c286288efb1df431447678f0618a2328c7810c5117363b385cc80271944009464d8c9a004a325c64b002536ce0268ee49b5b17ac7474da38bfe388a6ccc6011c4d10c603684308c3717b430d4d598bda373a6a7c0451bf5351e2f68dd09a8701246e44d3f817a36ca1dac06f07690206034808080ff01a403f420180da080269bc06d1b5918562f6861488cf17bc233407d80d201f203dc06900f511ae2f7846a88cb17bc23244698bde11a230cc5ed0c31185e2f686169a2f01ac6cc413380d604ca098c06b0261331608c8ebc8c9f00ec6e54267817a39720f7c3dd014a09646a183e507de099a047c1ef011e33ac662864e8d3f1a7c0f64cc5997a046c6ae4cbd806e39f2358c6b119bd303e28980288d571b04350c7650d55023e0f7808f19be1a84358c13b181d1a866058d52811f07bc65e808f19b61a4c6058d488ccb16a4113408f809a08dc03281851a2e34dc5fb80ab040e053c0f686a10ef21994358808f198a07740f08ce5199a33e408d803b00ae017469ec0bd072a33d41f08cf09a6f34dc09d8c109a6f34dc08d810b1d36348a69bc0cb1a4704ec09c8bd2998b08dc6624d179a2e302c6724d17816a302c7778cfb82723202662c0af05f2098a65eccd3197634ac605c0371df91b6e72d86a085c7191c1698da283df07bc69b8d5919d6353c66282e30c9f04ec60c42e399d603240a980630c9e00dc05a8e4b05c5193e1018205036e345a171c185046a013474941ef83de337c6918d47197a018c0aa82b3019201341208185052e193a0f7c1ef1a7a0b8c66d86938276302a171c2e3196204ec5f1467385ee0a9a171c18500ca013411b8159052e34fc5fb80ab040e0be40f686a30d421dac3bc86730d26199436d8f13039e023c1718c4d0a5a0f742d6803919ca33ec78c80950b7134fe14b8159030a019411b82b303e21a843bc86db05f23b2269eccd3197704ec602466f87da099e69f83931a7907be05a803703de3c5c66d8cbb1c9602d411b8eb50cde1ddc35780af05f2099c7334f179e2e3c6c6584f1d806e02d47254f1b852e05640c28037016a08dc78d876b1e32339278dc065016a1a8c0f682031ccd3c6602686731e2638f46264f17830a019411b82b303e21a8c3b58673006e02d47258037016a3ad465f81391c7a30e275ac155009a0a5c75a41ef83de334a737c0c91c7f012c71f41ef806e02d47258cb90192012c0aa8d1f056602d411b8e3f00ca01a40f881ef0306080c7378cfe8c9f07c432786a29e2b13c471ac445097d0c3e120804d02aa3b241878e348dbb) (ReplayFast.packedGroup 6 0x39be1d887729cb714540144e3f8daa38f67028df29c2f07ec6f84dcd876212e26e4c5f30c150bc612882f09abb1dc422f85bf0c15352621f84b89a83111425d4d2385a218da669c4c519a533ee076814699f307ec2ca4cf58ef609f473b82b899df07ec1624ceb84fa0ae2672ce9f0c15334e21a84ae999b09441608e86997f013437e86f91c72199c00481ca9977019c1f586629963010c03e4ca5808a06ea3bfc04b0efe37a40824c7b8a1a164a638c0ab077a00bc3c54c4d806e01f2276c4ed088a12e261cc15f01a604c2618c4b31a2d304605d8c0f807a37225cec11902151dce22284e509711dae056802f078201d2358c131026a036c25c4553840a385a1e8c515181d0c0e2a885530bc5021612582f28003000404283d1021a0c0a1e8c3d1189a043c6588ce50ed6050c5fb43d19e3a348a181c0bb1cb102160428c7084df0a5c0618db30cea03fa114c73909c1088612582ff1c6d06ce1fa8370810b08a4358800104420c0c6a083d119d631ec6668037014e02c467a808503be373467c4085816233d41e88ceb18f63334626803119ca31ec66680370496021405382ff1b9a36ec1378cf919de080c28f81b287a31dcc181c0a917ed088611486b1000230e466982211976304217ec43d08c9088666980a71dde029c0428c31010602c46b98c31007e088417e824b030a32fc0648ca485fb0bf41818b9d0c6d088611083d0982302a46084ca5994a09ba669ccfb05fe092c7564c3980021ac41148c3919760214053813b1dde334a61cc6b10452021400081851a46352415981f10d46395c75a8c390ed633ea669c18518223a1410181ed0d4635746698cbe987304e461c4d498272322a66dc4f3085d08a61148c718002352466d8cbb18e138de05f82749bab0e341b84dcb82ca02926bac2ff04dd35ae38a84149acb032c08c80f29aa7059c0854d3d8b4a16625f1c03f00f508a6358800117c608a405d824b1a7a09d26a0cce5197702ec65d4d3d85fe3392114c0bb027608a2687c11b1d06005c02b4c2b87da372a114c22918563bbc6914c2b82ca092c11d8185009a052c6154229845230446918cbb807238f2114cd0f029608ec0c28e85040607b43518e57045232fa615c06500d23a14052820307ba3a025f1c00101761ac40008be319d61dcc5fb8c2b1962050c7778c4c98571dcc5fb8c2b02863132615c2970ee62fdc0a78c2b199a37f408e8ce4985708ec0c2820903da1a8c72b81028ee708ec0c28e85040607b43518e570ee632c43b58ce48ee7013414b8773189a30c46724be382762f8a60cc11b1bf91dae08d876a97c700043588be3047606146158d3d183130ae0a5823b030a01940268e85040607b47368c2b1d7130c608e876a98573a1411083dd184b319c2cb4be38d6200040a5824d04760614032804d1856350460c8c311a460acc01c81f10d4639b472b8eb91d6a0fbc5f18c25022e0e4c02c4c2b849a08ec0c2804d1a8232ec6154d41849a3a1411085969a7b348c1598eef03e22f8c68fc6a319a7395c75a4cbb80ca306461882b302aa0f9473f45298a1614a2358ccd30d6232ea687c2ff049609d2358c00119a61ac46954cc585d20292640c24b02d23bca63dc24b01763a92346c16903dd06ce0c181ed0d1a06ca633c5b9185f14342cc4c2d887a1b3a60fc4fb081d2ffe18a83608d631dac08e813918cd023e2d3822c800300040478d528d3f14b41b8408f8002023c6a44693839600441b14673880a397a0f7c2591ba9023e0008ce502760004672800118223c74339808f000607bc0008693029639c4749408f806e02d40f780011cb6023c0f0803300b635d41cd8d648ce7000434f869303de39c4339469f806e02d40a580af03de06140328235009a000472d808f03ba0784062805b1a1e35d41ce8d43072a35cc6b28ec11ad51a4e05a8e37022e32fa339c14b046a061473781ec811f3204000cc7b0d6231ec04781ef009a08d4057800119b62fdc0328185040e07b47368143189a3314658814d1d72336c5fb8185028631341038065015e00e408e867303c2015c02e8d3d19f100ae13e82b480031a4c000813b00562f8c6628bd3022a30b2015c13b022630b2000c185046a013434f81dd03c2347c000813b005519be05e8dcc805700ac6178be30236331402e8bd3073600cc60f4001809a08d40c281dd03c2347c001814b0002081c33740018056052c6178bff04ce30ac691811d00ba0e5461680011849347e0a58063015e04ec6178bff0076099c6158d4117c6046c741805d0182347a6a0c267185600ec0a580630192347c02e811d1a45347e1cd8395183e3b04612469f80c602bc09d8d23030a047468f8bff054e0bdc6a0869e9a3f067c1028225101507be66981ef1a3d33c601381ba99bf0a3435e86e505f53296101866e88530fd42144ca1804e0d4a63dcc7b006e02d46508cdb19e2015a651c6990dfe0d92650c037016a08cc66f81851942015c086811d023631347398cb1018607b40a68e3e9943337c6508037016a32940f08cbd00b604741ce81391945337e0f78cd29943328463dccdf197a047409c8c7a9943328466d8cbd19e30474638c13918e1328601b80b500ca08cc6508cd319ea01340c280b3197a016c08d8cb1029a39cc0f68df51cda07846784e73840608140db8ccc9beb02cc6fa4cf19d72))) (q (q (ReplayFast.packedGroup 6 0x37466e881ce9f0b0b6c3af8f8385f61bac3ca4f81859e0c327bfc71f1be53df60df801106d13dae3198f6a9ef7015c00c81d29ef308d40df4f7585a20b1a7b7c2bf05153d5e18a837706c13cf60c08e938486072a6f5c037016a01626d7c40306e13366286859a99af16d42868558995f0f2418f83b4896712cc09b4c099c4a074a094c4a502512fb6025815b0cd52fa6067801901e52006048831f008e00a23fcc4b51b851fd611d81ce87570eac27647f3816a016a3f8c1ed0d4e1fb637085b08fd7335c2d84501883a14023f4c7e901ce03b443247e9905e03a44e547e78ede1d0c29147e5859e18da3f1c6471bd51f4e01c805c8f9716fc2e08f6e8f8f17cc303470987620f621e1c7670e120f0a3a2ce050e8a3a4c14744c38986136425447c380de01b461747bf8bd62fa23dec7490d3a07923dcc6450eb11ece1b6855e8f53179424984cf19c9000600087d28d9f03b43dc41b5841e3022000c001036a2022341c1a70a55129e18c8e44841b0a2c2f141b5836a3d0a000c7cd0fee06d43d4800117da179404d806900da007c03584c9024e0a043108cd917de32bc10686290db20adc14b81d319a100063d486830bca188400087eb09a61fe42d086290d8a1b3c3d940018f5206d4037806900d6000425387ed0fc6168403984d517de049c7ab87e88f33107c28340018f5206d426984a7000218d432381b50136026417a830a800301bc036806b0b32177425f8000894f01bc0348021002a16947ba4001850218842fb85e5013601bc034806d003e01ac2cc85090a1a075400087990b4601cc6d78bef094e1fd23ccc7e70fc636bc21a87e48d9f06bc6d646838f52179431081b50fee133c79e87f10f961f0c314879d0d061f1c093843d0f3210f4034806d00d62fec66e8073040e08243df8ce1199e1b3c3274799899e125c24987990f7a1b3c3df8073028e037c08f47f19e7a133c27987a90bca188440085a10c521d0436c876f1ef236547bd87f3024e1d843f84f7b80de01ac7abc4450fe23d5c2604f798f3a13cc3fb809d01360264037806d087a13c423f8dd30c063dde2dc859a9e7b133c3d485e50c4206d42448f3d0bee182c3b787410b42200279ec48900d201ac3e58f3d18813116622813b17952f7e3b786bd1be506d63fb81b50fa62f7c3d44f7587b20f5c20f83549ecb0a3c621c6c50eea182a5efcf730136007c0e987cd05fe2f7c169806900da007c652808e97bf310c7b282b317bd3dce034806d1ec208927b8c5251ea71d1c3604f4984f6039c1474f0584f60a3a0dac1b50fa535763018f0499af1cec3354ccb82762f0a664c5e505ba0bba3d2c7a50aea20025efc06900d62f7c7b24be98d7e36b20dacbe903692fb63ce87f497d3080c04d809117d209cc7a9806f00da027404d8d5d17da16946124bed824e1f925f5c76f0d7a36b20dac203002a007c5f58f4917da06d46654beb8136080c048806900da01ac5f58be91992083c1398cd697db01a40358209040a2fb2621cc430276310c034806d02722f1a6aec7f500d201b4035812700e6332c5f6820517d5310626585e509121e04328871d1ab91f9e2d087e68f5b10d422f479d80de01ac62047978f5a1e5c076879c8f5b03a407387ac9edf117c7b6c28f0e3f1b1438f4ccb80d201b40358be71992081c6654c41887e12fa5f4c015003e06d25efcbe9052e30d40a18bde8a7f14fc2f14be980d201ac620814317d13dae0dd822c9ed31d9c3a38522988701a4036806b17d6050c6214f678456026c04882749ec3005400f81ba9ea318843a04bf19e7e2fc23fbc0990fa6026c7a88f6105ea3d4c3e387f71ecb01a479f806900d62fc2703ce070f1d3d8e7af829e9ec33d443e98099003a042c08d8f609e831b147a04f61824e01a40358bef028631127afc6590ee93d7632783108f9716843e54f5b885e0f5a7acc27d1bb93d5e26b82dd0ef93d5626c84aa9ea701bc0358e349ea3026400e811702151fde16e87f69e9f17dc140828f1bb20a7a3f9c7e909121fca7a6c6010c2d3d2e0a1813917f13d261018f47813602441394f458e861d042e185249e87180432286169e831dd43044bf1988e050c5f84f3f827204ec5e64f3d99d204fc60a4f3b84923cda0cdc62b033306640cd85e29e730194119866a9e6f062c0ea4f3587ce0c641b48ee107513cce05f842c9bab0c746ea4f3187d60c6429b83689e5f14dc1b34f2d89ea1382795c161058204c2574c57315d13ca62b6856715c91e263c4876c9e4f36a43044f2587760ee45e742a38b3616941da429b853617041514f238aaa0752790c06d04a2029278fc5a50b293c7606180c9178139060258e408db709b416985a900ee08aa131c23304c61b6c7594f1b8466060c10281ec9e330fbc29783629e2f028c04b81d51d5b006402d4e5587f63ab2178c14d1caa040a13bc16105820bc203fc0b700fd09c613b809504e13c4e70286e69dfb0b746ca8d9d1c293bce4f78ee7914a15d44f24ee5880a3712764c50b0a493b1e322863681f7033409840f581f6005c07a4ec5887e1b3a760c25105e53af621f84649d730a9430b4ead864a0dc21acc5070a0a0c44640830a869f0d3c00d83589d4b09ec362828c9d3f1c743c04e9b887e119a749c5c90a453a1e38c87430a46171c22e4e7f8b5618ea739c27b05b60a7a738c43d08cd) (ReplayFast.packedGroup 6 0x17dc2fa8a48a1b322942bc89b4a1af0b1c164806d05114356035806d05910a2614382890051434e17c8d089bbb17ac6ee50d1858a16342f150cf985a10ba84ec1e92139416621985cb20b13e0e7c1863ca19b06941465059a0b211a281fd03f0d51432e0d29086a0e717dc8394feb80520a1c7f550c99d2a3e366d5876f0b923e327c3c5c11f0d431e7a98ec8a14f168485350c5835e06ac44650a7835e429a861c1af035622524e9c4cf0992274a860c5e519c9230e2b988c2a17f177c162467f84f6039c33f8146a17b10fc2328e9b21770c7c85cc04706a542de06f8f04a16b069447b50b39ee20a4a857c4cf215d42c606f8e9aa15f135457c50ad81be119a57fc4cf09aa2bfa855c4cf09aa26f2854c4d5137d429e2f58ea4a14b097c6d850a38bd61d02587c4c9099e2c3a32bc6570c11337e16d8cdea0ab415423d50a18b421d02442c1af0356221284fc73b0df931060768c409d0f0cdc743509d82420b2284dc489146d42162699084906b03a441a50998b9e17442ac509782660bcc1645095834a23927bdc0bb1ef53db67b684628eaf1d5c37e50938356225a751c0191d453a3628585f51d19424613d85fd0b99387616a8e1ca11f3d4c149508d8c3a17cc83944b7896e178a7c7cf8f1b29422e301836d08f541d62fa9074a11306bc843c27b05193eee7dd8628a10b420c5a54ea59d4a18a2841c489210303b48214aef89a6133c26a8aeea0ff010403e507d8912410e3e59042a0f7172c23050798bea15bc7d1507783563b2283ac5670c1141ce2f58ce49d3f3a7c2315071858a0584099506f9bbe14927c7c27b1f1d41b603c822aa0d7180c2f150699be60a3c13d89fe91fb15e42b688fca0cf15cc4da506581420bca831c5bf1c2941863a28650a0bf0b4c763505d819a03ca82dc5e50bce279a82cc0df051d108621080a4a0af17b43218636a0ab17742ac50538bf60b6c31e50518c0611ea827c6030ac5408e811802aa09b3844015504b8c423d662f58f589c3f37cc70f8e94a06340c43c74e8b84f63a2c78250499e0a411e709863ca08b057c0698132a087182c810c76f0d7a1c6481050298c3a40a27d0c7410ca21dbc7028fa10c114106300847aa07f3814149503d8d760a3281dc2a5061540e60148289206f11242f1503585aa3eba819c01b03753b1e2f68ec68f131e243054f9f9f3e36527dbc27b01da3edc6ca50318ee23a52817c0ed165940b62f285e9139d40ae7028f04a0531d043b78e948f8f18743a0876f0f8d409e3b78606a04b05e456650239d5e18f280dc4fb2035408622f85cb051d33d63108cf4a03f18742f98ce4a03b17cc2fb898aa03713e45db5019890e12244db4efd8bf63bf2732c3ed1cc91f9e2b387e69ed718c47b55017816609a2796c3e31e591dfe0ad877e84df056413741ef80d207ba7ecc5a71fb1195601686549ef709247bd412982ae04a2797c3ef1e5d2ba62b38ae883d708f40f5478781621e1a3c2c0af0f0940561f3878289c7057427142ef8bca0bba7f3c3df1fcd3f860b18fe0a027058c7e24f0b81763c2a791c2571e45404616d875ea01f05a46f64fd7817201f2687c0bb1a1d3bde05d8ef68967058c25945438a863f5a806c6431e991fce01b87f2a0170a947a14c3182c630c269bc24f1a6d4026031806519d5401e2028253014919fe33f828ea00b15ac0d385a11d91400e12481d8a003008c00b81ba9fff032c00b80251ffb39c41aa4ffb8316075a7fcc5df0abd0a8e15185949fef0c541b247f5830a1fd27fac04501f12b9e05d827495c72b9c7948ae28967036c25941ef816a07ba7f9c67502053fc601b839d0fe507260c082410391313605a8c4c9d9f00e47674fef887e12ea7f6c16301f53fae2f183211fd314440144fe7862e0ee41d14fe585ea0bcc16782ca9b5f151c6d74fe3817a0e7402c4fe187fa12d42784fdf81a63a0a7eec5a50a260ebc2c94b9d81962e727edc6030ab13f660fd82269faf175c2e885dd1c4a09240ea4fd5846e02cc75b4fd3808601ea7e8c381078200bc05683e1062a3d5c37b86f90de21c3c19d848b081d3996031804f02ae39947ab476b862a0f843b586610df20d827e7c03d073601627e6c59f0a451f9e2fa850b0fce1822749c5371d251176262843508b93f2e31d8d9d0c153ea60c08fa89f93037c7384fc5896a04ca79cc14d1f891a9675986a51e713016030806718092fee0a1813917f53f1e32185069f8b02bc7204fc3829a030c0804fc182b604021a8ce7106a1389e0618e269f7f180c2424655841e01d2209c65508253ef639e84dc9f771b141494fb98c123ede70f828e9f6b191c2824fb3830a06fa295c5a1035e0a4c7a9852a9f6316942154e6b847639aa7d7c7891d293eb61078e289f570c1471b4fa983ba3de27d3c2fd01f13e96089814d02f93e8e7a08f048f5b13143d64c43988637ca7d0c5c1051d3e7e3b78c4b8d7a3c120c4cc4b02762f420c3c189030e17327cec6fb0df2379c333800702013e6e360869b03cd3e662ee85d709013e5e28585228ac31af4149455d8ac2175c2ae4bf5828604e45fa4f958be618ea7c9c3b10b250bc614b824105e13e4616c8e209c870c641d1415382a6390a7c7c76f1f1b1af41464bdf835636b2306cbdf0c193e2e0d785a10a551a0e2d086829f1303ac2314cdf84f6337a7c3cf530519)) (q (ReplayFast.packedGroup 6 0x45728c8c1c7232143262f985a12191485e21f91c6a42b17bc31b521389b23e52908c43d1ce211940238d64a41f39c40238464a41b0b7414082b4896f12dc165520b8b4e07ec16482c50bbe036480985988d1f083c055868ea413033406884ba97df050c5f7520784820732902c14f016219b2901c5fd038e462a368cd9305ae1b42900c5e909a61d02656c5330a6e32b25f9c13902862fca8ffc01b00b547f65eb813b18a1312609d8c48a3f32f3c5e28bd107de060418a83771b9d2fbe09c8bee914f24b48fc8908912b240445381af1129279e0d281a713cd24b68fd91fd11fd24364868985034a24b2486c1ab034e24328fec567120947ee2b7857516ad3a3e01d8e8ea3f32d6c2b58b5ea3ef15dc5ad51f5804603ca6a9d14301e532966ed8ca4823304646a951f382c20b0435851f1832615240ea51ef89ba03042518132a3db0a5c08151eb8a1a178a8f4c093014210aa343c0170d0d479e14082b6a3cb058c098503f8ca61e1280bc61d207d38ce11c8e33202d098e0c1820504c51a1e01283528643009c012832081ff053434380fea3c7043c5e551e19b76141a8efc03b037547762d39056a3b702f41ce842f0fe6109c1f983d8a3b3064c12781d2a3af025402b4eab81763aaa6fcc0391bf1475601c80f6a3a702fc1c9805aa3a332fc1b191cf801600440df51cda39a2b040b98854a39b05e40b88874a39709347688dc4983f0dec60f509fa13e16c28e4c04b009a0a828e3c3b1097d3e3612b81d89f0f3e342de8f869f1b3e3430451c581da410e2699042a3870f7c20851c18c861d624aac1e90b2d20661fe83b4902f255440c8489102d25964ad89650916207a4aac49709222552763c5a51d8d46fe53d82dd146d46f62248480a377179426a9028a37339dc15b51b78c861852705ce0b095537662fd8dd89c0f17ec703875e80270c5c01a8012a36b38940eb51b387da3d5a8d8c06d049e02928d7c3e706320d828d6c15b020946ae18a83772353116c19d51a781720fcc1e3807d00360ed28d2c50d19f1468e71f82b6a3433884625cc4b0f19467e7098df2a33b0b5c8c9519b899a1d028ccc3ef0302373a8cbc3a10b2546560768f04a32709f415b517d892e45f28c8c2810539377e6ef8fcca31f188413e85cca31b1af4310827d20b217328c5c28105ae0a72677c2d119dd462667c81fb217d33e62d38cf8a077191481d50178472405a7e1c10f1f852c3e2698b0e83df05a40f74fd985a23f6232ac0ab0ca91c262d2870894f3187453c505b8bd6416a748c5e51d210bc602682f09ca7012c72943598c8e0d627cec04b1f39373e29b8dcf1d25461e03181529c3700ec70d50a18bce428274fc5e91d3d3d162f38f44a30b09b413580a4a307131c3285181807201628bfc0ed1be545f60738f64a2f713643af5179842e0c328bbc03d00b934de2ca8d370ac545d6035806f097d45ce240915908fd45c62ec85db01b920de16c8836a2af455c568465785b6195a823c2d9208e36b28b7c4e51a8145b613e9168a2d713942824a798c3e188453c50378b8238526a2c603206d3406035806d059506d66a281b51a0135366a68d57040e30528b1c06f22c50b1e0b482c6a2d30b6415b5167848e09342ca516582be034c0855163863e00a28b0c3b507fa120a3e3c5e50f8d457e08080070cc5457619483b4a05b17ac816515b84aa07528acc40106e139ce2fd8e72a2af2a3c16b8a4ea293032479c4dd9a10e37647394f638be63d8c6e44a15a29228520f2c1a503c945560d28daca2a705a424151519aae344c1028d4c99cb179486d8ce49f97095c0ea4d9d8be6367252fc5f31f95285652f82dd1429453e26b903099eb17ac67a514d891227e28a3d053228e18f2425c2d710950c861458320a297295416e8a0aa2930b6c8a3c2d914094516365878ea287033c06885e2a28336b416c904ca27f09f413d89fca27b2fac74a50f5a1ea414a89dc1c71c0544e616c8a02a26f293416b8a8ca26b270420589b4a06340c47ca4cc589d6140a173c2e7198944ce2d387e2a16706bc85951318aea224a897c63f225b135c282512b8c06156a894c4811aa611ea893c5f30bee2932892c56713d543260d790c8a247025404982f28ad315a45af51218ae615d4469511f89ae404288ec5f31681446e16d82faa23315d4466511792e606bc4f751158c8e141a711c5ff0c86388a889c6430f314446211841b0149443e2448b24a21b09ec233910b81be37727c3cf870a49442630185e31fd3143c7f451078b9612aa3c4c5f30f1144162ba890aa2070db41cf51018bbe3f6a87fc72b21c922b62ba88aca1fb125c43346a584661a9247cc5670aea23e287dc71f08c143be87786baa1f30db42ae5093835e424c48f50f7a02243d67099086a07f17ac31f85c11bb9084e0d7903f042520360d3880c8843071c29d441988321082879c32b05f93a9e753847ea1e3095c6044d9d8c16367431e49b3891e26ca80fc5e5203d43be39584aa9a8f0a946a34ec185963b0416350ed8316157a3d9c6030f6543ae13d8ddca1d30db47ed50e784f60a7a872c43508493d5621a8f54a1c711744ea50e19642125c43550df84f617dc14e501984be0bea4dbd019136e278424389cea033437c80c84931361437e4d9848d13913d6e034806f012202747ad50dd85120b1286dc5f31493) (ReplayFast.packedGroup 6 0x14b40eb475787de0d9a2bdc52f179e499c1bc8f190eae15ea751cea300b51fc611f87f0a5470c6418b8bd1179e0e3c9374fb380ca3eca3adc0bd0eb60dcc781475b84860fbc29b92a725461d6c2d852a783c207745ed8bc3254a099c5ea52a58a6e0fbc0598bd7250e0dec94cd2990e1d4a8e29b83ef0df239ec1b180111d253ec605781510fd91d960ee82050ec9319e0b483f7017a3c8412c868d00de1e945ed839d1f62319a950c14d25351fb629881e1046a4a8400481cb0fda1a62950c235009a1faa94fcbbf253b11d45ec529b88ea2efa931d26317954a6637c83669fc7059471f810b002e2f5c1bd837f17aa3f8c5ed52638296498c5e0529785623aca931c11b22c9137e26f8bdb03be2f0c60c8bca89bf343c1ca84df17a1343e05d875d9c7e017a26fcc11179e02ec0328243009a14dc1f783151796343c08d8bcd00be0dcc1ce836324c62f52206c01b0cdd057612283e50c72057427a85b30eba1c0c39c870b09be103425183b7076a4a3271fc11b1795151629b831507de0da20d8c183040a06c47598e3f232514fe2a2853ea52b0e346d750cda0323c4c86652938b42167c4a84c458922125c58c4bef97de3112564ca4515920b5c543485590aa284416e8a5a90ab0b6c16c89fe909711b42398e24907f20dc4258854906f20dc41f5157942a455a6cacd951489453650a929305b227f416d914ca527452c2448a0f05ba2962948cab115821224568483985a220e24b2caaf01da26b240bc81712c921ae41a886a88f311e42f1528f9e4a3252946d28d193a0ef45ea528d87820ee45e9528b862a3c62944ceef24f749ec5d0528787c213ec1bd8414a50b006c1b84e538186394a941c14d02054a0601f80f8a4ff0ee48e1927d8e1a1c141d251c38772470a93dc9b716e915662e885cf0ab13cee0ed8f3b045949e62f682a9174549de7208f9d001e0d8241ccdf102c20b1241bc837107120d6076883493fb0b6416d89fca4eb03640985181817a460256cc51f15b149ce5178a7505ae2ac244dc89b110a2322938c0bb24df00f402d526d8176017a935c019004e0d5283dc0ed20f637723dcc43d20d51e963d287b8a4d301bc036806b059a178425f522381da488a8fec43501d2117a704cd951c12364a5fdcbfb23f920262f98e2a8f73202404e809b00de01b42b287b90eb218b42dc8596a12f0a9c3bc47b98f7202742ff926901360264037801d00da007c03585650c2a49ac3178e351e2a425c0e987f71ba6156a3dcc5650f7149ae2ff809d013601bc03686150c5a319a62ac209040e3152934c5652382202266cc5a70f85332e037806d19b130fe6658c3e894f0f9c2534bf58df246ba092c123024a39120c4cbf503113fe62ed8ff8a4cf2f0c28f8bce9eef027404d806f00da3dda932c6f906c5498e37f9204a4c301b4035925f859e0b227cdcf9b0521497626784d314dd496e012844b24b312fc8f284b8a4af133c554421985a2086412582cb02c2029292ac627232315d48c84a6d8992134c5364ab3899e132455950d7805204bc86b525383f60b447ec9251845a02dc03e524f8586178a2a1c1db0a861652924c4cf0e81491e3158506a48b08647424e5f87fe397a680c5d50c6618c403680691a0208ac0005243a24a27927b5c5d50c66007c036801500d234047b58000a4830e54240523f8bee3d0484350c59146276c0d3891499e301246788354970314f45c0829aa16b431485a8960a45b17241464f0d83561d8a5c0c6590ea92dae18682a8936f48fc91685cf0c56174c5b5845b17022e8c5d5811b1b76141c4db8b87871e12025c0d23f16d6116c2e785d316fa0e541cd8e47173126de2f685ef01da26da5b5d24316d6490491f922d09f62e0408d8ba3173e0e745be4b81a48213ec91685cf0ba612045c087f316fa49125c0c39507262ed25bec5ed0b112dae91f810d245a2e045c58b8502362df47e186790e522dac1b9839d093613ec5c34b81a47e043491685cf0ba649341b992471746046c5c08fc30cf21ca424d84fb1e1a2ed2923d24d007606ec0c681b704ce491c924524d807606ec0c681b70c6618c43f9864f0455492691f810d06e60e6c924811b17322e7c5cd84fb07c2126c7ab924b8dea1c82924c5cf0ba61202923c6330c620e5477b87f304552dae3f9814316d5490e315850709e648b42f692430fe61624922c14316dd490e91f810d245a0dcc1ce849b17461c8408d8e4f1f862e0291fc115247d49062f78b1911c606ac4e4523f906217bc0768866a43f168490f523d86b611ea280c62b0a02029291dc235039548e637a86ee976713dc27d8bb2a46f0f3c65852358c5648ce2758504a46300f467f522f8bde33fa280c4e90a011fbe3f7849110ee1fbc2b3922e90e312242488870a45f124443e4b4ba37e2d2a3f7c5ef164a159c59446cf8bda17bc36787eea45b48b42f680ed1de548b62f7922d164a17b42f78575165948b62f788e8a35700cc8d54e33816638ca827d12b209e0db42c4522b8bf6187416e8e2aa453169c913c50d0b293a760d5913c884317f421041e59d3a0792868c2c318624342912c0cd2025488e2698ddca44312fc7f684b8a43f06bc7c3521d83ee37c2650c0191941020601f8080a4370954604455986da15628c8c1ab1f0d3d7e16e85f70ade46447af8e94858f058c1635219888a)))) (q (q (q (ReplayFast.packedGroup 6 0xe4c1cc8bd1179e14cc18a91d119460b322c3c52d0a6636e45e8446f811e2f140038bdb03c20b8e0498f03000e2f6c6dd926711fd001e0478bc516ce0b8c5e48235015e001a171c39d0142024c04f82731c6e10bc17191e8800f0e7404980070393043402f4007873a023c5e2858717b211bc3ae8063000e2f040af8161177e2f3445582970391161e2c38167177d161e0b18bc102d22f340478bc5052e3ad40e4c675039111be1f6846f17a107265e6808f178a099c5e18181073a024c04f81c9039e07742968bcb00be2f247d58e372076161a3aec39d011e2f1402681491dfe379c3ae88b9177d1d76049875c9177046c02f48b9811e2f144558f1d02c20bc45e648ab82920402237c3f107d22f745e983251b5d0d9611d858f178d0c6e1e2842a859b02340478bc50a660fb40e68bd902ce05a45df8295852e2f320cac14902ca05840ca8bbe841715345df41959e3a0402047c08f02920284049809f16ca2da45b381d903a64764716852d003205fc0cb8195198a2f1c5e1805700b62f44086837302122efc237816902c62f345e08f1d059a0acc08088ab0ce219e409e87b909de39b437f88b9117607ac1b2843504160c6c14a446f811e027c0e980930032015c0508cc50212120a047c093013e023c5df81d300320c1671f8056811f024c04f81d30032392c8ec8bc700ca027c0e9801903b2012c049805b06e6023c2aa839308de2f745eb8bd5179a08fc1f280b109f635ac902408f813e074c00c809300b60dcc8ec8bc700ca062c5e181d90a5a05245e88d750a922f6c0f18bcb1792023c5ea80b107c20d9c93b86fb047a379c5e6810102c23c72047c09f03a647640c58e371e160c140474d7597a2027c0e980190126016c8ec8bc700ca065c0ec814917ba0fbc11f8fdb06e60e745ea80b124ed15360898bd6837f05948a9416f8126027c0868057003205bc0e98bc482df2f5c0898bbf02be2f04031810d0126015c01d8bc3029209040c0854d17b6077c6ba816f037d35d6086809317ae044c5df815f178209042a68bdb009a018c02f837309ee0524050852d0a662f441c98bd51faa37145e4415d8126057c5e0816717b205945e682450a9a2f6c31c83f1021a13dc0a480a1013e017c02b83730032006c01e8bcf1aea2f441c98bd502ba14b429881d5178935d68d984e11a8f1ce437d454d821a3f3c5e7805f072a0e745e88bd501623992288c21704e511be2aa81930316095400f801900ae016c2378bd10a9e0dac1c78bdb1b96499c08f8d471aea4ac2237c01900b60dcc02b8193178e2f7411f80650a2214b45b3835b07de0d9c7ef8bbf02363f6c2a6839d1c4a2f5423780b117b2054414c4fdf821a095407e814d1f3a02bc0588bc917aa38dc17f811e9eaf4a1c38a8678874b0c5c1d24ecb87c21c3c37c8f568af72f3c18a857a9ccf0e4c8ff8db89ba308941028892804309646d7840300420292006c15900960a5c00486670d6e39ec00681ce8013001c0048dd09c5f09549528bc4853314b41b9836d17a2013c14c4265840a0992706c2f72245373e0538373081a01545df8fdf23b22f045e280630296013411a929d0d170f8c765440d81762f241ca835117b607840f18bc51c5e2f0a1a8c05517ae044c4084277858212cc0b48b6704ee2f4c25a8473026e16447064277880205a47908bd7014e012c1ef80671dfe1a2408984fb02fa0bdc13b41b1848602f46e7835117a20fd40d88e670a5a14c46dc840d17b506c634886951cda1a2c6f3810302020a5c00180c91e3a2f340358f0302c23c845e180a5178e092c0d88bc89ccf3cf47818bc286a3373c121853707de399c798854506d22f4c5e78313078a00f41a84e678df61bf46f38e39020200340e54dcf86e60e4c1cc8bd1179e0c541f785451b9e1bec0068e66981f2efc0a692b71b762f3c8af839d07262f6c5e8848303c215145e486fb1902303a8afcdbb179e02f402d8f030ff22f0c5e881dd0a8a2f2c5e486fb0442303e6f391ed17991fe601d8bc303ba2f246878bbf179602ec02f814d021a077c5ed8181009a00f45e7801b1b5e2f7412187f917aa08840d98bcd0a5a0a5c7f981ce8ff32efc0a6805f021a2f5c0588c0f070213ec1f28bd307f6395430191871782371c20783b70ff2486423f4dc78e1e1c2c72b915e981f0f7c03380b1072a303c02f805b179e3c9400d8daf17ba4ae45e2804d04862f2c08d8bd7177e13ec1c0814d1b8d4ae61ca854f1e2e0dc295bc01500de02443d28bd317b6016c1ce8bd5072a2fd45e852b581760292959c14f046e198a8f8c065047a199a771c23504762f247718bc697eb4aac0588bf50e1e4a1c5eb51d3846208cc11a8239178e2f148f88bdc9df310141ff8bd917a6019c0a886670df24aac8d74eab85fe2f2a6a3c0190326062c11280bb00ae2f1c77c91d317ae2f545e5811b177e13ec025814d1d5602c45ed810d05ee351c0be868505fe02c40328bcd047a229c2aa866307ca2f72662c01f03162f0c42581930032016c1ca8bdb071e499c9588ed907262f545eb84fb198a23da958cbc717862f2411282052561212e0c98bc7033e025c05e80bb17920894102884b072a0e3c5ed92672563078c447484b83262f1c1028bd717aa13ec0138b6706e2212c2a7850317b6078c44652af873a017a956c0b308294aae1bd8bd6a553) (ReplayFast.packedGroup 6 0x16340458bd9089240e423b80dc81172f1411d8bc704862f742c78bd304822f3421882c117820ac442b8bd5011a022c06084f9094a04a47de867c88632f1411a8bc9000e0074118888704822f34052823b178e008c218826d05d5221e5e28241179a08c400382f504862f741ff8bd308062f4418c840517b208ec5e38241179a023406082b105822f0425281290cfa1c1c1d4485784862f7400383f91dc51d760cb8193004e1d741ca83708fbb0f942038bd3251a11bc18b927c8ebb0fec2cd46b582a21a2a34bc3e5048a199a2c3cbd106e62f5c76587868af72f3c5e8831507c2013c03783730162001c1fe857b17ba02ec95a8ed91dbe092c5e28bc7179a14dc0a7926523e115ee1fe80070963093495a436586e613ec05881bd17b20f8c0a8840f076e0c061808dc2837b0e541b984fb01622f6c956841707ca0edc5ee8dc306ca163c2588bc3178e00ec5b384731bb63c8c0de8bc5040607840c28df488df02c42038bd3251a0f7c2074365872a2f6c0f187a5033e096c1b28bcd0d1a373c6e88bc686cb13ec05882f90f0a1ad43448fa5253500562018007049a4ad400a87a51dee2f6a010c06707c602c4201800702260bc45e6825902a62f2405d92b500421e945ed415382260134033815107c613ec0588007046a19b40a98e410e7a47bc5e0430189461372166c259045302ec75d41b1873a02fc02f810d02922f640a88007256e0b8c5ee83f100b630445e78267178614b41808bc50302090c0d88bd11dea34fc3fc824b09e6072c5e686950c7208a20d8c10d02922f640a882cd1a1e06c2166c2cd1d250c0605f839d1d450b8e1268e88859b1a5c2a242bf847e07b20a4cbd7017a0fdc0288bd1000e05245ed87a506fe029415f8bc9015e0b34633825704a62f345e28bc7029e0be407f85331cd61a543448cdb02f90b365e48bdb017a2f445ee8dbb1e062f0c0f1857a857f0fdc05e800717b61e940528bd11db209345e28cad0aba03fc4684149817a0fdc0288bd1000e099c5e1814917923b7c6088bc7256e2f3c0528ed919020c541bb824d178a2f345ee814f2332137c0d8d15f177d05266dd8267017a0fdc0288bd1000e2f3c18a837703622f4c03780a51796474c057825b178622ec5df814d04ee0fbc5ee825704a62f145e3822503ba052213bcf9d06c106c60288bd1179e0ddc8e980af017a019c1f38bcb11762efc0a6927682930814443405180a2006c0a48bdb0cde05be00d8ef71792474c057832517a6019c18e8bcf17aa0f5494683df17ae13ec1c0840f0fba1c2c950866282930144192831d179e05241ea928d17aa0e0c56b414980a202f48ff40518802456423a8bd7177e01445e285550a9e2f745ed87a502ca023c0a48bd4811f0f940474165800e08c411c815c82932f6c3d28007017a36ec78191b11db2499c958408f829a012c05884fb070e371c20a4051880211d45df846d22b214b40038b67011e2f5402880b102ca2f6c2a38de517ba090c8c3800d02922f045e687f9057e38c402d416580a2023c5ea8401000e1e9407f8149046208d40aed2b5179105268ac852d08ea2efc0a68149179a02c47d99187178e09dc5e04051811e2f5423a8bbf029a11b48ac852d000e2d9c1f283df17ba2f4c6d7830300de2f6c07f8149179a1a3412c900f05ea2f2c18082890eb201441554149852e3fcc90340ff83be07845e1864f1791023e2008475177e05348ac852d000e02f402c8bdd1b5e319c5ed8bcd0f4a0a5c052810304a619dc5e380879c721fd202ccbbf029a303c0d8400780b20dcc0038bd501262f5c9378381179d01665eb808f178a001c5ea805907c62f640b48bcd02ce2efc14b81631e3a02c427d8113059a03fa02cc00717aa052402c8bcd02ca05840b48bbf1e3a2f642a681010cf21c543c34059800e2f540588059010e023c5e2804d0292090477f868902de2efc0b38bd909f20b340ae817c859b024c04f82f705f209d45e4415d97ae059c0ae8bd882df023c5e2800717aa02c4120800c810f001c5ea80b1011e2f1403180871782057c0b08bbf001a2f3202cc52d02de2f440038bd5011e2f1402c8395071e2f6c5e78bd70a6213ec5ee829502de2f440038bd5011e2f140268149059a0b8c77f86630e721c2c20783b71b86128c27784dd17b10b8e047836517890b360038bd517a64a3418b927d081d01660b78bd1000e2f540478bc50142024c1b88e5500360c741938bd307aa01640338f25021a04245df82f1179a05840b48bc109822f642528ad2852b01940338bc70b1e2f4a0b7c29502dd06561ba8bfe82df001c5ea8195177e059c5ec84f917ae140c0b7837b0212215a14ac00717aa0f840ca8bbf02be2f040318149011e2f1402680b102ca2f3412086670df2028404f837306ce3cbc29685b917b905be5eb8195177e059c5ec8165179a001c5ea83e102bb05bc0ae8bdc832b2f5c0038bd501623d5c0ca4007811e2f14049800717b60b345e4829503be2f2c5e18f0318322f5c2378bbf0df6379c0ca429597ae0b8c33c8587177e0656089808f178a4a0c0ca82948b0f0b345e48bcb0eba001c5ed808f178a024c0b28c1902362f345e180570482060400d858703951d7634c82e38dfe0b8c237c00717b6023c5e2837307260e645e88bcf0a663fda166c00717b6023c5e2814903c208d4057846f06e6)) (q (ReplayFast.packedGroup 6 0x12c20aac4fb17ad04165e580db8012001c08d810a81af053413b40d387c210145ec92ab09f24ab2047cbd1178a08d402780b107ba4a9477c8bdc811b2f2405781d50316064c5e18bc70117078c2a9405980b22f12043c0bd17b62f2c337839d00be006c45d810d1b5e05242414083863a4a52008c0bf05c500260128011177e023c5e881f1178200241ee83ed07ce0f845ec8bd317aa12d41da8fe1083e2f5c08981488013020c0438bdd052a00245ec80d700222efc04580c1029a0c0a043c00917b2020c06b8011177e022c0608017003a001c0438bc9029a4ad405d83fd00ae2f4c08680671c81021e0478bd1011a2f1429b800917b2020c06b8011177e022c953814d0415020e0468bc5011e2f440088bbf0116034c04180db17ba14dc0068bcd049609445e48bc7254e38bc7358bd50d321bfc798854517a636d45e74083814602345e2800917b2023c5e88011177e030404180b1015e2f545e48155049a091c0828bdd178e19dc29b808681b702345e28011177e022c060825904a62f345e38159052e3baa069c08d178a00245ec81f1178200445df808b018212d45e9806701a6036c5ee8259179a056476a40db83e22f040048bd9096a2f4c251808d178a023c5e885371e69034e051800917b200445df80c1010602c40578bd51792055408286710e0a036a046c08d01a6093c5e38065011609245e480af00222efc12a8bcd02b2030400b8e41021a0a6402e40db83e22f040478bd1094612d480a8bd281af007400380a7016202941fb8bd4801300245e28011011e135c0f88bc101b6008c7df81d6801300445df8009052e055c5e6400984422f240478bd1059a2f7429b80d700222efc0ad808b018206cc00486b682af08845e4808f17a20b345ee853701ae001c0ab8bca81af00445df80c1048e092c5e38bcd052e035c8d642cd852a08845e4824d086200445df815b0116030472086b723c60a5c1668bcc844300445df815b01160304057822117ba0a54181c54d1c8108860578011177e056c0478bd1011614dc953820b997e473c1b441f1802204848b8808f237906ce0478bd100222efc060801d000e029c05880a517aa0fdc1f98bd90efe2f4a0abc2ff05e5023e047836d02ae0044012801700a2016c04b8005089211fa0abc011041505560088bbf003a001c0ab408f804a05541b8808f07262f520abcc81017e2f3476c82971789023e012815517ae0dc41b98011177e022c0608395071e15345ed8bcf029a13ec047810117ba19e400a87150e7a2f241b2846e82ab00445df808b01820f7420083fb07ea2f645e98bd502b6019c058820b1c8104a65ec8bd701bb044c02840d78cea1fd2069c02303ad00460088095002e0c12008c22117ba03740698bc10296018c045801d000e004405280a7011a2f14026866d0e2a05545e8822117ba035401280d70a5a14c41b88bdb1bfe0dcc1c88bd90f0e2f5206bc08d178a022c00e800700220294053815517a204a45e981b301ae03545b38fb3178e164423c415584422f740d9801d000e004405280a7011a2f140698bc100c6022c29b83ef029632fc7be412984422f741f5801d000e004405280a702aa2f340468bc5009a034c5e0806301aa022c06081f117a237fc17a8bd90562055c33d812883e308845ee808d178a14dc0f84221802216e45b3800701a6035406b8155179a08845e9852d060607c45e842218b1e3f920f8c1b3003a001c00880a5014e05545e6808d178a034c5e0808b07ce052c7f191d083670074008808d178a035c06a802516ce05745ed81b317a20e546f241b3803a001c00880a502aa2f340468bc503662f749538bc917960bfc89141b3803a02345e2801102ba2f6c06b80d516ce14fc2dc4011802205545e6808d178a034c06b80b108622f545ee83f507ee0fcc5e884c103662f040588bd507e62f4c1fb8bd9094a0fd45ee80af179207c40d8855c83e32f140588bd507ea2f4429b88f083674a9c5e482211795004693183dd012e05545e6808d178a01340698bc100c6022c33586670cda38e437c870703662f740f883fb07e62f445ea8537074e004474992a717923aac13a43a787ba4aac1b141f181a62f04031808b07ba02345e2804d0cda1c1c0d98bd317ba0f74031808b009a19b4383866b0e7607c42528bd908022f4429b85b083e30f74012801707520e9c18c8317076e2f445e7838f06a506ce1ee8403080a0ffc5e88bd908ee2f4a0aac08d178a01340698bc100c6022c0aa81b3086207c41ee8403080a0ffc3368bd117b22f4c3838477894a1e0a0f8c1b301a62f040468bc501ae035400e8b6708ee14b429f8bdb02ba07c433e8bc683e3022c0c282b31cd61a4473681f082bb001c0f0815c8cfb163483544778b7206ca218c01d000e029c05880a507f22f520d9c0d3178202345e2801d000e2f740d980a7016202945ea83f507ee0fcc5e88bd917a612947988d4709c506ce5ee80d3178205540468bc5009a018c045843101ba3bfc33387390df2041c0d98bd10a8a3cbc5e7837322ed06ce0698bc102aa009400e800708ea2f645eb863909c63cb425184a517aa2f4c0d984191b8510c630180d701aa2d9c8f540dd81aa034c1f883ef17b237fc5e8408b811608c4046c02303a5022e5e2823b178e09045e684310582009400e80170512090c5ee802316ce) (ReplayFast.packedGroup 6 0x21c5ee8089001201645e18015178a212c7e54015801a2f6c0438bdd002a2f2404480591786078c01087130ca61e145e680af046a38341344059801200345ed808717ba00545e48089017a2f5404a80af00763cdc5e2804d046a078401087130ca61e1402c8bcd177e05342068e5500ba2f4c08683df1b8d0086004800d17b6021c5ee80151792022405e8bd5015e100c082837106e60d443c3929e801300345ed808717ba00545e48089017a2f5405787a5001214b42aa8bc5046a078401086b30d7239ec38a81cb02fe06045e1803b0052041618e8325179e2f4c1c191c28043021c5ee8015179200345ed8555178a078404480bd17aa01645df8bd709f60082044c08717ba00545e48403001a2f6c3d28007014a08c412b825304b22f145e38bcd03c20614044852d0396023673d86b30f0902260438bdd04b22f340a78253178e019400a8bc9001a2f6c12b8bc503c2013411880af01122f543c286b30d5e39ec3318db307c60a5c94f4087801a2f6c3d28009010e14b4298852f178a2f440448bd501620f940828bc30076062c79b8029012a0c4c18e8325011a2f3c5e9837324fd04160068bdb010e14bc5e88531178a14b4082809510960752082c00d17b6021c296852f17a202245ea83e5016214c45e281db178e08fc3d28007011a0dcc1c78bcf17ae13ec20a87dd0e260fec3298ed91792078c132408d80b63c5c9424089817a399a043c00d17b6021c0448bd51b762f5c0468bc5020a2f0c0ef91f8820b02245ea808717a20fbc0068bdb1b762f3c1bc831506c61bf471c808d178a090c08280bd0eb62f2407f8bc71cd6137c5e58bbf052e2f341258228820b02f40068bdb039a1fd40f081df178e2f245e180ff848e1442046c08d03b62f1c0068bdb20063fec5e482251786078c1028890811b021c0068bdb0b561e94004855d011a00ec0c580290a1e3f6a046c5ab001a021c2ae91d90119037611c8666811b00345ed808917aa36ec9338bc3010e2f441f78bcf06f20c541b186f71cda02f45e392b1030609241398203057d02265eb808717a200345ed837d01620fbc94c9286810f00345ed8087012e0fd41fd8bd517a602245e4808d06d6193c9378bcf07aa3c94933838315a9023604383f517aa10045ec84f90a062d32044c08707f62f4c033840117b205441fa8bd509f202c41ee80970472022448287a106d6104c9378f248113096c04b80a3001a2f6c0f081e3178a2f0c046836b1e05021e0068bdb010e02245e481e103c62f145e180db8316477a044c087001a2f6c3d28165000e02ec76f92b51db22f1c1258bc500ca061426f8bcd009a03fc5df814f07260a5c5ea81cf016239ec34b4087801a2f6c3d28007010e2f140448bc901763b62044c087178a33140448bd91c922f340a782f901ba2f541f280da81bb02f41c9805f021a052206dcbd50f461e847194089801a2f6c3d28165011239245e6408987e218e43c285b30e061aba043c00d17b61e940b2808717b2054406d8bcd01ba2f2405780890f0903760438bd901b62f3431c815107e200345ed87a502ca001c05d8edf178e39ac7d9869501621ce45ea83931da610ba06dc3f1001a2f6c3d280071f622f2406bc24b2569021e950800d17b61e940b28087179202bc0448059177e1fb41f28bd517ae0e4c06e4089809a00345ed87a500121acc3578e7b1976072c79e8bd302fe2f0c192803b0051021e0068bdb0f4a059400380bb1dbe4ad45e3824b179a021c14b8bcb01b62efa043ce6b0d2a1b7c348870501760024003808901ae1b7404382e481af0bdc73586911cda061416c8eb3040609c2044c009000e0c3c170808797820ac409b84a3096a2f4c1f592a3075101660048785179a2f2c08d8e8280a308d41f0837d0a664ab438786f91cf61a4a010c021029a08d4026800d17b602bc3d283870d162f6406e835100a20f941ef8bdd17a61a340de8bcd207e1c4a028c235009a3ada010c14d046a0134057800d17b602245eb83870226371c956400d80b22f540828bbf001a2f740288bd1072a151c6d78e55004e05bc5e98f2317b22f140108bd680a301445e491d300b22f540588105177e2f5c005c3e1029a044c1bd8087001649da006c0511792474c02c8bd5016204145df814d00960f940068bd117ae044c6e39286810f044c1bd80d6801b01645ea83e50b5601445e491d3016204145df8395010e2f14094806500ce018c5e38bd317823954296800d199a2f32094c395020a2efc094805917aa02c41f28105177e012c0288bc923a60534336873d0b56021c5e284f908260edc0a9830117a5054e0288bc900b22f540828bbf02a62f5a043c54f0eba075a028d2b7010e01445ee408780b22f54003801502ae2f445fa8bd280a330445e780bb256e01645ea819300b6072400d8bd709f60e040438bd100a24ae42818158810f01645ea8bd707020f940588105177e05341ad8bf5062a09dc0438482832730445e7805917aa0e545e8858717ea2f642bd8bd2810f2f4c1fe816480b3041405e839d0392052402c8bc90326120a02cc1b10aca021c5ee8105073a02f40e4805b00364ae402c41b1a3a602bc2b2808717ba0e740828bbf017a07240a48bd907e205345e8866f003200f47ce8bcf0a8a0c545e292a906d1064e1fa839d03624a1477b4159919e1fe45e2415787fe))) (q (q (ReplayFast.packedGroup 6 0x1d84757875e8d23111442684d71a8212e40908c3908fe374c2f886030c021a4416d88470d762182423cd9b1cee18f442385ab049e29a2348ca2b1482280c4c38a47149603b4348484d909a1e3435e86d310be21861d8886091a309ec8438e731f0a380c1478fc3015e0774467c2350cef398c33b486194422bcc8ca89c090bf111425f87730242211c0bc8a7e908f45b4423484da022288450182d91c2a19041d885f90b5601645234843876248821d2c3a505a20ec4413c445244239c21d2c2d1127a3a6c06f862f22d60bf41a188f10eb21e1416983a5119e1e1416882d310be209c4688a52904f1e1441382d310862a7c0bc8af8908737cc35d8d9b0f0a0b4c31a851503f2165443085ab0a3a2c2c2f9863d208e0b74504482785a623f44cf43a59d36037c251868f2412033426b885f074a209c4cf43a5a39a17cc1d288431be609f435d8d9b1f222a748be884c9087210c24b8a64874b47342f983a5188605cc532493d85a242f449e4827937a05ec413493d888a488492c868708d123c631782d305a21e142b2844508ca3a6c8b580df244242f41c68a4f10be23c449e4a4f8c0236649088480927b2a944cf8e1f14a523c647888fd82f226f2478c86111a305e4532486184fa387c7dc85f71445217e551817915f91e26120823d1a390e964268861074a1e2442f48cf888a45d445cc76b1ce122ae4fe8abc912340945a8447d888a350461c847c910f0b4c15448578bb6120242ad19f1f21212e1f887f08f130b643c448478ec2261a420c995134a3e444f1483f93ca2c948408b5a906f421459347f990aa2b223facde509011fb656287e582f22d1a3eecc3908fd1e16317916b0f091ee61688d4118720e3c24147858b3e2d1c1698179158919d68f382b51cf219d4735478385ba41223bfc2dd0ebd1dae07780f1005115ee2cf857a8ebb13148fe400b8162002a3adc0b1250d1c0e2f787b8875b0eb492d46fd85a2482a36fc5751d391b762698cfa8d7f0f9c72145538c8a154a0cac3e103291ae60348eda8d67045c6fc46af887a483a355c0b9246d1a661ba876a8d2f03647b742138b42084a34ac4c51ea91a4e26990828d23159c70f4429871610a2347c0f301ea011c75e468b823a4602344c043063e0f241a9431b87e60c6a33ec0ab1f590de61bc928a8cf704646cc46718d960a72329c5e524910b0e2d482c320da0a2231cc0f1069611a22d9cc31090116461a184648b0f180c1b690548af71344743456986da180c21e847a8abb179481445538bfe3ae22a7c57d1ab115162a287e68a9b424c7644545865641d43b7918d0ed914fe0938b408a23049c5a1450f87f210ba26fc1dd0d1d13063018480896303b4558421580e613546d38214894f06940d389e481ab035414544798b32164c12985b888ef0194740446f8902032c89444498382380a0cec1ff03390a4613e82908863423c764420b8a16082a08cc43d1ce211940238353004a0c7423d8119090110862fb84118bca3a82206c2dd12790f760d5836a87ab11146e643a98e9e10821d3c3e108210dae2f587670c521d1c362836a874b211c90b884286fb16840d787430d7a0dae916852486d304a41b2c5dd238d0d8e3c686bd0da637cc09c916886a330b4529431397d63722187c75905510c1667e8d0b052e32d2181c43f0762488423443018a923e32172c5670bea39d2171ce210f1a1b4c3969107056d0b861f583a4840f01c410381b4859b191c3f242bf87da13dc1b0924b09350ace317850484c702bc17c82b304c50a661f484f709b90a5603384a684ef061468f81ea84e719442e1852284d313a428183f5090509962d3905e84b300fc03e4255942a293a128c599045a0ffc6574089811209442b988fc84a315a45ad424f8b4a3e4a121c1ab03be0a4a114c03b00b908862d381fb05a208b2105c3371f9907c62e18daa83bf3d4c29341cf8c5e48ca0e6c025003603ca0e5c0e901ce27320e4c0e901ce271a0dec0e713dd06ce20f83da83630b3c09841938a1a15fa0b7c2110d560a320b2c34708d50576709875e82b31afc865415785b640620aac5a703f616620a9c709068a0526014851503fe04a61d88d3c820b134c2678b1e81bb033409940d3815e0372047c837107e0b6c16e8840811b16a41ed408995c62ba457540878b720ffc2cc40598b4a31ea028c09503a5005627c84e0801b153c2c14009a3b23a5c1164007802a14b4028800701122f22003c051002a14b40048bd1010e2f740068bdb0f4a001c02c8bd507f236ec0528bcf04ae094c1bc8315178a2f1c0f08ca31cd5016602880150a5a00245e8808717ba00345ed87a5000e0f841be808d04ae02941ff80d317a61c3c18c926480a300540068bdb01762f2405e8bd500122f441be83e10a5a055494c92ac802b00245e8800d17b61e9400a8bc500b2025404b80bb017a05745e48bd502aa014202cc00917a200345ed8015178a14cc0438bdd0f4a001c0468059179102365e28009010e2f740068bdb0f4a001c04680a507f2023c5ea408d801a2f6c0f0800917a214cc0438bdd04a609645e38bcd011a39aa044c00917a2021c5ee800d17b61e940038059802209340ab827517aa02945e982f701620f841be840506322f641b1815109f21bec37c86890e1e05f4207810d1e4a008601e8056802b021c7c68bdc8013) (ReplayFast.packedGroup 6 0x13c07680e3109e05b414a41c98392218c076882a84c70b4416982ed056613ac274862f04c6141a074c0e9108a2082131c2d1020a04d407a863517f601a48d3821b0446087c05c80a504c6095c2cb426384c604e46598ced19ba333c6708cd5021e0774137426398a2323462f8c7318fe31ac0ee826281d3039c0748990874b02f495743638a823752148c43d1b7e119212acf7f0f5908f611e80e901ce273a11ec86901da20ca082c62f22d608f40bc823d08c6187410182d305a20e941e1810504aa0d8c2f285f1088a0a444c6897b099e1ea416e863f133a119426b87b885231874222829113ea133c886423d88c6080c16982d1074a0f0c082825506c6180c2b6823d157915b6231820305a60b441d283c3020a09541b1860313ba26544c18f5f114508f689f89fd088a08f453e846506561f9c53d423d847a05146f986bb027a46e2231c20305a60b441d283c3020a09541b186030be2118c4f18a83169e44fc11e8aff185a2b842b681451f71118e16982d1088a0e9412a86b702f2298450b84cf0c4244321b1c7bf142a118c4f08a81157e28ec89f836309ae3504738812101be468a231c61d08c605e44a284cf04fa3f246ee446382f226b212ac1050c0617c41e182d305a20e94101825508c517064c6876112f509562e0902d0d221874267877b1cee05e439f863f09ae35040908255232633942448a548e7f187450a914d19c91a460bc89ad0d2212244d0446385a60b441d283c3020a17c430185c10c3a40b4101846313c226944e489dd132a1ebc3d8898313fa134c7af863f245636c438dc3f1047205440ba8e2888c70b4c1e182d1074a170430e913f08c6488c537446385a244fc16983c3074a170430e9223020a0b4c1e182d1074a180c2e08b1f1636289c7af88e2820b0f0c16982d1074a041423185c191fa17044f186b782f226ba2e0c5c115061fd459045c190be18846208861156112ee16b8a3c88c70b4c16883a5020a39c406f8463158226bc53084cf2095118e53a82d102f22a0c89f8a3d0c4237cc16b8ddd0d7639dc09e91e68523133c11ec27d0c42442c74d4105820a0b4c1e18890820b187416983a50bca08f408289bd0ca2381438d85c10f8e12ec55689ab01da118c148851f15891706169823d020a17042448aac820b08f408284bb85a20b4c52e4105a162170411e810505a60e9425d827d099e18741d28ddc8977111425d84d7099e1df416e897a8b830b4c55e823d847a277c11e8445020a12ec26b82d1074a170416c84cf0ef91706267877d05b625e211ec23d099e111408284bb09ae17047c8827d09fa1e3435e8139051d17061688a7e847b1114168810509760e9426b877d02ef0b64426410585a60b441d28121140a135c7f681050bca05dc30e823d0e821e3435b85c10e7e423474d8a73091229fa39fc17910811ade1d281050bca0b4c16881770c3a048450284d71fda08f43a0878d0d6e210434884891d36268235bc2d305a20e945028fed020a05dc09084d7096a08f435b85e50c3a1d043c68f950be618d474d90c10b56122452a895519e91ade30e8a5904fa488c39f423d85a60b4426784d30d6e08f439fce9b15511ade74d89c8847b08f427ecf911d5e45b211ece9b24b905de1688a051fda05dc26784d31d362c820bbc2d1140a3fb41e1817713362a0c74d885e82ef04142f282d1140a13bc09880c1096a3fb426b8c3902420f0c16983a50c421dec73b8965135e33d48c9823d0fb62b042f287410e7e3a6c94884b120e630f427e8c9f029e05dc35b496592ca29d60bc89e292cb18841d282d104fa28147f68e9b24462182082c3c305a604143dfcb5502f22b42082c2d1140a3fb426b812107860b4c1d282030209170616c861d0ef618fc73b85c122d1041674d861d205a04143a086510ef61e347028e7712ca1efc540496592ca0b64532d03722d125964b28df3135928161688c391353111423f48fd93e62a3c59887f58c4229920dec1bd10fd1f76054807484ab1f74502825523251f763df8761233a2b423dfc17912891e0616b91e68d23133c80f447da0ce27ba1e1c2d107861804222916f09ca1f721e1c2d108fa0e9416983c313320b4c16883a508fa0f0c34882d10c5e23f41698a5502f229ba348c3c314ba18bc47e83c324ba1a4430e817915051a4607685eb0c521e0491186c50e3a09ec89f907b0d220cdc83443c38c5e23f43df90ab0c420f0c0bc89de8787267c4d289a10bd21d9c3a383c3133a368c3ac89a71352159410543c38bd20cbc20584871d3e050c1e147bf84fa17ac31088fd15de1efc3bd8ddd1cee09f431092230fe923f6300844505fa39c43ac8d99149e488408c83fb06da37523fac7f5118e06ac55547f590c204e48b6447d8c0218bc30a82d111fa0eac1d68601088a18cc23e84ef238e30e493a87f488fb111423e4a6589a603b47ac48fd875618043178da311fa1d624dec4d324ad23f622291c7076230e447e8480927b2d442458b2c91fb18d46ea839107a523c641b89e890c305e4590485f94ea1a4c547484d85b6280a422c0ed01ce2112423ca7301da26620aec15d1be511f623e84b88f0b041c7cc436385020d8c808469182f228221d2c3a50f0a0b4416986908d6f0f7c35b46918d222b3c5858e6f02f22d4a348c4450d2229745508a1305ba471c6e6812109ae)) (q (ReplayFast.packedGroup 6 0x364c8f390090a2217ec8a390111ce63ac41f8823f022645221a8c9f313ae049c3b086d90f2a0ace8969010854700c40ae81a905ae041431780130406052c15982a313e20c3c36991e70f4a0b5c14085050a0e135c275841d1f223e1470382310f1e1e5405781130ee21b2c3758e791d2219da187c62f0f1a44b47c842b38bee0b5c304876f0eda14143698d9b09ae479c7c8812713b10a8e101801302ba00c40d490d902970b5c1408f4f051e1aec36286bd0d8e39dc3ba86e521be479c74882fb046a052c0648113015e19dc080421b8d7614146cd911e835306a40ae80310566135c1688a8d1332312c80841a985a2037c73888468063057416882d3020a049401882d1140500c6317863500620b6415984d70546086c42a8a330992049c0d4916c84370b6415180df1ce2086a151c98101ca262210dc0ed145a04e427e40318c4228d44c587cf00621324093827d1be6377435d86c30e5639dc34082b719d6051c0f481710a0a023c26b84ab095a10d41d083bf24e6288c3578e7105fa03bc2cc83451cb5049608282d105a618cc31781250436281c01882a30a0900c606f8e7100610a8e27484d7131609f451a8127099247043008df30d761cac73b84ab056e33ac219843503d249cc17e8a4f0642020c1b182a2843704940ae8105043627c4140830f11ea049c8ce86d51c0a0a3c8bf80df1ce223aa187c2d705022d04093919d0ec61b540d58e05051e45fc06f8e71164d0a5614086bd0da60a3c8f380df024e39c414a421b824a0b4454641258c5e44b4168900d23821804319862f024a10f473882fd0a0a4844240838d064213a46ea80831bca033c145819924510496168815d0c0a004c27981050406049416d90110f1a1af4369821b05021d8470381131cf219e4394849d04c645fc4ea421ba0221e3c365878d0d7a23444cc412582ba0b4489c82d102ba4034082821b024a088e08e80f4843702e410d898112fe049c21a84c909561ccc39886d90f26299210dc27d01da28940a2812722d206a636b86d90e621e5483184aa824b0b440828635024a27ec4bc89f914da10d480b81a90d761c5c14984610a4227fa0d4cd9b0e56190470a84a90b5617e41d08c7b1401049616882d305da041464784eb026a311c031815d0c5e049c4c087c51be605d479f86bb0a0e469c10d82230d56366c6458c6f18b2322432088af07d60c5c11f81a903060492171c127162a03b44eb4295962e03b44ec426f906a21ac07389d0843f29a42cf8a84839302f402b415d85a60b440ae81cf05c618bc3198105039239c406f8203043e09bc14786bb0d8a39dc3ba830f052a0a3c36287750d761cac74a8abb024e141426b84ab0b7e3ee2187ca611d2a2512171c27b04fa27d2137c1cf05a20b4c13782e304f627d2171c2d30c5e18cc168810502ba0724101826f128a39c406f81cf043e29e46ee8a5b0ae6167c1a88a5084df0b4c168810502ba39c406f862f0c6607240e78df30d7639dc137829595722b440938a15232509be0ae8e7101be18bc31982d305a204140e481cf043e09f453c8ddd04de30b456285750b3e2312137c26f0aea15e454a426f9186232210fc26f052a087c26484d5153630b4549857315690a562648a56843f09f4264821e84df132455c421f957244747dc41cf85a626aa0e4c2fd1ce210f430091c1201a293c908838d063a11fc8ac854101c204648a1828b0a0e06646da8d3c82bb0574159416b8b6e31ea0aec013020a0b4416984d709d604d40ae8ab701ea29e4317816b14aa2684427812704fa132407381c9155e12641478ddd15221aec36187990e561a0454c84ad077e051a0e4c0e70c5e470480681130a0e30d405e839d117505ae52e8435098a26ac09381ce82bb043408282d114f2135c00982d30c6a072410f888702ba27d44c68a5714da295407485fb0bd609ec21a86bb1b361cac2e684a90c760e8428485ab0b250576279815d12f6283450580ed0992049c21a90ef1be5057630282dd02ba2a9c3eb89a10faa231c24e84c9024e1c8c0b58763087610e40d481a10c95057616e8263134603b40ae426389a6049c21a816a843f135c31781c909d60bb409a8f4d14ba087c55c8aa7141a268c16e80ed2341087e264812719c6452c16e843512f6073e25580ed1c7a1cba0e4ca1714c226bc55d8ab1096210d42628127095640ac397416b9c16479a074c9f5232a2632072c12709920b8a071c2d1108d004e31780130a0d02e64bc80ed13f100c64c580ed145d004e01882d1020a073c09a801319d20b4c317830f0cde047401b8bfa802704ec0098c150c5e02e2009c031027604e400940b9989a1e643f94013821a041405c8e791bce004c08e80070436088c639818318bd004e05c80c900960474031812117f6469c11186ab193e317c0098c968173047408d8c3c806302e401840e1887a1c0c2a084c081730bf43178db70a0d00c608282d10c5e080c07a82b309d613a409a826308ea00c46288c9b00c6013c2838bfb234e086c111821f0d56052c64f8c7318be31fc64b83e7063208cc0c18035015e0494352403185a204d407481c9024e33cc02782d101d207240938797026a03d4169862f0a0e2fec8d3821b0446087c05c80a5046233dc6708cdd199e02bc018818301c605ac070829481c7013c0718823105205b4072829481c7) (ReplayFast.packedGroup 6 0x69c802825f0e921a7439546b18d6212f2416c57b204d20ae0d5850b04f6424481e48298a1a34da39fc2d10e7d20960fd90bf02a9054e0a9834d0e1119ce33982c1238d19ce2d283b10252165c2868672904337342ee8820904718745764821876204a48f984bc82930d4c8e3812f02911fd62d386368fbb0d1423247db858204d23ebc0bf1db11f5618a833a8f9f135c81a47af8b3e1eba3e2c5a70b291efe2b58f968f730f841b047b18a6e341a3d7c61f23050d8e13d83628f53142c121479b8b3e142c6ef4797849e17746e6479383fe0b2a39fc1fb1c2e0b242ef81691bda33e2399c43f1a2d1cc62ef85db0bc2157c87891008e5f298c2058a688e5715ac6c847238072016a38fd0b521891b5e36b8c3e8e2f04ec09c80068daf050c09c8be68d6f2e8c352c6a522422b942bc88fe8d4b2bac8fb89088b370fec90c455787ca0fc41f58d8e8aab0e3c18e855503b60dc472a8dbd014607540cb859a840b08145fe45558d4a0e3c01e831d06aa155c2aa922f087a3ff40778e25199600a2352c38f22ed1a46009822e8cef01840338bf68cdf25d412f8ace8c830b44162463f84be25ca306c2dd14b911360318c2a867f116c019833e8897113422580288be3122447441b38b5206ca2dfcac522322b3220ac3e5082915b6321916a8a4305ac23c451182aa0ffc67c44fd808206ea270c87f02e22b32258d17f164912be30e8621151d12b64f88693165d12ae2d3851503f21652254c2d103f632e224ec5eb09a603b47dd400d872a003224ccdd32255122e036900688c7024c050842e8877144c28a876a88730b3c162405180a2016a212c9e711810f0e30186010b010efe84988a90743069c0d5891e861f02242bf8d7e8547072c076883084c73154003425585da0a2476041cf85da357a0aecde91cf104161388d5481d31afc77091ae81c30f5c7e983d2811716842cf894e80e306ac5ef856b218d004e009808b020a01c407481cf05a2057454082550546037c0704255966e049c076826280e303a40bc807082bb05e40744071820a004c317863305a201c41878b0f01d2073c1018b350c5e18cc1878a7f024e057458d8a27233a1b5447186cb24050576093843501da45fc0b686bb0d861cac73b86810e3a334c255916d0dba11841f483bd005e1f7427087350cb903a600982d3157a03a408282d3156d03a604580e905a62b32074c62f0c660b4c168807101d20c3c55640e985a6073c16880e914ba049c8bf84f721fe1aea074c2d305a2073c07480ed04a903a60ae80e90e3e1eb2187c30f0eb1051e1d08147136627221d0c825105a121c41443218c3e18844c9430f8c0210f417e8a4f061e0c841c6915886a3268c093898c861f18041874147892a122c4d84071811601c40a389ee856f1b4c39682b70b9610920a3c2d3011601c40a38acc85472cdc093826394763c147088780828f051c009808b020a01c41018dd71be61aec73b8263024e2cfa131d16d02f22d520a3c08b00e203b47e48b2c81c339c458f407180260414169862f0c6a0a8c0e7826301c201c41df80df01da39c458e82d300260a8c0e782630c5e038431a810502f201c630181270992368c1e18df30d761b0c3958681028e01c455e8f4d09ee439421284ad08660e8455692110cf611fc6e083d681c3098c0e782a300260b4c317835101c20f0e06f80ed1ce22ab2070cabd01c209545568f4d023a39c2070c25502e6213c3cd8e7105fa1d646cc921101c2073402380cf17d200a21a8c2a304c6073c0098351077f05e40938df30d7639dc3c08a3886a30a8c1318127039e004c06f80ed1ce205e451388e305ae3c3458c430f887a3664908847e854704141698ab7002604140bc8b3481170d4418781cf04c6022c15184930c1a15e416988cc86c717dc7dc4351839e098c13e808b0026041431a8df30d761cac73b817906a2387c7dc85bf0bea4474264812719d612bc0f483a1185e2d3a1a8c30f02f2004c2bc88fa861f0a8c0bc82a3039e022c009810505a62acc83e8a97155a073c0458263002604141698ab304fa18846ee8c2d061e37cc36186810d761cac13e86211bba0b4c2fb8f6506a22ad454f8127028e13dc1df84ac86a3167c550430f9422167c50442a380260b4c55e81cf0116098c6f986bb1cee004c08282a3024e2cd2151d19d14710a562f28fa084c70b440098a7f05a60b440bc8a5c839f004c4ef8179039d07b624487ac830b36ec8ed40e585b20392045c1850116261a0d4c5f50ade18220c2c0ed01be39c40458a2a81c7344c6ab81dd1a5d022e06f8e710116038a0aec0df131a03b47388a5481170b4c045815d01da26aa0aec2d301163f24556408b84060b5c1a8808a824b0aa408f408b85ae0a042fb86c90dca1dbc748829d053e0bec7e180af119d00c611d818503d9004e082815d024a00c40d4801301be39c41518263052a0b5c18786bd210e1b4c6c9862f0a0a135c7c28faf015e022a14ac2a301be39c413182d705020a5407686c90dca1dbc74888ea84c70b5c317836313b2098c4e8436385ae0c3c1a8c6d30272479a171c3ff07690a8e06f8e7105ae18bc15189d7139e098e896826285470a8c0768b3085470b5c28284d720221e3436982e323cd004e018815d03520b5c140862f05a2004c092810505460d4414786bb0d7a366c3638e770dca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f45694b11880a11e24b7c5a112dd2c3e2d0812712bd2a7e2698a9e92a7134c264895296072a9c2d0848912b12bfe54285a112750da63c083691b252bf651484d1143d2be64a185a1158922ae2cf8628897722ac25d4af58a1a43a24a5c59f0b42252a1b4c1e902420da2579cb030b4625b2578c61d0c3e2d0a165c2cb15e20372179c2c505e62bc61628161059517862f08972954f16844b14a53872e141a2c5c5150b1527de4fb82dd05b6294a4fbc9f705b228222c5c3d10b1601b45534ae39afe044c6614ac181464192541caf116b512ee54184bb1581163604a80970b71162e1e8858d0b16026c56446718bf618f4338878e92932b8c2cf85a112912bc62cf8b0895d349441134ae392ae168c5784ae1884229124fcd27322960b6416d89f88403169469e82010b252afe4a28b6290e705cc0b88abe90a721cc0bc885295ab190c30b485d90ba167c43b4ad38bce41ba568cb2f09122d4a564c513154e378c2dc4ac3875e34f243ac49110e924f649e887e89db0ecc2764abb8c422a1a045c08b12d2168c58045e18b422d6a2edc5db0bc23a62558cab108fd2ae62838505017e0fdc2154ab590ee0ccc43344478a1a3514223802895674a349478c928e0714343814ab1814239f2557c02506a92aae08f8dea9553135485043d98b4a0f62043c0870b2908061298200954f16542cb806f07a1272667e8c03041234722ecc5dd0bb22722552c0bd00bd2a8e2058b08953f132458949bb89aa26ea533c4d514cd271e26984c9138d2a7626984c9162123b626488ec953745b409c8df29533167c2ae4771a13628a2139c6090ede1dc43a18272952b01b40348f66952718842104a918fe608ba2e3c5c708c12a060368069045929f6266841094f713245994a7589922752537c1390f0129b626a8420909717dc46186088387070c42548c391861dba535c1ab210d29966a2910893434764113490fa4022682442c8851136069c48742a38546072c43343538c0610f41a94a61899a108252dc5eb231d2966302847c882b02cc20a41f18b7607c200ac3e3002928ee0588a3a919f1e7446747db82c21f6a412c2d1104919de031867685830b0486844df846a137a128c2510b2909ce2f382728cf70f7c93f42c38c0219ea15dc2bb0585295e0258dc6843301a410c41f18c4607c2103c25b040d0a660a8829894ab02bc959401582a200520a9c79d02a5294693490d6949f169c9294a3d8bd6424251dc3e1183d28d686a90dc937713244dd4357808e0d5a33ec0610cf928ce26489389257133c4954927a402249a517c8bf0aea2a12516c7ad0d2b04e434a4a2789aa2c0a512c62d0c5e089a03fc21d00fd269626a89a4943b1114272908a9437191c3cc4a17888a422a50ac8a30912227a506ca39091228aa505ca410ace291a4dcc4d309aa26e2503c4d5143d28165208a018aea22ca4c4c989224927f68868a4093f7134c2678b1c90b7135442d49f584f6280a2c8c4670b221daa4b2c9db0912272a4aac5f70bea28fa398c5d50e610b1e1b689d90bc2042416384829197134c4aa48c5918a259457c435186a21702464c8c90ace15d446549e3965612245a7497b988a25ea4b3c951099a259a4f0c60306da10f42378e7093bb2a9416b8a6a93b3180c1b68f0693af134c2678a26939f135426788d8939343b46cb498b89a6262a456c8ad1451237626a88dc9307260c11349bd89a603b47b649b384f6488a4c4cb29169a2624841428d8c0a0a324d8c4d515ad26b62d49214908f17bc42349a989aa132450e43539ce20d4c1b7846e934b132457a49a38be618f24cec0f5000d112e35d86c71c0504ae225812b097d112613d81af211243d487b8dd90d7616ac26b80fd0d8e112424c41d583b607524cac07707ad21c643890fd1639262e26a88d48be3262c2f888fa931715bc5a68489165107560ea8249044d262659484cb1699260e83f822a919f3a6c4678ebc92f721bc244886491932b0c2b788c892f3076c79b822692ab13545784945928a25524b2c4d116312556481856f16b125162b38575120d23f64b680731605110e9078028869b0d342338465068a1daa1a6c44108861dac1a6846a91eb089c27e822a91a315e42b9890286a71abc1a982fc842b168c10a48cf86861daa463cdad1e263ac2462c4cd09962bc242ac2d123110a36352828c888f111c884428d943221543b786bd15ca26d413d828d0356234a461c6bd118342dc73842b785ba45ec26c8127056e1e3245dc4e5135122be13d828f09ae196c35d447d88fa2baa443c2dd1b3639dc3af84d723ce04847f7447d8d4a11f2435c2dd024e218428e876288fb11f45318a1915da0b7442a8faf0ede135c36991e702423fbc4354861824e1324430486b824e2b7223ecaeb15b6298c5768ae514320a0416e88af08fa3ca42ba888701da3c142488f4f0d761b1c73b886a915f298c5768a19050217cc4da80ed1f7122463238310910f15d416e82810be6182c7b28f630ede1db407586d30d8e21ae33a90de90d313947da486389a21572430c77b1cee1d8242fcf510edd21563048e950bee286a427c5b50b6e02921fdc5b519ae0fec63d484d8bce3da2172c27b05c9151628585f50bca1512423c43d221121162218466908348243474835865614aa419cf11044d1d2692a83dc8e5716243528bb88d3b) (ReplayFast.packedGroup 6 0x15720f8c9f10c0a3bcc05c89e503e227048558a988b230b542d5885483e307c4172c5ef226507c64dc8a99138102fe0f88b13082102e617280bf017215ee8828b5c817318741ac80b90aea18147798a0511be135485340b9811618142b286a5017212461b687310e0502e63028ef31196179430e877b1b3618a436285f30c0a143435285650c060db457a87310abe16ac8ec863d05aa10e424890692196455405c4359a26225a205fc0bf0bca0d642bd88e30fce187474a876f10c21874446888914c2220a2bdc0bf06b215ec57983a10b22487c4f8459183e2259c1b5891e8af702fc2bd83591d2a1dbc864861d215642822bdc0bf06b23a543b786bd0af618742c887491221164605f83591d2a1dbc35e857b0be6187453e871f1f0e24521acc3590b221f9a1acc7cf1d2a1dbc35e860706b22532303ce950ede1af42f9861d0c0e168c53e871f13b6421c51b460792c2133430340bf8d0602fc3e387e6817f194c3f388e30be63a5405f885b0ede1db41958743111e39c433a80df0a46172426a8fb91139194e39988eb112e240c47088b711520cdc32987bf9ea63e2a399c8e30c3a3a543b787330f7e432445247bf9112220444584d121451cce46d88e509a2223a341c68310c60e8444887bf03e22aa43b7873291230e840f88af3126a29b44a848638d061f3e4f48a45152625b23dfd21f13891cce304921f20391a0e3df87331d2a1dbc3a187cf21e61a0a42dc5f30c3a3af423580df13511f3e2f7885b017e239a399ce950ede1af4431857b0e6502fe7da87cf017d218e4a6808b23751efe74a876f0e861efc43190c90d06273419b89c090c73a543b786bd06b2168c2ae835909a22bf486589ca8f7f3a543b786bd0f7e15ec8c8855d1226134448847bf92ae253426886068a9b49544dc42e58c0a229c172854d0f7e1f9a430d0c9178e228a3f3c8971206487c45447bf939e223a2c8c8f711b61334447454da1b61534579859107423a344f6921f12e116464f48a4516ce25b22a6ce950ede0b94045854d0aba4644855454d811618742f290af0e810d664df90cb143d0b962c883591206241c45b88a921260b921acc3590b22181415587bf13d225b443d88fd01ce069462b808117f90d662c886050a9a0d643f387bf8742160468a4359859e0d647a388908a9b1efc2a647e78b2221823dfd1151b76047423545918a9a16443df87c791c63a543b786bd0c3a1f1c3f3837d155222723f3c80b11023d2444147bf91c63a543b68fb509ae3ebc16a80bf111e19d446e87e70656132426a8ebd11ad16462c8854c8e6746442ae84d51221164674a876f0d7a1d0c2f788630af646442ae89bb1d7a0cac3df8683123102fe7da911507ee191c1679261061a2ae405f8ecd1dbe497c1628733050e1642431ce950ede1af447382cd0b3a157450390a9219625a242dc8e70f8e167416647c79d2a1dbc35e855d140e216c7a490a88ee308e42094653912e240c84488a88a9b218c2a64607811615722bdc5a1124a167c46a454d95de15344a285f11b92407c3b788e30d7a23122a6caef21b615ec4a58f270ee2181c50a855d0a9a278a303c55d13c60e84764457b95de436c303876f0d7a194c46287c70af523164a48917118a168449288d594d62442462d1c5137d194e86d86070ede236446a88e30ca6187451389028af71d0c4ae88c50af60e847648b06918b1f2c4f4486390d223140458605114e218c2ae897513e2242c5ae8b61094e0b92462c8cb131649544dd4771918a1dc4304876f0d7a25945a790cb0aba240a5a7cb4f12c1252e4a4860909121dbc38f894b0d7a1dc484389da91ab236446a86931139245e2cf89490b4625843498916979b06946814bcb8b56465a5e4c41d222929263b786091d2a2922404c5e510112f1e8cd889c90c728ac5108863149911765a0845d165d2f1653b845d14e52f0e87189cc8f9703b43e590210c0d2f0607690fb23292efe8ca895896d346544744b679e82432a5b2cfb91f4609f450149a98c121dbc35e89a908212d6609389d48d630ec4127815508f2101405086b09657293c02182209527069491f49a993523c144dd40e18762093c23c858d07f2038215ccceb05720a044c34875891221d2533c48d08b9289e41686071b522572492c59f0b4224924d2c6210aca0b7471585ab15ea229a473ce950eda17cc30e867501161042430caf3144e2a1c5498a44892318742f286290db219643bd901f0be622f4458886105ba48ac477877d110e135c2484675934a299c4658887140d0d4e4f08352892316ac2b28281053a0a7c0e0853101fa19d424c849111cd223e2f9861d1d2a10443b7888f2142167c444488f911e168c46d495d96562c9c475900512b909460fc82508c7f18fc4844b558bc22a9c581910e969f12244ab4b438a823e62566c091013609d47b9422b997a37f4115463f8c7e2b3203fc04100fd2c1658281c7166d23e647c88fe960b2c142cf8b56966f2c845204b3383ba0a7257bc4d509922bda598c1a715a51e6e19b879a9643167c51048f98b3e237a471c8930b46237a46cc8f711b2238c47c882c9273187c310893896332c644b94a7b899e29ea553caa7168d0b2e0fd82ca963f179c72e4b1b97e631240034b198b462c2258bca4f007e088257dcb470b3e2bea58ac26318a52bce9498af29627)) (q (ReplayFast.packedGroup 6 0x7b4460827285731b7c15b88be84e727544ef82b7242645ec2c8899883db3a543b7861d21421af4460891a82a7010c01f8141017e054c74a876d1b3628c43e68a39242605cc2d5883d1fba12ac45c415382a624ac86489d282a73a543b7861d04e5010e01f81411d2a1dbc39687190d7a010c0a98a6b16d1054e4ea89cd13be1a540f6403f817e169474a876d1b361dbc36986bd0be60ec401f8153087e35248e384d70242385481882d50b5621542cb81e90572280c4cc8a6b117d054e01f8141008602fc2228e950eda366c3b786d30be6471c6e6812109ae1d8470a903105aa16ac42a8a7f13321a4c539404393ae261c5158a0d0f9500fe0a080bf007e14342a6843f0b4500fe05f83b10282169474a876d1b361dbc3a185f301c2177428485130a2a471c6e684d71c2a0b542d185bd0086189c291832b06060f6423482cf007e2942021ce950eda221c3b786bd0c3a42842ae896f15fe246c51e82cf025e29440a9804320b116f64c3921f1261168e2d189fb1d2a1dbc35e861d21422efc48d45a39d2a1dbc30e89d704e742844984141817e169474a876f0c3a179c323814105a61f8c1728da50ba215341398a9f0e8109ce05f81410b4a1f8c2e8864705a636942a682e51d2a1dbc139851994360a32139c7190d7a189c13982b511d229ac515427393aa09f44e641418c3a3a543b785e704e61d0405f86bd0282143428c84c909a617142a285a31e0a487c06f85bc8b4726442d189928b8b3a543b7861d017e171490f89270b4624a22e2c98112fe168e21f854c8a33191c2d282cf059a48542e985190a9b093c6e685ab229d151674a876f0da6332490685ab03d23c7a0a0c61d1d2a1dbc2f382730e8202fc36986bd0a9a134c2a285a31e0a487c06f81410ec216f649b8e9b1465168e30e8e950ede179c3a0876d139a26644438a748a8b3a543b7861d130e487c49789270a8a24822a6c6470b4a0b3c16692150ba2038428cc7dd138d09ce05f85a50b423a543b786bd0eda17cc498891b177e09cc2f782cd127512c60fd91a50b6e0bca13ec33314cd085612d8214817f09f42ba80bf11bd09f613e812d033e48fc096819f16423e1a13ec9c1017f09f405f84d50b3e04b40cf85e5140a15ec30e8ea484fb3b9c05f414b84fa27d205fc4d50b3e04b40cf80be825b04b40a58b00833b0a1c0ce44218ede1af43698a9a87431574570421f8f2a414a0a5c14b043d0d4e30e8aba843f0e8409687e4829710840a5821f1ce2037c096860509620d4c26a851886a7187430f8621150e2afc59d870306a61dcc85e8287119d146621e89fc896304b41b18a070529087e09689e4829710841d085a3092239c406f812d14823e7c0a5808b0f8e087a210c421025a232c25889e514822c9413d92230c3a15ea258c55d164e17144f444218742168c09688cb0c0a10842488b25148220fc076814b0cea2a12210c12d12d10e8600d812d158909ce6f98dad01be146452d843308cd070e6778e1d1fb104b621081c324aa09cc09685750a9a26ec4be85f70c121db43ba86eb138a221c16d898f20321f1c48841c384e604b4210857500360e842fb86090ede1dd435e86eb14d612c40e182211fb202dc12d8eed0b7a0bea0e1c57512221f9c0e144b18bca124425843a192fa2c848c84273825a108400d8a090bee15d44cf8f4114d504b626a859f084215d41398337017e15748c8859f0aea04b41d087c713a1108646f801b0b3e10842b384d50b7e1df445945bf8c0a16fa3bec90b0f461e842dd442189aa10842cf855d04e60a54195833701be11ac475442189aa167c139832b066e226444f84210c3e3af445045bd85aa21522ddc5e50c3a0b6c6d8816d02ea20243be823907e21faa139c5e504e616f42dd8f68825b17944cd901d025a1822410c61d0ca1124624889e48fcf16842cf89108b8b03b414ac2950b7617147dc47dda43e254a0cec515033904ae00b812a8f0717bc73047498a262b0a220c4410fb91cce30f886a858317ac74542bd857a0b0235ac0b10d6919ee18b867a8257026409546838bd620aa339c67310410aee03582ba843302dc10c460790823a6a258cf51131d12462cf89c0856b12343e541f1a43e224a0e1c1a7017d04b626a885e817306944b4401b8c0e04b42b98575017215ec2f981c303e218142f2801b139e29643a482b5145d04b6303857b03e2181405c86070036070c857861d025a124447b88bd11620adc477843f11f24432248c12d0c0a02e4303801b0aca15e452c8491114d04b630280b90c0e006c0e181f1215e1ccc258401b8f4a3f640fd8a4f04da006c453850d234a14443e7884f05ce04b492f41c38c0e07c405c82e50af618740e18575140a23a447c89b2838702e430382e503e2232c34184b1038623e2258c6050d4a17cc2f28a85056b269450241c38be60b94101856f150a12c45028b2504fa1aec16e80ed1b361b1c73b8e21056a437c0e187828c0f1f9c30381f110b64644485485b8b3e2c2a3f3c60716b91b7e53f86df11f5194e26886528e93167c3a488f88f9f055428883b48f8f2cac58b846a8e672bec3498b248ca7167c85146078be607c434186071ce2037c5b246078e66194c30387498dbe29a2399ce950ede1af4465855d096312c410f460791f2181a341c0b90ceb293c01b82208ca7167c303d1911316) (ReplayFast.packedGroup 6 0x251c5768a1905b62a5c4da82dd14c60b3c16a8ae515ae26c4039821510b2039c33f909d042508565728aed14320b6c54b89b504ca251c0d782dd14c60b3c32282d50bce208c1528215061109965768a1905b6099454b46b18bf60a748a2875e8d2b069466f41e5a196097c0f246758a322b12206c95f04be23ca0c7c40d126503560c780d48ce718b41ed44df8aca1de20c0c18109be077491d45e9910a226c4d381a5128117962408483088a37ba2edc22d045e091e1238ae68b8b0e6c8bb45c182e605c455e45bf8c5e18b41388ec31dbe08b22dec957212a272a2ddc06900de0f5a070c5a50d6203822d1c1a7116914a60d785288b2317ac7dd45758ad6142c29e447386da180c237446d88e611b46ed455d842e06da0a9c76f0eda1cb46cd8152874f0dd41d3454d8a9a205412f881c8a9b097c42841f583ea08b22a2c0a31da10e961d28fc68a7f005c5574523880a3c0228dcd2907da34c228cc8ff04be25a2289c7171e96313a190cec5119e10fc00c8ddb064113f630e861f1675130e26189e889a317a42f589cc898703b459344ad83f623d2254c0ed12b5117612f891a8893112472688928893069c0d788a4884316844494263800e098c1078c6c86270c4c40581ab102510660939192875b18b431a8310872f2d442668b0886d3123c7c443658bce13443cd43518b4206bc569434996a22a8c575432183322ba2189c1af10190c0e4278f1e85cf48e43ea428f8fe6016c01e83da836702f41ed407980f20d240d94221807a0d5210fc50d109e43a20f6cb110b25070e43a90e0827b1f0c7bb412b9fba3c7c0ff802881cb009c81940bf872e119202cc1b70035010e2d08b30807f010c01f80e50aea159c05f9127025601640f6813d04f6070c10c819f210e1aec36391c90af6080c66f8dd921ea43dc0a685ab04720fc405791a5100a38a20e1c1c3043e25d45a0861f0992429a10fc56508920d620e1c56716c2200c402896f167a13242dd413d9dce010a02cc12b008615cc14680e50ace02fc1d88141185a04f40e180591cde12b202cc27b0c3a087c02c85ab20a643d43c681af0d7a2efa10fc56712de488c59441c38f6e1ed44f881c3139a134c2dd413d817e010c2b9828d185a03940a089871262293445685a1035e187424e412b808600fc2df40e581ca07b42fb80430ae6296401f80bf0bce04ac286821f027a29e451782d7044214fc5a087810ec6132436c851d0c5108862ba85e70e6623ca09ec50d025207a45178d93027a1b547628e05232a2cba10fc5e714ba2b3c39982dd156e093c09485ab03d2408a095c03f01ca07b40218567017e2324544812b06d20ec436a88271c0a465459441ed9402010a09ec36903da093a072c0bf007e010c2b2857314b2261c2fb821f224a26ac4cc813d13e2275416b86d901ca1e5426b863d0b56161a10fc3b1224a26ac09e89f100b207b636c85ab043d070e2d08141123504f60f689aa808700fc05f8043027a070c110923f033e08642894221817e00fc021813d038617dc01f86090eda1b1c13d91c9243e1dd43758d9b0ede1af405f923f14d6067c10c89430f4e404488d871b20a5086616881fb1fb208843a4806900f20a2451a8ac10431070e4f885f70c121dd4375876d1b36070c4d5911b20a6096c2d58fd9095212ac27e41c38bee18243b68d9b0ede18744d5891b2022414c85084d70b561e5c53a413d949a00fc0218987243e284c74a876f0eea1af43758931027a03b47e48a2a827b0a3c091c29304f2067c0e14043807e010c101813d05ce17dc13d923f06c618240d5876f0eda1dd43698d9b0d8e1bac0918a6f151a17dc8e4911b20a6404470180af046a0fc40b687d11c51048e2fb86090ede1db4363836314ba2b3c36986bd1e9209ec2fb82dd241a1d8486f829f0062048c71386a285cf04f41738e9514990b9e1738a0308422932173c03f142504f601f80bf203a18243b786d3130e04f40f6c31313322d643c0413d935e26342e082e70a8a04841b24043807e010c304876f0d7a1b4c09e921f06060d8c4a1919514de051449b81ed127d0c0e49a89231536248209ec03f008618243b786d30eda02fc4c3830305ce26643c08b0f027a0c82181c6d306060c4e1b48998860726bc4c68af90c3a221c48742e786a226ba15cc50b1479010e2f985f70986407201fd127017e00fc2b9828d185a010a095c5670bce44945b08a47167a1ccc5444043817e00fc2b985190f4a0a3450d85230a1a04ac15c81fb0086144436d82e70dfa497c82285da857327ec3028575060628345688ef3057223ca181ca790c1643043b7851b0a3a1c6422e8bc306262f12095c50d0b4a050418183b1075a05ac02c812903f200a4095884f08322652291c5671311146601f8573017e14642918c2d0519148e256803f0aea18142f3861d13f6148c5818a0d0ca238145b48ef2895b12b45a945239b92407c3b785a10d7a246c5df89308a3302fc01f85730a3100fe01f89f1149a48fc0d5890a8a27130c849923e8a13168448d44c3a43e24d2190c5e70e823d1419081af12710f663768e68860701e41a4870884e716ac8d24153a4262f2c26141418762055441285dd0ce5010e0fd8cef0a221b6c173403f82823a543b786bd007e054c02189d314d6133c476404382a6010c01f81411d2a1db46cd876f0d7a))) (q (q (ReplayFast.packedGroup 6 0x13cc1c38bff0df6379c3938e79093e334409680cd1fe9003e0078dbb1a59003e03a8d291a5e0e1c00283e106f605843858eef196e0534007416180ea34a43ad8d2e820313ac17a4075808e00141c7805a809334b469983f51bc900561db83c90092103a005cdc308f5000e001800b000a00541e38258802b002c00180151a4e0b9c1b98c03073a0e4c6998d290152040467e851f062a300c01783f3000a10b41db833d0dde1bcc37a86611e3201d469a858f1391040600282e700160e4c777839d1a6600e4001806f171e1de47cc88a71ff2176453240e981964a02001c0051dde34bc65b8d2b070e0b9c1b9800b072634a48d786fb1bce39e466880151a4e0534080800301d2040e1db83bd189a300a074c2e706e646bc37d87270dee1bc400a8d27062e0e1c074833d094600fc06e849f02c61d8200ac2e70732002e6968d2f09f600546938d2f1a5a0b9c1b98387000a02c41c78eef1a5232dc1f0800b029a08c400786850e163e9495682f715ce3482007c6f51c9e0d840078100802b34bc69682e706e600140ca8d310466054405883e309ea0e1c214801509ba128c0818cd11cf219e438a83a682070e1c06683c10266103c0b0870f14ae349472b82df020510a605887390e220e9e1e0840e832b00140ca82339dde32da0cacd2d1a5e13ec05882e706e60f040ca8cd1019a058c80983a70265065669682e71a5e13ec1b98233070e39e40ae86791a521ca41ca836d093e17c4699415d82ba06521e0c005076e0f0412c8c0287b309ec2258f04846708cc173c0050e4508ce11983d9085234a461683731a5a113c002825918060b9c1cd8d2685cf065401783c105cd10a61c682fc87b30f643bc843d1a66045c6ae88a687b30f6417e441390ee159c43f423385fa08cc002841307e610b2209c41306e608cc00284291a5234bc2278d2b08e234c41fb842c88e30c641c382be8827109c119c005046634a41fa90ce84670bf411981171b6d08ce1e28d2b07ce0f3c6028c03009e34bc1db844f000a32dc209837f1a663f3c65b814d01520e1c00280ef1a86304467e8d21005a195410786610cba1e2c72b8a55046639e469287971a39104e18c8387057e46bc0748d310df6128c1fb84f11bce058c73c8cd087b3001401043bb90e224f21c3c10d000a0e1c65b810f1cb231821c3c0051a5e04547778c6085eb04ec1c3404987be34aa002cd2f000a0bd405e8d2d014e024c05a8c0309f6012469383c1028604ec6308cd10f0203741d3cd2b09460f7c1ec8fe6846f11d465b4049809234a417a838f01cd012605a8c031a5e001405e8d2d046e349c02483b7077634ac18f867f0eb9012605e8d2d1a5e001451d870d0e0a02d4601814318c2024c024813b09460e1e06e8cd0846f02d460180bd1a5a0f047658a3a816f0e9c38786f90329012604981430d7e1ed2002c0bd1a5a34c400284f51a5d001669880051a5202d46018061009e02f469682f50d6a012405e8d2d07c60bd405d8d2104663474209870f0df2163c8d78d2a809334d402782f5017a34b402487870e1e1c2c05b87350b5e005205bc2f50df21d5a024c061017a34b417a86b4800b34c41c380051a5602ec690823904661df469a4005817a34b41f180b70e1a1c1432f800501763482002c0bd1a5a2e3c11b82390466349469a8d1d016a300c1dd865519fa06342388d27009200143a444719fce128c25287db19a1001604b8091063a0e3c0148371000a15448a140b785ea02f469680a7081e0eec60180b7255a34821c3c387016a300a209c2f5017a4ab46964387817a34b469883e305ea029c0308387196e012c0ad8412870f34c40a88061017a34b41f182f5014e0e1c209c6630cd21c2c251840f076e0eec3cd438785ea02f41c380551a5e140c3cf81150d6631821c3c5030fc10bd605e8d2d012e2e3c1b98d2f07020dec1c38d271a5234cc05d80b5063a020c6908c031a6a13ec11c84131a620bd40a88de50f4211c40258cb6882702f46968d2f017634841bd8d29070e34cc1c08d27010634d411c83e509f602d46018061014e024c23a8cb700960534209814307761ed663087811a550bd605e8d2d1a5e0e04693803d06f634a418e8091051213ec05d850305ea0c1c25d8d248f4302f469683e300c2029c2098669076e0eec251879b9b8634aa17ac093012a024414482f48f2f3cac6684781827633440668fc48efb163c68e476189ee34c23aec13b19a11d260a18c608e672dec31b43ff8f7a4012164d02f13dd0b0621a80ed05810aee1698cef03f62154412874905920ffc6e282ba8e370b4c2d381fb10aa20941ff858d8b1a37144c145c78e3a171a18dc3c51b6a0c6c650834f0d0e200474d47178fd200fc11e4709a2ae00fc3fc46df84ae076c04346db806e3f5c20f87f28cff12d440c426384c62c522a9c01923e912a6525803f14810a36254891c84cb06dc5c58215912a08544f390c31239085648089e712d5039e073828d15d5084e8268df281cf084c42c80e702e62b7a109c0e715be402c0bc8a9681cf084c54b80e7054a154c2c1861a81cf21648e0858301ce1c0c73886af1bf5039e4da8a1901ce09ec7a486bb0d8e180457685fb053e03f445d8add0d861c7456d81130eb9084e50c864315ca2bb446989b5035644b487b40e795da286416d8a9705ba298c1678ec704ca) (ReplayFast.packedGroup 6 0x414c2b284d70b5617ec16d8e03053e070407e8531093224120e5c8a50466082c0e588e91ce221a406f88f3099208c20e5c1cb047f07cc48441cb8396402c4084237865e039a0e5c44f021a03d40e5423391fe167401f842120be2422118d0eb1165082e30e890a83e700fc47f41cb916639c447481cb114a3c1436086c30e8e1c748e0856510d223cc3d6848f01ce388c889890511fe082c46f41f193f60ad458e41b385aa0aec38d419b9862493a0cac66f121505f62a6881082d337ac02f91770365059658e89fb06660da20b1c19b0459058632284ba81d7207c48e80eb12b5040e081893282bb459c7874159921a226444181af1161054e1df890312da06944f440158626005208fc71f02f217a2081c5a314850406220844281ef134c3e540e9936e2e2206cc23d133903464c381c7114901fe21a815280fb19243fa407588ba2292033c03f13c901260e380028017486400540398bd6056201bc2db1f0500960a28650802b206c41781a5101d00460128015002223fc4f28969034a48fc5204011804a00542248011123648fc4984011802a009401b8449036e09c401c89ab08ba004201cc015004a487a01bc1f11149009600a81b706b23bcc154803f04e219d45e688fe802b09c431f81b7042a00461548d02801f100c1fc839e800b00e408e80f68007036400880251a5a13e4058800f1a560fa40018c6106e600146938033062e0ee4207870f0de646a46974005800a0e3c694400586e600940248c03002234b427c80b1001e34ac0028319006e349c3dc86f90e1e005201bc00f1a560c6400880251a5a13e405883e90772103c38786f90f710096697800318c204e46688037004a019c2519044806f003c69580371a4e00440018c6108b60c5c1c3837307260afc6944067806e349c0088d2f0006318422d84f7070e019c390807506e6126a03acd2f00ce1c840018c61001e34ac00880371a4e0fa422d84f7062e0e1c002829909361cdc1bb87051a520e8c1fa8ee880cf003c69580110e6a0a6201bc00302ba3182008cd31001e34ac00883e71a520f7c696839308ea00960018c61023e37ac074401180ea34d40808d251a62000c63080050022019c01b8789004a122a033cd31009e34a40258236802334c42028d2f000631841c380b1015202bc6968c031a4201a40088ff102ce34cc754811f1b761b6c67e8deb1a4e3ccc28f816508b6219201bcd3100ea34d420281011a4a053c697800f1a56019c0018c61070e001433386630de61a140248c0300d200dc09c807d19a20edc0b180a5049a348417c817d09e613ec02d8d2d1a7e0e6469491ab1a4d01d6068807f1a4e34c4081807502d1040e03f8d27020234941228d2f1a62000c0818d29009e05840b4c6ab1a5905860078d2b00ce001405884fb240a1c5400ac0151961040e1c78475155501fe697800f1a56000c630832b08b601fc025804f196e34a40a18c03020605841dc8d2d08d60e4c3ef4161801e34ac18b800318c200cc19d86ef0dda0e8c2518139208a334203fc00318c201fc074810386e61fca03fcd2f020234940018c6108b60cac08180b1015202bc6968c031a423fc4699807f0dde1bd41bc8d290726193c67e846b15b101fe0078d2b062e000c630845b00660cfc19d851f076e01fc67e4103801e34ac033814f048a0c5c0018c6108b600cc33386f302060cea080c00318c234c40808d3503de03a2080c00302c234c40b4800502020fdc7908195190201ac0348bee832b003c6958d1d1a4e00146908195073a099c67e8f1b0d4e1c1c77482e0832b347411f8d2f1a4e34cc1c281951a520e4c073419586f214bc84f416180063184080815d8d5603a2080c049180634bc69684fb016234c40078d2b0006318403a81011a52058469383b902ba06520b0cd2f1a5a00146988049180601a43468d3500ea02c427d81011a52003c695831902c234cc1cd80d8832b0ee48d5416182c23c6206cc04901b1058637c870f0eb5040600280690d1a34d40b4800f1a56100405282310496348420a87130cf61cec69385b1063a0e3c34f40759a5e000c1b9837b1bd601d469440d98fe6300a03dc37507c23f0433c86ff17fd003e0018c61001e0124601806f000a040469883fd096a058c0529013026a008c00b80d900fa01ec67783cb03e60b4412588f482bb1bcc3878a3a8203012460181011a5a34bc27a83e3000631841c38c4d076e0f24693803308b60e040ae840f0e1e1bcc3928341007e12820aec101016234b2080c04918060f1c62640e98286300a068c049180501d623a811e8093000c3a4402582c6003e09c8cd08007000c65b800f05fa3b3a001c0e9004a000c0078d2d0162349c1e08049019a334427983871cf219e438a8416804b03a40678025002e007401180751a522e3c2238db880930344067802500ea34a40078d271a5e2e3c1b98381070a0122074c00f00723e9a03ac075001e0bf203ac101180601d40748cb680eb03f403a80050202300c5f185a906b6003c6938003070e2e3c24184e509d6004c06e84ff19a20574696410186b6000c767848309ca040203ac0751a560f9c00282591806003c69383bd005e0c546978377000613cc1c38bff0dee1bec3788727067a00fc24f4075800a0964601835b1d9e32dc03a851b0276489466840759a5e003c69383770006)) (q (ReplayFast.packedGroup 6 0x39bc3578e7105fa004c21e85ef002e180c2868703032e0a2a00bc2fd00fa01a41e280cd0d1201bc2208e6f0b521abc73880130afe022428184eb01ba095439f801700ee0d34152864f04a101de15687091ac501a603e85a91ce203340e4806900ee083427484eb014a14840b580178bae10ec00b420d80fa0bf41e78502839301f42d480130bde0f5c27f807d0b520f5c73786af1ce20bf40668013087a0a447ff85a9039209643fb859903f204020e4c1550bbe0b2a03ec2a91ce2033421e82fd0d0e42e410690bb064601f41128a8304c6072423e42638ee6004c5788af701be098c8f481331d8209e46ee82b484c7140c27581331d821acc42b41c985da455c0e44225807e055407382ed0ff207266ad8d6106f607246af420d863a42e20e4d181022e02f4134842a832f376c28a82508323004c4d680cd058505965a681c7147103360cb89e105fa0d2c0cb8c2d044a0a8c0b2803f1ce2037c07980cf019a0b9470b8a83095e07220b2c2a305ca08940cb8c2d087a064474d86070d1e05940678e1706a608345ad419185460b9417e834b0686065c6168013087a06440fd87cf146a177c2eb82e91be24594753419185460b940cb819110de20ec43d8849056e21b20c8c2fd05460b94112834b068630b413181910259098e0b98b48841b42bc131905b12aa04b40cf820c84c70c5c43c885d056508361068afb0922125c1318f8f07790ace4aa8410854b3afc11742a3854608940cb803f09c10a8e7388197044a30b4151877702590a8e563817110f101f600985ef00f9098e6fb8a1f215a0d8a112c2fd032e10f400a86011ce211bc1c682a70c31072615a814b0391065e0cb82fc83a3009c0e8420d8c5210443628a0b210e490a0e8c5a70a2a07420cbce7101de0d0c21e8639185a065c21d820d1171065e2d3801f00da026c3ce82b3032d08362d38343185a004c2f781f9095616640cb83b30642180c2c641918b4e06ec0c881d183f2065a0e6c029051248720e4c3971bb906c62c18778832f1654171859881d711244b440d990e6214a02bc2c113bd010e285856b0085008602b81b1041a3dec0e680db002a476465e866501d6065c0e480210b8a024404a809317921c5c18980d904c60d620e4c1cd197a3dec18383ad1c920f6c00c81c8832f32f48bb8aa50ce60c42075c46b068e45da02bc20d01d6015c0e9809b0545015e1068e9b1ef647640e68019004e065c02b8097076a0eb42cc40eb9ef6036c8ec8cbd044a00540e6801b054a08340758019003e074402b805d01262f2406c40eb802a036c7bd81cd041a476465e8225003603ac0d88e490612191c1dd40d98e2e036463a8c8518ae083c40b42e196ea18da075cc8522a203aa152c1d703b200648eb41b185a63a1410681cd054a00640118057012606c45f742a59ef607347248306854711ac01e8844841b3dec0e683070aa639220e6c01505550596618920f20ba119a0a3d1d92006089a02fc7bf2111005e0e6839e802b05d47a182a50c8a17b400a85ff0c2a15f40b2926d1bd6017c3e9805d05c2024c00c801702162d0c1518147067a0e1c7c0820c870f178c34b8bfa867b111468b8bfa85473d0c1528645074a18520b2c0150c8a17fc30a857d1e860a940b280e7054649b48bb805f0fa601741148aa5012a006419e81d3070e077463f8c77070231f2151cf43054a037c73887e882cb00547a182a50bfe191430a857d0bda059421e8e7105ea483c2a08d5282cb3d0c152856501ce0a8c1d38f4303560a940b982930d861c741d28164874f219c55a84d303950a2e8a1828905150da60d583418ad610c200ac3691e860a9432286010eb20d0400a4189835606944a640d181a227aa00acf43054a03d41d3864506d21d643008cbd0b8a0e741ca800707720054003820303110ef62cf8a408313062458d86990a2500560db81890dae2fec58d85131fa200521dcd1650b66120a1d3cf43054a037c73882a28747111468b41cd839a03d41b89159087a2ac21cfc2f501e90e1e6348c6b0702318a1bcc4450b3645821b4c6450c02160c30a435184f617f4363874b147a0a8429e843301fa367a1a0c2fd087a119c1c682f4867f16ac3e2433d98b6317c1c08c5c803b0074343433b81da2612197c68d06190c5e209887c86270aac38b8c8685ef02747f4852285eb10f423742e784f643dc16d8f8503ba1ac2170c5c50fa611aa16fc629163e1b1491642c19b5a29fa00ec023003a0d3429f42438a160d4211fc50b14d606ac2b58f70846715ac12f81a707fd08c6269820b81da072e0d582930486171c36141878b3e13341ee4175847e05d4805816d919a05b40bc88fa82eb05b447d8173102105b60ba823311e6072c46688b312121e8c452890b041605b406f823082eb242c0e588cd116608cc47985fb05b6190c3d188a502da23a4738850501be22ba0b6c5eb0bf60b6c30e84350582465407686bb0d7a0f646cd81870dca05b40ba8e1520a60bec26d85351ef10afe2fb90e682c3190c0b042bb8b4214a20fac5a703e90ad603389ee8567143456442518b4e094214cc11d1eb9099e2698bc084b314342c54233914a242c45981cb119a0964474919501da08ca12cc90b1166072c4668e9b01be3c14119c20b0d7624246cd8643056508c673888e8841722cc13d8f0506c61aec6cd86c72022) (ReplayFast.packedGroup 6 0x2e545dc85850fe64934296854916da2e240c08b90829f01fc319862b0bda18c40a780e702b204745bc848d02ce162439941678bde15cc59241598c6208a40b4812c829f020c26b85ef00fe16ac319862b0c62085c5bc8159029e059c3999031073a141c0e1416782ce17b42b287a50fde0b8c10f414f82b201fc10b8b790ba6053c6ae87ee82b301fc10b8083005a18cc31585ed023601540a787a50d1a0c34092414f80fe085c2e786330c5618c42e992410e65020e2e785d3029e38ec03f8217029e020c2f78159037e088c5d8901b163a03b44ef42238bde116c5d98b1c837f085c2e785d3037e046c23f41bf96f217bc438415982b206fc4db8b76842f17bc11141bf8b9e174c77d41599762406c01f8b46829f020c2f785cf0ba6039c102814f02b22ea401e8cff08f505662f782051762406c1c181f0810718ac282407f80fe020c06bc13d02b201545d185ed01ae229a0accba10bda17bc1dd413d8b9e17bc2e98395027a120493d80cb23a904f61cd8b9917420e541ce8b9f0b9e18cc31585ef0c62174c27d8b1d08b63c24170408380fe04f45d1814f173e05645cd8083174105665cf80e702b20dd45cc41598bde18c401e834f06aa0c7c3f983d6829f02f4287413d81ce04f45cd837f174104f6073813b17320e145d0413b8bde48c203fd2470ba2173c2f68135073a0e4c5d1807f026a0e745d187a504ae48d420e41358bda16242f686b68107020c1ca8b9902670e0407340ff867628a205cc2b502ea112405c40b1936e1cca050c53316bd01865bf8bb117222e945d68b79052e02c412083e100c101fe2af88a6805b028401685d10bda3dac03f8ecd1dae3c2c95a824d209d01fe050802d0bda17bc136807f01ae0aac07a927a81af174c6ae811b251101fe03f80a104da3dac2f685890d4a035c8c29235085e2ed41a48631051d035e01685cf0c620fea03fc0a104da3dac01685cf0bda18c401f807f01ae162407f83fb230903fe2f6858901ce17bc91a82051771035e050802d0c6618ac2f685d306da035c4ec82ab037e0c2a06bc0a104da00fc1358f6b0bda17bc28080d7055625ec5d040d7814209b407f801b1ed646141d5802d04d6140401f807f01ae17542f785d31aba041c84584d71f5e04cc16a8f7516962c9424480f680ff17b42e985650d4a087c4ec82ab00fd03fe050803f01ae00b42e885d50bda067c07f8e97209e16ac09d82ef026a0b544c2843905ba265a09dc5d10bda15943d986a4826b00fc2ea82ef227a0b5421c923f13fd035e06b80e1807e2d7206bc5ed16c502a691f89e8814302a405085450c6218cc54a8ec301ad02a62f682a9172e02842ea8cef0e11028676185ed055206dc5c285e902b202140a982db172d00b62f68581005901fe319862b0bde18c43f480f505c100b62f688a701c22e8c17f8ba7029e17b403f8b5f0ba218c410b820304d604d40508dc5010e11e45de81db248a15745c98b6f1716013429b802d01522ebc192813b0b5a2d8a09dc24501421e2c12883b70e7a0ed425184ef09c62eea09ac0e100fe085c1358ba305fe04f42e885d50c6246140438cef09da49145b7813502762e0a10bc5ed04c903862f688a724f101fe01f8b570bda229c03f85d10c62459c04381db172629040e388fe80ff174431891670b9e174c2b3807f177a16e47728ef080ff17443189167010e01fc2f785ed20ea1dbc2b382b506fa03844ac407f8c6217442d585930ace17d4319862b0bde01fc1db882d066e26dc5d58733063e0d5a03fc5671492159c31885d122ce021c03f80e1842e2e2c2f682b5035605d203fc7190ace18c42e8862b0bda0ad41be8975129e3a54070895f00fe09f44b1879901cd04f62e8863102790c1e10a8b7085231d04314878d0521098e2f385a12149031e0e38cdf21ea06d41738dd907b2097413085ad018e098a178d13513bd0ba61388d02856f1a4c0768a3711ee41e45a241f183e2277a036c06d00de34f211fc2870f25081624682b6836b1a0c311823e82af06d40ab820518190b960e3817485c7015415540578e3e015a165d10f168d0b0e5aa80f780ce03dc592426382b6098a148d05320220fc416d827b0dd61b1432c82fb210e380c057815105210b060d7816e856f124c58e406180c2394a159c0610ee1034e03080d285470184722429180c23ea2145c0611e7109e603082f084d301845f6426380c2390212ac0610c950946030866c844b0184335421180c21932106c0611c5108263978a7e828f3fec0a342078c1a2b3a0e4c7b306da1e147f4416f8b420daa0b6c40d156d01ce14986270d821d1c0394157836a081c1048d0282930dec07340dd86ee039a052c37501cd027615291de80e715ac83b4065938601cc48e406180c200fc3ff406381ea17bc6a94061813a1f6403080dd0f4d0186030809d02d9018603081a50f6d018612f880700c6018403282110d521ab4702868102f2055c36e816f05261f243e080df02923a6c052415784be018403282110d421ba43d581570f7505be13d806100ca097c0d2816e8323190c0c840dd81ba1fec00991dd100d03760bc80dc832f179c45541498c861fea06ec09d0fb10296283846b08ce1aac6da8505186219da04ec015100d026e1018605002101de02390b90292210a034c06d00de026c04e8c24802f01a4037807d0882)))) (q (q (q (ReplayFast.packedGroup 6 0x84652416b80423a3a0b4c0210579059e010921a82b300848da414f8042386a0a5c0211fd5051601087e2827b0084712413b8042302209ac021033104960108dda822300842f140e9807e000206bcf05056900065208001006d034e057820c80ef37246ca40018002034c21f879d01d2110475e80771d35034e00080e701a621a410240d380ce034c2fb803f0c161dbc35e91951649034e01f8067145203fc821400181ce00fc033800101a620dc2f9820501ae01fc305876f0e321cb45168b2481a700fc00080d300ce039c7da84d7022212345924111804200fc54e8125098603fc846859d1dfa0b3457f4001804203a408886470a0e034c033860505fa48cc73883cd1b6a037c1668001222212a41b1816b011104963028124822300fc27e80d300ce18140738a7b087a39c406f8111092604967cf84a8822328dc553910c81d3034c02c40d7807e28dc7db8b1c81a700fc069806701ce035c0888a4501d2240a088c0e70222019c06980d70c0a12a4073849311863722088c0e700ce034c06b803f11ee28dc074c5791095035e01f80d711ee15e40f840d7840a00fc34988e50af203da069c0212265031e24a80e6818743340ba40b1809e14f203fc0b1167e28c4069864313aa17ac06b807f16820b6c2fd912f04360514782407f80fe030c0b68ab716822754518895f0d2a05d203fc0b101a601fc3218b3e80ff008403f859d1a4501fe0618ab713aa2d0406381750b3a2ce45188a7702962cf40d582d70bf6231c8a0850d00fd031e5a0817501d22ce451881ab018d03d619980e681d3030c0b88ab681af030c55b40d3966a030c0bc8ab68187005459f80b1807e2ce2041c5e70b3e065c6d8884d1bc219642e48b3280f7145401181ff050e08fc0949070806f00fc56280370af601ec1b180df007e00dc73884c280f700dc01f89e8806f00fc30280b1006e01ec80881790f1a1e3c35e86d30d96229c33a8b470b4e020c91380c3201e1bf40f985f703c2462c517408383d207ec6c98a8480f7034c01f8083016200dc16d80af0c0a229c33a91a503e61ff451781e104ba0a0403d40d3807e0b6c058817909ae16ac4d1878d0d7a2d1c061c6050d4a140c20f812d033e421c77940378bee3e1401b85ab09ae159430288a70b0e1a92058c08305b617dc30482ef1f5e1db43ba86c70dd60bec11c83f105b60544050c0af013716c4370873b04a209a4026829a8107026c01f82db0a5a17dc30288a703e61ff430482ef1f5e071c3b685ad0d8e05440b880d322760a6c72b8082813714b42fb8605114e195a041c2851f8100ae3fc8605056a2a140a5809b12d2169c015407b8ce21ac41f885b102a21cec112402b94822b14015852d125901860578151041900ae2f98b570a1a018403f802b0426382436a86d90d961e5486f82bf0c7a388411a8111018601ea03fc1e90b2a16ac82387650ce101862f98f83118e1b447c283f103061fc2016d1d9244d008605080830c6618ac2f685ef0c62174c010802d01ea01846ae80b080c3008405085cf0ba64902016c0210142173c2e99241005a047403080a10ba217b407490e9114d00b605080610bda00b41ce8393213201fa016c0a1248e035a010c0a10c5604941ce80210236141c09e40218ba201840508125072a173c2f6802d0c6216042b180db0c6632f4117802100210496050808300c218cc31585ed0bde18c409280f5026a0e4c84c80b1914e02c209ac5ef024a020c2f68135114e2e8c1579115077504d603085590141049603080a10ba2173c2f6811b1746035c4538e51248d02862f68b7d0d4a04d4050868b01d3020c319862b0c6202c2050c0e7010617b4050813b16fa1a945d583811769028603080e7010617b45be909901122ebc1bd8bb4810717b43958061005a17442e786330bda18c40418395056a16040ba856301b62e248ec81a50356089c4b440838bda2ee44538061005a2e545dc85d10b9e156c06d8b8903c605d203fc8a7174501ee1f8828a80c318c4319807f00c206dc01d81bb0ba600b41528c0b0b9e11fc03f86310c6601840db803b03760634115811d024a03a2030c14f136e0284041814f0d9e037c074807f005a18cc2f6863117122ee41ce839507362ec45d68ba9042a08bc11380b5197a302c129810d16fe0534061807b176e1a34030854912f10286041802d0c6617b4318856502b2059c5c480a1134208520b3c9b7029d05660a780e901060e3c4db85ed17122ea428f8b5a81432e445dc85d10b9e17b45d6855f0141053e074808300fe173c2e9814f072a391c01686330bda17bc3188cbd01ea08bc183414f8bde053c07a8631005a18cc0ac822f010617b41834159997a053e074808300fe00b42e786330c5617b431885d3023604745b88b730e66078c480851f170e2dda074c02d0c6618c49268a910fe601fc0a7811d0236020c0ac816701d2020c2f6821482cf00b45b88b73041e001a0acc0e70b9e17b42f785d312d6256c146833316ee00f467f8480829f020c03f802d0c6617b42f78631045237ac117823d042e0c1a041c5ef0b56020c26b814f02ce40c41378083029e037c0ac812580aa01fc08d802d0c6618ac2f681251a020cba0b3c159010601fc01686330c5617b43d282e30d1a2daa0acc14f0106135c2d580e7136e056452f88d082b3053c4db802d0bda) (ReplayFast.packedGroup 6 0x39c421e847301de03c407085690c0630b409682fd00de0cac1a1814b01fe3782031c021019a30b4096815500021604453850b004200042f380b9036e14945c6874701c21d9a010ce710c02008417a81b3002a10f490782a70ef2160c2a080628043028c0c880a3002603bc078843d0366180400a8119159a047482884c11aca04247a6862d02da026417e80211e2a458c344816280433fa40098601087a30e4010814b08822ba208ec43d0c0200540518119159a0dbc3b580ef01e23fa4009816d026a057208cc0f1087a06cc3008119088245cc6b281b0823306cc30081190361028e08e81748133028c09d82f680df01ac0378098823b047432191e105f9047606f8015041e047c0de811d036e00543bc8d030aca097c33a82fd106a26aa107c01504e106f60db80f10366180400a843d022e047402d84810ef2448c0068305126106ce17e81b307361de20d9c11d0c02005417a82fd071a425a04cc0991e2904f62c48d1a825f164422d82a881f709cc0aa4065825a038403240d5825e08544538155000203ec09180d4825f0004094817502aa03ec1b482b481ab142c01b90b30569022603380d5011206cc29540ad8a1606f412140ab815a02ac63e40fb9f9200540b440cb982635541078d10808f032c15783f7008e159409e825d0bfe46dc3d28463084e0c6c12683451e2a10f4738812f01f50abe2b2813d04ba17fc8db8779087a39c46df8463173904be097814a808f011c73840658b22019209ec6a5019709741a5834307161e942b2843d0c06130473880cb1fd200a409e87b2831f063c06a42a98bce0b7a14ac00103560ad212ec39904ba05d412b8b56851f291c146c1750ad62902143ca4704bb09740ba42259b6e35ec30d81991afe140c571814908ea35c2100c24104020914112802323c90a06115822480ff090403f427d86e60d82137c37306cd039e1c480e684db0d74073426b86be039a134c40901cd09961bf80e684bb15c407342578aee039a12ac33501cd094e1c280e6849f121c073424d894613c209bc4a3026d01fe25e807e848b12fc03f4241876201fa11fc4e700fd08f6272807e825f04bc03f422b888a01fa0fec32906f104ae059812a83a3179c3d741c38bfa383a095c3e5056501b6036812a80b3135c02c41bd8c4e42ca070c1bd09aa03820dec1bd099201fa0dece6f099e02a20d9c33101cd06a620580e6800300045ad41a580021092032c00100c90666000887e8207000408140d9800203620c7c001031d05a600082c882ab00045af41458002445a0a0c001069104b60008b188253000454141238002178207fc001095d03de00081bc81d300044e140e180022c2206ac00112ed02a60008b50813b00045b1408980022c3203dc001151d01e60008a8a80cf00044f9403f80022cb201bc00112e500ae27b90f68017071c526400180ce00ac0058175007e255403c8001006e284451f8a4500f615bc70f876f0eea3ee44ff86bd0dd6048a03dc00b02ea00fc0d48a3e800300ac2d3803f000203340a2807900ce002c30288a706c60a5451483bd056e085450f4079807e00ac00080cd01fe00dc033800b02ea01e410a812d033e47ec91f4079807e00ac00080cd01fe00dc0058067056e06ca03bc7f30c9e027202cc4d9044d00ae033800b02ea00fc30281b7025a00ac02c856f011228fc591803714360ada02cc17500b2069401581b7025a002c01f86050b0200440748b2501ee2e3450d8b550939016601f8968805706dc0968c2d01d1006e12f8a128017006c0058058803700fc000800b0c0a006c20f91150021006e01f8001185a0b2c00d85a50016180c01f800106da20a42d580770eda366c5ae803f14be367426b8b4b07aa484c03f401b8016181400880790056006a03cc50d00da025404f81fd060500ae01f80010a1a0ec41278129142e38d43018168803700fc0008c2d09fa16940e182cf001614343028a9d00f6074c3d9856505860e82005c00b03f6143416886030056066414391df00360572015c50d001605541688cd9007e00041d7802b00f2085414484b08057002c0a0807f0a1a00fc00080cd234a16ac168807b01c21ecc2b288f1206213645a3400b807e00041b686030056002c10a8c2d0a1a2d745a380a9164a368424491d9067e3672054ca8505ba2902005c02b0016006c01f80010a1a1814301844506da049408880e10e62413c2b285ab0152135c8188b5c81531434301844502220db406a8484801700ac00d803f00020b4c2d3850d0c0a01fc0e880e10c060db43d9904f0aca16ac2da80a91b4240c416a84d709b246fc323800b22f21662054c03f000200ac28681d101c21ecc2b2801b033e02a2070c50d23b2074c2db87c4805700fc3fc822b0b56038401582ee8457180c28687c523b200fc000836d0ac50666088851102aa4574168815503f6066202cc60500b20042113c3d500fd05762d3822702ba08b20a2c14513f508a650e807e844b12e403f422393ee277210fc4830722140a0d9c8e5106e17cc59181a90ade3d7c3b6923f14e21b1c2de81b31c1d02a60548a44842f17ac3bd42158b520512109c56d00fd079e12a86f6833706ac2b581c703cd0086010819a841b0084236420580421fd20f9c0210a9507c60108e6083c700846a241c380420b320dfc0212211066601084b682db)) (q (ReplayFast.packedGroup 6 0x461c627403b80d631f40318ca9194e325406e8c99001a31a401d8c5d03ba05d2035c0150fe602ec327827104ea004c0fa406380d6018c64a406b810201ac9388c7c810332641328ca680d7018c64a817503c21554634406384a6329a02ac61d042e1b1c2f582db03860a42022c045009305e401740458066277a020d1c1000100ce7e380008063261c16d802f802a26aa00bc5a5002d00a631a8086803b02640178d11003a20c40ba81ab017100760178d1102ea007401481ab16b900a64f8801d800200540ba80a9006a15f40178d11003a06ac0188029008235f2018c015005e344413885e908ba3552014c0a9006a00bc6888175003a16ac0d681a3034e00a403585a709560114001804d0066352c2ca805307360e5401883d11ace35b435180c1062a0842022c001015200d42be802f0026075200ec001002a05d405480350afa00bc6888045094e27945628969095601246aa8fd903ba007400182d922b6357a024c001015200d40178d11094e25a42d3857d16ae150c0248a40808b000400a8175015200d42be802f1a2201068e58d5503ba3e3400140358ef20002017c0010152153c000802900d602a480081b7040600d46bc802f1ada00ec241904107da06ec0af822b02fe06340c581371a96000c158808104763acc35186f904fa09bc18c85371ae6397c6be402f815200bc1ca8d7a806b0004806860100523f846b98035041a477a01ac1b7040600a40548d6d00760f9c18c81bb04fa05fc0c6818b024a1bdc6a58003096639b411d9296805f137c000402980021de400a80291a2200bc13885e91aaa112428c402f800200a4054854f005e352c0ed800302ea00ce00a8d1103ba091c6aa402f802a080c0148d1101520114673818302ea00bc001804d03ba355402a839b072a2b9c0318d671ada092c01a83151abe084435181ea805f0004054854f0b4e004c0a34029802a02a47b0900101ca0104014818b000601340c68d4b02fe06dc0e68203008a339c02a839b072a359c6b6831500c600bc10886a303d6073a017cce70152011402a80630476080c04c802f0066304c641821d022e355466080af04ee11341458d5f1af20fbc0f78d7c80c703240628cc11dde320a022c099106205d4047808905a202e40d58d111c0206ec020c041008a018a05cc09910ed023e00a8099011e073a054c001002a02a42ff86170c5a18bc3f980770bb6000400a80a90bfe185c316862f00ee34443f98ad51aee09c438f80cb049e00444ac407780ee06da054c1b10001028e20185b8813b00446784089811202660868d77022604546608df91905022600a817d02090206013807d851207dc320407b802a0654174406980d227ec264807880d32c940348b1d0002273403c861f2382159416080010c8601bc4ac407984260002037c013040901b600981f080d300540bc8aac80cf03d40e54065a01a000200ac0150001017e0d48962808f0e8c760401d82ea06ac54240018022027430e82b50002007201fc2410b4a01fc12285dd03d900de0e38670800304a404e82b5095217ec0ba8123007e000453586c10d761a6c6cd8037086a089c26b877f0c76066c07d8078806f05d4254800114d61b0c38e86bb04f617ec01f86270c4618942e6851702d21182010c8f50316289200ec0e1095205a4875401784820f4a008c02100221a9401080370556008400b8011006e066400e8e710152353c0638703061d00de01b807b087a119c00e8011006e004c03b862d0531005e01b801d004210f4738801701aa180c0b6401d803a019420391150042017c023819880bf008400880650282101c01b85a90b76004c17e80691ce100de0108037000210f402f832b08d2037c033405f806e0ad402f84a880cf008415a8123000203840d7816f0b8642ca00ec02100020044879806f00f6048c00e8e7101be019c30e861f011208f4113406781c200042f386291bc21b1406b8102803b00840918065080e004421e814105fa11042d28e710152483c00e85bb08760404036806680f7008403d406f804201bc03dc07d0026005c324878280df0084156801100de036417e86af044a03cc2bf8193019e078a037c021000203dc0a28c5680d301bc1a640658102004421e806500f60bf4907801d078a0f3404c841b00d209641a6859908f2180c09a409985fa39c40088f5b069a0264009806e813300447ad834d004202a417e832b1ce210f4091843b0b3207fc033407b887a11946db808080cb02040088427004201ec15a802100fa0bf41958e7101be0044032800101c2179c3a28821011101ee010809901c201ec07440998c8e141411e8021098e0ad403dc6470a0a08f430f82fd065639c406f8065004200042f3906080df16a454081f9087608b41e4859880db1694144806d033a211c36f406781c200042f380ff040218a43a08de10db21e34081806f22f601ec20c806681030084040829502e902060088021027901be0818001031e06bc0d282dd00cd0196010812880c7304c673813f1905011e0b980a880230084031804701aa0334008404780c60bf473880df019a30b4010843d0452020430f8011017206dc88a8065017e011c60040639ce210f4031847301de03c41b6806f0aca1e9439881be80df10f403186031ce211cc07880ef0ad2033401080b9013200040318021019a) (ReplayFast.packedGroup 6 0x6616c82b1003206dc003801b12c602e4498802b1a31006e08e8bdf0196006410d89308033097c0ba400d811e000a005c62f0c5a476401082491d2e04da004c0110181001e25380ea800b0454042400381ae18b43178003000a47640038021022e1ae40044007800647640328091000e0034005824f01b61fcc0ab89628017000c04891d9001635340dc915080170224032800312c6031c00581751262246c17382db09b235841158166801b00444ac80110182000c0e080350aca05d451581e51399001e06b8003018e007c0ac862d23b200d418085dd0b290016049809f000600d40ec81d301463ab2001c00502ea001c00f8003022a00d42b28065002227ec005839d072a0e6c00c801c800f001408a809301ae18b43f9926f000e3c0c3484005800a00440328175000600d41ce801d07360e5400f800d0aca27ec005801980322c141db816509f6355c6b48d6f016602da00cc0d102ea006c0d58018803718740688013003302bc02a8a4080272b4c1ee850b13d5001600680d70c5a1fcc00280070d2218bc03b4007836e004403280d70c5a00d40c2801d000e1fcc339801305e1001e0d4805f000e02040ba825f1aa1004e0ba80e3031204cc686400581ae18b40328011006a031c3f9806b030a49bc8bb803d000a1794083916307ae0d3a006c0d7001a045c00c400d82ea003400181c70132006c006800b0bf2008c12d803500160ac416c8eb11dba358437180130cb5008e0ba800d0006071c00f80f10122021442a8a02803705d40068003038e019451c401389ae136427a822b003a0e4406f400d82ea007c5ab801f04b6002c05489eb0356337c523400b82ea003400d801f022a045c04880d7002618b4011800300162d82011c6b91e75006e0ba8029002227c45978b5d035603d4689809d1ad1003601180d50146031404680cb002218bc316800d0035008e5b08175004e076c06b862f0c5a008401140298022019400640278016000a011c1b702a601ea00fc0a301a9006e6ab87f300ee344c11784490239006605d864f0fe6048a006cb53049e2cba003c23703522c72002c0bd0022006c0068007028602f40088005003600340038093016a009c00c801f051200a404b813917f2008c1b883a303e5008e05e800d016a00440138c33184e03741108c20801b025404980050046003404980b5017a0014008801b004e006400f8289006600a404b837103e603a403e81b70746047c36b4023804e006400f82890046042c063811b011a18bc02381350201006e011801901f1003600680bd003603a4064401b804e016a006c0230022006405e803301f202d405d8057016a006c05280a701f60384028800c80af04cc0a484fb004600644ef8b1d01f2015c07680511921015e58e805701da31e463282f9052e021a02bcbe1028630da006c00d187a050c5f2400d801a31ac0a18c06801b003400dcc290286326a006c3e104f1001602b8093012a02ac0148011016a02f405380270046006402e808b000a046c11080f7001a006c07980ff000e050c60d40ff826632340a18c1c81e732240a18c1680370434079801b0a0e040c1278d8d198e34ec134827881ef0324079801b01c2093c283810281c3325c0a18c22819303246c48d8b014a3612064c0c91b0e03746c140c9826605246c0408b81ae015e0148011016a02ec05e80270c5a18bc06580cd054a27ec00e822109a219cc04582090c4218a43628057035205d405f894f01fe098c5804029806a025c013801900ba046c01483710076032c06485e4805300a401a80e90046004400280b501260314067813117e203dc5fd40298032008c0498027003e0a2401480c51fd2033c088862f024a0382014c0e9012a009c00c801f0512008c1e881ff00520b12096c423006503fe09680ff1445049604983a281ef049412780f2803703cc07a80f6802b005400d4047802a011a08fc015023d04de00a8832825b00541114129802a081a000cda3000104960b08000810b00540424123802a16fa08ec0150ce9046600a87ec822f00542a24115802a3b0a084c0150431041600a8af88207005425d4101802a0bca07fc01513ed03ee00a85c081ef00543fc40f3802a27e2078c015239503be8db800081d3005489140e59c460002070c0151d81037e820800081b3415c00040d79e9a000206acd590001033e30a8000819b184c00040cb8c860002064c60f0001031e3008000818b17fc00040c1802a2ab205fc015154102e600a82ec815f005456240ab802a0baa054c0151595028e2be8000813300545094091802a09c2047c015054d023630b8000811300544a14087802a283a040c0151579018e00a8ace80771d640004007802200740318ca90102326401d85c5023630ec0a687f3000e304463e804f00a231a411a8cf118ba07740c0826b0cf9014601e926b00a1020601d806b863a016e00882208077000400e80631952329c64a80dd19320034634806b18fa08d43f9800701560134308803b00ba016c08d8095187605340408327064a327455980871956151c051408799760fac32e8c710caa080c0b58c5c8103000400e80631952329c64a805d023630ec02d80970126024408680dd19320034634806b18fa08d43f98007015618446d78371195614b40c08c5d036e40040dd814f041a02340fe83a30aae))) (q (q (ReplayFast.packedGroup 6 0xc2b2861d000e3424009800101ea093c6f08d0513be13141a78033078a08f4140401380220024017801b00ea02440db80071a12187400b8509000615942c1801313f6115c5298d0480370024001806e802f00444e6400f81460022006c01100d1002e00d8078801300240138049001300440068175005a00240608015145500260048025001a05d4016801500820202004c00b09960034004819f005a003c00e8a20801f003c0168009001a067c30e80210939002e007800d0076002c265802d02ea18742fd801514d61b0435d86c50d36366c0cb819b017e02a428680591cfe44aa007c1b7001100365208009033e279484386bb0d8e02bc13d81750012067c01682db21ea337c6ec90f722760fc411c8261029a026a004c011001a002401587a5005a18740ba8257001e000407289fb006a002c00b801f013202240828038803f05d4016861d04c60054498401780220034015817504ae003c00087a501ca00d400589fb001200b430e802f04c6246a007c1750ad600b414789eb002a02a2006c00d018a03bc08c400d82ea002401689e514822d5c13d8005006d002600480af0022002401580310bd600b430e8175002e026453582570ad61b1470280a901ca27ec0cb8651017e04240824009807a00b416c82db0012168400f4009802200ac006802d05b600f4147817504ae00043178031035603140778017051a002451589fb0f4a1874154812f0656434c881800f058e1f5c01a403d805a0b6c5204035801a014c0e44031806200b2015c041002200b401a8b1d13be28e404080ed005500d6008806902ea01244fd802d0c3a00d43c681190582061c0bc820b0132022405f80510212005a01ac01109a200b430e89fb0e821af40ba804902322f7c08c85a114d6007a016c04116a605e4031402b85b63c1435d86bd1b361b1c3729053202239cc17d800507e208e40ad80a08053004459740278082277a00bc01702ee44da012c0411471008e12b80668033031c739901101fa386200bc129013100560d590f505b6001453581ab05ce1aec66f83f10d8e054411c80a0801318745238009148205d412b89870356469404881b7002224c451580150582342407a84590a55002606280a3019e18b401680a321f100160028a41013205d400485ab130e06ac00b8a03003224c404881b7002a1ec411940198956169c16881fb0052215200bc1ab00e2231c59080210031002629680090b06001400485650c3a05d41c8838d1482261c0d580171262004404881b7002a010c0568a2b08b2342200bc61d002228ac1b28a21002e0084262836a801305d4011856b0011008e0028a40801301040088175000a18744fd8043147224c44c3818707ba00845104005800a00240174005800a00240ba869d13c9001600485ab0046246c25589e50b4e0b6c296817501a2075c2b58d39000a02e416884ac804700244f281750a16159416d85f9038e008c025804f1701008e01181c705b6009c012829a8053001447a402581fa179c2858025050a071c2b282db0b5a16bc2fc8011005214f43a687550ea61d443a787190dd61c043c882fb202209840a8828b09ae0944087811302f61cf426e81d10f5a04ac58e821f01cd00a607e835b0906135c7c281710515009e2f3850b004600941428283038e159416d80090b5a16bc2fc86c90d9a196436587430ea21e54373857520220bec1308151008a0e7413682a3035a095429340258bf218743b486c92275008e28583c305b616b42d785f90866172c01181c722761ac436684d70ea248f42ba40238b96159416d85f900460a7c36680270ea20134058402388660f0c02580fd1c3200aa004c5ad0b5e17e430e85eb04f600d4285803d004a15941e1800905b6008c02681c7004e39cc07e802b0052135c3728769086611fa004c035001206d40ba4009801210cc01283c30aca00f401a850b04f617e430e85ab086a01541ad853708f612041a8823d01fa1aec15086590f2a015c01f805080af09ec4de84511e0901562b2850b04f617e4172853d0eaa196401f829c804b0b9401240518022030419b80bf010201643af404783be421a012c03d006a09ec2f585ad0b5e18740238e0300460f6436486cb0d7a421c28e8024808f00f401a827b0bf218742d580110182010401f8081053a1ac402c86c90ca602fa01fc2d501122154094403d806a09ec2f5861d211216840d786c10d7638143a386c705720aec7648433065614c4701865108a611940604035815e0b6c01a827b018500d613d85ad0b5e05d405782db05ce44ec36486cb02a21af436986e7210e0bec0cf81a104c2047401a87fd007a2a1201ac5ab006900f623b920c806b3f6442a8cf903f602142ef8838805300a417d402b9f0a00a60a680d2804f196436587950dce385403082fa8047142c13d82db0bf20a7435881510d921b3436586bd0ea21b9c535853d05f6013c0694003819a000a010c0990f9a05d42ce89870356008450182d922821d8c0bc81e90242049c51c824100fe04b42cb803f047e213a010c0990b3a0b4406c81791471007e59b89310212280a00ec59f066e1874154401b8992032c30f801b003a03d40ba898713e2095c16d85fb0106098c4e0806d123500764f2801b886a1324065801b14822d7410d9194803703d413381750416159414380c501dd) (ReplayFast.packedGroup 3 0x10cc00c8b5c800f00242b2800102ea001c0064005800202bc0ba80050012004406085650146001e07a8230800b02a4001c005015e001c00280090aca05d40018a40800f2d74002c011000a030400381750ad6000c51540078052001600080ed000205d400381ab0682004c2b581ab0ac2142c31187a900460a4c19683390d7629342fc80050bd609fc21b85cc802706ac03940058f1a1d34002863b0a7214ec1f6804f038a079c13e4007800205d4285856b0356011c0da81c7035615ac13d84551f3500060008174800700140e382db20a619c43c785c9075100064f289f10022005c00d8509012206dc01780750012)) (q (ReplayFast.packedGroup 1 0x4002817516ae0054523400980062d82003c011000e01a4002800114820024127800b168d00260088069232a1b0c38e86bb0d8e366c07684d308be) (ReplayFast.packedGroup 0 0x1c00780030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27676 : (runProg 6 (evenMask 217) (s27676,get4 s27676 0) p27676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h68 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,(R Z5426 u91 91),Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z6957,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z298 u78 78),(R (R Z5057 u84 84) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7131 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3456⟩,⟨⟨(R Z515 u43 43),(R (R Z5181 u84 84) u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1639,(R (R (R Z5740 u56 56) u114 114) u120 120),Z1639,Z1639⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7502 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),(R (R Z5319 u90 90) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6226,Z1829,Z1829⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7769,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4785 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1118,Z1118⟩,⟨Z2069,Z7011,Z2069,Z2069⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5080 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5605 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2268,Z7160,Z2268,Z2268⟩,Z3519⟩,⟨⟨Z599,(R Z5208 u91 91),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5773 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z7578 u28 28),Z2579,Z2579⟩,Z3725⟩,⟨⟨Z866,(R Z5342 u90 90),Z866,Z866⟩,⟨Z1871,(R (R Z6554 u28 28) u108 108),Z1871,Z1871⟩,(R u62 Z2790 62),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z7055,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3235 u64 64)⟩,⟨⟨Z387,(R Z5113 u84 84),Z387,Z387⟩,⟨Z1487,(R Z5637 u127 127),Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z7252 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3568⟩,⟨⟨(R u14 Z659 14),(R Z5241 u114 114),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1738,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1738,Z1738⟩,⟨Z2642,Z7620,Z2642,Z2642⟩,Z3763⟩,⟨⟨Z917,(R (R (R Z5370 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,(R u57 Z2941 57),(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4858 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5520 u127 127),Z1199,Z1199⟩,⟨Z2161,(R Z7097 u28 28),Z2161,Z2161⟩,Z3375⟩,⟨⟨(R u14 Z441 14),(R (R Z5147 u84 84) u127 127),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1574,(R Z5692 u127 127),Z1574,Z1574⟩,⟨(R Z2426 u43 43),(R Z7349 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5292 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2664,(R (R Z7737 u28 28) u108 108),Z2664,Z2664⟩,Z3824⟩,⟨⟨Z977,(R Z5401 u90 90),Z977,Z977⟩,⟨(R u7 Z1984 7),Z6910,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4724 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z5432 u91 91),Z1082,Z1082⟩,⟨Z2035,(R Z6972 u28 28),Z2035,Z2035⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z5062 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),(R (R Z5578 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z7137,Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1654,(R (R Z5750 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2507,(R Z7518 u108 108),Z2507,Z2507⟩,Z3675⟩,⟨⟨(R u1 Z827 1),(R (R Z5325 u90 90) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1843 u4 4),(R Z6386 u108 108),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7778 u108 108),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4789 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1125,(R (R Z5467 u91 91) u114 114),Z1125,Z1125⟩,⟨Z2078,(R Z7018 u108 108),Z2078,Z2078⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5610,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2316,Z7165,Z2316,Z2316⟩,Z3530⟩,⟨⟨Z625,(R Z5214 u91 91),Z625,Z625⟩,⟨(R u65 Z1703 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z7590 u28 28),Z2585,Z2585⟩,Z3732⟩,⟨⟨Z878,(R Z5347 u90 90),Z878,Z878⟩,⟨(R Z1897 u53 53),(R Z6614 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z2818 126),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4823 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R (R Z5502 u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7060,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z5121 u84 84) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u125 125),(R (R Z5642 u114 114) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7308,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3574⟩,⟨⟨Z705,Z5258,Z705,Z705⟩,⟨Z1751,(R Z5841 u114 114),Z1751,Z1751⟩,⟨Z2646,(R Z7646 u28 28),Z2646,Z2646⟩,Z3783⟩,⟨⟨Z938,(R Z5375 u90 90),Z938,Z938⟩,⟨Z1957,Z6890,Z1957,Z1957⟩,(R u57 Z2946 57),(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5539 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2187 u110 110),Z7102,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3386⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1582,(R (R Z5699 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u107 Z2432 107),(R (R Z7358 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z6031,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2669,(R (R Z7744 u28 28) u108 108),Z2669,Z2669⟩,Z3835⟩,⟨⟨Z1023,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6919,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z5437 u91 91) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2053 u56 56),(R Z6995 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3106⟩,⟨⟨(R u71 Z318 71),(R Z5068 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),Z5588,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2258,Z7145,Z2258,Z2258⟩,Z3500⟩,⟨⟨Z550,(R Z5197 u90 90),Z550,Z550⟩,⟨(R Z1658 u80 80),(R Z5762 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),(R Z7526 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨(R u65 Z847 65),(R Z5330 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R Z6434 u108 108),Z1850,Z1850⟩,(R u117 Z2764 117),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z7026,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1447,(R Z5616 u127 127),Z1447,Z1447⟩,⟨Z2332,Z7182,Z2332,Z2332⟩,Z3546⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1724,(R Z5788 u127 127),Z1724,Z1724⟩,⟨Z2620,(R Z7594 u28 28),Z2620,Z2620⟩,Z3739⟩,⟨⟨Z885,(R Z5353 u90 90),Z885,Z885⟩,⟨(R u117 Z1905 117),(R Z6674 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2848 u53 53) u56 56),(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4835 u56 56) u120 120),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u71 Z1169 71),Z5509,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z7064 u108 108),Z2140,Z2140⟩,Z3323⟩,⟨⟨(R u65 Z422 65),(R Z5133 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R Z5652 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2365 62),(R Z7322 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5267 u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,(R (R Z5850 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2651,(R Z7689 u28 28),Z2651,Z2651⟩,Z3789⟩,⟨⟨Z956,(R (R Z5381 u90 90) u127 127),Z956,Z956⟩,⟨Z1966,Z6894,Z1966,Z1966⟩,(R u121 Z2951 121),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4886 u56 56) u120 120),Z247,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5545 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),Z7112,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3424⟩,⟨⟨Z481,(R Z5167 u84 84),Z481,Z481⟩,⟨(R Z1603 u127 127),(R Z5711 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2451 u127 127),Z7377,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3633⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5306 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1814 u67 67),Z6114,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2676,(R Z7752 u28 28),Z2676,Z2676⟩,Z3860⟩,⟨⟨(R Z1049 u53 53),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z6923,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1105,Z1105⟩,⟨Z2057,Z7003,Z2057,Z2057⟩,(R Z3121 u108 108)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1360,Z5598,Z1360,Z1360⟩,⟨Z2262,Z7153,Z2262,Z2262⟩,Z3506⟩,⟨⟨Z575,(R Z5203 u90 90),Z575,Z575⟩,⟨(R u1 Z1672 1),(R Z5768 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2567,(R Z7535 u108 108),Z2567,Z2567⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z6538 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R u117 Z2770 117) u125 125),(R Z3992 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4800 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1139 7),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z7047,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3231⟩,⟨⟨(R u71 Z364 71),(R Z5105 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),Z5630,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7221,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3551⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5227,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1732,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1732,Z1732⟩,⟨Z2634,Z7603,Z2634,Z2634⟩,Z3754⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5363 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1925,(R Z6694 u108 108),Z1925,Z1925⟩,(R (R Z2876 u120 120) u127 127),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R Z4846 u56 56) u120 120),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u71 Z1175 71),Z5514,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z7086,Z2149,Z2149⟩,Z3339⟩,⟨⟨(R u65 Z430 65),(R Z5141 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5666 u114 114),Z1557,Z1557⟩,⟨Z2404,(R Z7333 u28 28),Z2404,Z2404⟩,Z3596⟩,⟨⟨(R u7 Z722 7),(R (R Z5274 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u114 114),(R (R Z5856 u114 114) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2660,Z7699,Z2660,Z2660⟩,Z3818⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5396 u90 90) u127 127),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1975 u110 110),Z6898,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2956 121),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,(R Z4892 u114 114),Z292,Z292⟩,⟨Z1235,(R Z5565 u127 127),Z1235,Z1235⟩,⟨(R u107 Z2235 107),Z7121,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3430⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5173 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u16 Z1614 16),(R Z5732 u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2463 16),Z7386,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3645⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5313 u90 90) u91 91),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1821,(R Z6154 u108 108),Z1821,Z1821⟩,⟨Z2686,(R Z7760 u28 28),Z2686,Z2686⟩,Z3868⟩,⟨⟨(R u117 Z1056 117),(R Z5421 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),Z6927,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3029 57),(R Z4652 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4697 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z6961 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5058 u84 84) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R Z5571 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7132 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3458⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1641,(R (R Z5742 u114 114) u127 127),Z1641,Z1641⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7512 u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R (R Z5320 u90 90) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6286,Z1830,Z1830⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7771,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4786 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5463 u91 91) u127 127),Z1119,Z1119⟩,⟨Z2071,(R Z7012 u108 108),Z2071,Z2071⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z5081 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),Z5606,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z7161,Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u14 Z602 14),(R Z5209 u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1695 65),(R Z5774 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z7582,Z2581,Z2581⟩,Z3726⟩,⟨⟨Z868,(R Z5344 u90 90),Z868,Z868⟩,⟨Z1893,(R Z6562 u28 28),Z1893,Z1893⟩,(R u62 Z2792 62),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4815,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z5497 u91 91) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z7056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),(R Z5115 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R Z5638 u114 114),Z1490,Z1490⟩,⟨(R u62 Z2351 62),(R Z7255 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3569⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5244 u56 56) u120 120),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1740,(R Z5837 u127 127),Z1740,Z1740⟩,⟨Z2643,Z7622,Z2643,Z2643⟩,Z3776⟩,⟨⟨Z919,(R Z5371 u90 90),Z919,Z919⟩,⟨Z1950,Z6887,Z1950,Z1950⟩,(R u57 Z2942 57),(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R (R Z5529 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2162,Z7099,Z2162,Z2162⟩,Z3382⟩,⟨⟨(R u14 Z446 14),(R Z5150 u84 84),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1578,(R Z5693 u114 114),Z1578,Z1578⟩,⟨(R Z2427 u43 43),(R Z7353 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R (R Z5295 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1788,Z1788⟩,⟨Z2665,(R Z7739 u28 28),Z2665,Z2665⟩,Z3825⟩,⟨⟨Z983,(R (R Z5402 u90 90) u127 127),Z983,Z983⟩,⟨(R u7 Z1986 7),Z6911,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4751 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1083,(R Z5433 u91 91),Z1083,Z1083⟩,⟨Z2041,Z6976,Z2041,Z2041⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z5063 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5584 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2255,Z7139,Z2255,Z2255⟩,Z3489⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z1655 u80 80),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),(R Z7522 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z6394,Z1845,Z1845⟩,⟨(R u117 Z2746 117),(R Z7787 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3881⟩⟩,⟨⟨⟨Z35,(R Z4791 u90 90),Z35,Z35⟩,⟨Z1126,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z7022,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5088 u84 84) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5611 u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2318,Z7166,Z2318,Z2318⟩,Z3531⟩,⟨⟨Z638,(R Z5215 u91 91),Z638,Z638⟩,⟨Z1712,(R Z5782 u127 127),Z1712,Z1712⟩,⟨Z2586,(R Z7591 u28 28),Z2586,Z2586⟩,Z3733⟩,⟨⟨Z879,(R (R (R Z5349 u56 56) u90 90) u120 120),Z879,Z879⟩,⟨Z1899,Z6622,Z1899,Z1899⟩,Z2825,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4825 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7061,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R Z5122 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R (R Z5644 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2360 62),Z7309,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3575⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5261,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1753,(R (R Z5842 u114 114) u127 127),Z1753,Z1753⟩,⟨Z2647,(R Z7647 u28 28),Z2647,Z2647⟩,Z3784⟩,⟨⟨Z940,(R (R Z5376 u90 90) u114 114),Z940,Z940⟩,⟨Z1960,(R Z6891 u28 28),Z1960,Z1960⟩,(R u57 Z2947 57),(R (R Z4348 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5541 u127 127),Z1210,Z1210⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7103 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3388⟩,⟨⟨Z456,(R (R Z5156 u84 84) u127 127),Z456,Z456⟩,⟨(R Z1600 u91 91),(R (R Z5705 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2434 107),Z7364,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3619⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z5301 u114 114),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1797,Z6046,Z1797,Z1797⟩,⟨Z2670,(R Z7748 u28 28),Z2670,Z2670⟩,Z3854⟩,⟨⟨Z1044,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2972 57) 62),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4768 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),(R Z6996 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3115⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5590,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,Z7146,Z2259,Z2259⟩,Z3501⟩,⟨⟨(R u16 Z553 16),(R Z5198 u90 90),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1659,(R (R Z5765 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7527 u28 28) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5332 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z6442,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R u117 Z2766 117) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4797 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5486 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z7027 u108 108),Z2083,Z2083⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5625,Z1461,Z1461⟩,⟨Z2334,(R Z7184 u108 108),Z2334,Z2334⟩,Z3547⟩,⟨⟨(R Z647 u78 78),(R Z5220 u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1726,(R Z5817 u114 114),Z1726,Z1726⟩,⟨Z2623,(R Z7595 u28 28),Z2623,Z2623⟩,Z3741⟩,⟨⟨Z887,(R Z5356 u90 90),Z887,Z887⟩,⟨(R u117 Z1911 117),Z6678,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2850 u56 56),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4836,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u71 Z1171 71),Z5510,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2141,Z7083,Z2141,Z2141⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z5655,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7326,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3591⟩,⟨⟨(R u7 Z716 7),Z5269,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u114 114),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2656,(R Z7691 u28 28),Z2656,Z2656⟩,Z3791⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5390 u90 90),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1971 u110 110),Z6895,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2952 121),(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4887,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5548 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R Z7114 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3425⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5714 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2454,(R Z7379 u108 108),Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5310 u56 56) u120 120),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨Z2680,(R Z7754 u28 28),Z2680,Z2680⟩,Z3861⟩,⟨⟨Z1051,(R (R Z5417 u90 90) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6924,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3019 57),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4778 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,(R (R Z5453 u91 91) u127 127),Z1110,Z1110⟩,⟨Z2058,Z7004,Z2058,Z2058⟩,(R Z3123 u108 108)⟩,⟨⟨(R u71 Z325 71),(R (R Z5075 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1362 u28 28),Z5600,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u43 43),(R Z7154 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3512⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1675 1),Z5769,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2572,Z7559,Z2572,Z2572⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R (R Z5339 u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1860 68),(R Z6542 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u117 Z2771 117) u125 125),Z4000⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4807 u91 91) u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1141 7),(R Z5492 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z7048,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5107 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1479,(R Z5631 u127 127),Z1479,Z1479⟩,⟨(R (R Z2344 u110 110) u125 125),Z7232,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3563⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5232 u56 56) u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1734,(R (R Z5827 u114 114) u127 127),Z1734,Z1734⟩,⟨Z2635,(R Z7608 u108 108),Z2635,Z2635⟩,Z3756⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5365 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1928,Z6702,Z1928,Z1928⟩,(R u57 Z2938 57),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4853 u114 114),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1182,(R Z5515 u114 114),Z1182,Z1182⟩,⟨Z2151,Z7087,Z2151,Z2151⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R (R Z5142 u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R (R Z5669 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2415,Z7337,Z2415,Z2415⟩,Z3608⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1765,Z1765⟩,⟨Z2661,(R Z7734 u28 28),Z2661,Z2661⟩,Z3821⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5397 u90 90) u114 114),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1976 u110 110),Z6899,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2957 121),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4893 u114 114) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5566 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7122,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3443⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5735 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u16 Z2472 16),Z7387,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3647⟩,⟨⟨(R u16 Z777 16),(R (R Z5314 u90 90) u91 91),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1823,Z6162,Z1823,Z1823⟩,⟨(R Z2689 u56 56),(R Z7761 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3873⟩,⟨⟨(R u117 Z1058 117),(R Z5423 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),(R Z6928 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3031 57),(R (R Z4663 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4699 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5429 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6965,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨(R u7 Z305 7),(R Z5060 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2241 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3469⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1643,(R (R Z5744 u56 56) u120 120),Z1643,Z1643⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z7514,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z6362 u28 28),Z1832,Z1832⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7772 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4787 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R Z5465 u91 91),Z1123,Z1123⟩,⟨Z2074,Z7016,Z2074,Z2074⟩,(R u62 Z3188 62)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1439,(R Z5607 u127 127),Z1439,Z1439⟩,⟨Z2310,Z7162,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u14 Z605 14),(R Z5211 u91 91),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1698 65),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z7588 u28 28),Z2582,Z2582⟩,Z3727⟩,⟨⟨Z875,(R Z5345 u90 90),Z875,Z875⟩,⟨(R Z1894 u53 53),(R Z6586 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R u117 Z2806 117) 126),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z392 1),(R Z5116 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),(R (R (R Z5640 u56 56) u114 114) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2354 62),Z7259,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3570⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5245,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1743,(R Z5838 u114 114),Z1743,Z1743⟩,⟨Z2644,(R Z7633 u28 28),Z2644,Z2644⟩,Z3778⟩,⟨⟨Z921,(R (R Z5372 u90 90) u127 127),Z921,Z921⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,(R u57 Z2944 57),(R Z4337 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z5535,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7100,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3384⟩,⟨⟨(R u14 Z447 14),(R (R Z5151 u84 84) u114 114),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1579,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1579,Z1579⟩,⟨(R u107 Z2428 107),(R Z7356 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3615⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),Z6029,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,(R Z7742 u28 28),Z2666,Z2666⟩,Z3830⟩,⟨⟨(R Z992 u28 28),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R Z6913 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4752 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1086,(R Z5435 u91 91),Z1086,Z1086⟩,⟨(R Z2051 u56 56),(R Z6982 u28 28),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z5066 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,(R Z7141 u108 108),Z2256,Z2256⟩,Z3491⟩,⟨⟨Z546,(R (R Z5193 u90 90) u91 91),Z546,Z546⟩,⟨(R Z1656 u80 80),(R Z5752 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7523 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z5327 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,Z6395,Z1847,Z1847⟩,⟨(R u117 Z2758 117),(R Z7808 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4792 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5471 u91 91),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R Z7023 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5092 u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5614 u56 56) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2319,Z7172,Z2319,Z2319⟩,Z3533⟩,⟨⟨Z641,(R (R Z5216 u91 91) u114 114),Z641,Z641⟩,⟨Z1720,(R (R Z5786 u56 56) u120 120),Z1720,Z1720⟩,⟨Z2613,(R Z7592 u28 28),Z2613,Z2613⟩,Z3735⟩,⟨⟨Z880,(R Z5350 u90 90),Z880,Z880⟩,⟨Z1902,(R Z6638 u108 108),Z1902,Z1902⟩,Z2842,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7062,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R (R Z5650 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2362 62),Z7314,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3577⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5262 u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1756,(R (R Z5844 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2648,(R (R Z7648 u28 28) u108 108),Z2648,Z2648⟩,Z3786⟩,⟨⟨Z942,(R (R (R Z5379 u56 56) u90 90) u120 120),Z942,Z942⟩,⟨Z1962,Z6892,Z1962,Z1962⟩,(R u57 Z2948 57),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4877 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z5543,Z1222,Z1222⟩,⟨(R u107 Z2226 107),Z7107,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390⟩,⟨⟨(R u14 Z459 14),(R Z5165 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2438 107),(R Z7366 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z5302 u114 114) u127 127),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1799 107),(R Z6086 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2674,(R Z7749 u28 28),Z2674,Z2674⟩,Z3858⟩,⟨⟨(R Z1046 u53 53),(R (R Z5411 u90 90) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z6921,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4568 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R Z5441 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z6997 u28 28) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u71 Z321 71),(R Z5071 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1353,(R Z5592 u114 114),Z1353,Z1353⟩,⟨Z2260,Z7147,Z2260,Z2260⟩,Z3503⟩,⟨⟨(R u16 Z559 16),(R Z5201 u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7529 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R Z5333 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z6518 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R u117 Z2767 117) u125 125),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4798 u90 90) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R Z5487 u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7037,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5100 u84 84) u91 91),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1469 u30 30),(R Z5626 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z7205 u28 28),Z2336,Z2336⟩,Z3548⟩,⟨⟨(R Z649 u78 78),(R (R Z5221 u91 91) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1728,(R (R Z5820 u56 56) u120 120),Z1728,Z1728⟩,⟨Z2626,(R Z7596 u28 28),Z2626,Z2626⟩,Z3750⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,Z6682,Z1919,Z1919⟩,(R u117 Z2863 117),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4837 u127 127),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u71 Z1172 71),Z5511,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z7084,Z2145,Z2145⟩,Z3328⟩,⟨⟨(R u65 Z427 65),(R Z5138 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z5657 u114 114),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7328 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3593⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u114 114),(R Z5852 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,(R Z7692 u28 28),Z2658,Z2658⟩,Z3792⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1972 u110 110),Z6896,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2953 121),Z4429⟩⟩,⟨⟨⟨Z270,(R Z4888 u127 127),Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5550 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),(R Z7118 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3427⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5171 u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5726 u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2459,Z7383,Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1819,(R Z6130 u28 28),Z1819,Z1819⟩,⟨Z2681,(R Z7757 u28 28),Z2681,Z2681⟩,Z3864⟩,⟨⟨(R u117 Z1053 117),(R Z5418 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z6925,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57),(R (R Z4640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4781 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5456 u91 91),Z1114,Z1114⟩,⟨Z2061,(R Z7005 u108 108),Z2061,Z2061⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z5077 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5601,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2265 u43 43),Z7158,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3515⟩,⟨⟨(R u68 Z586 68),(R Z5206 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,(R Z7568 u28 28),Z2573,Z2573⟩,Z3713⟩,⟨⟨Z859,(R Z5340 u90 90),Z859,Z859⟩,⟨(R u68 Z1863 68),(R Z6546 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2772,Z4012⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1143 7),(R (R Z5493 u91 91) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7049 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5109 u84 84) u114 114),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1481,(R (R Z5635 u56 56) u120 120),Z1481,Z1481⟩,⟨(R (R Z2345 u110 110) u125 125),Z7242,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z5233,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1735,(R (R Z5829 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2637,Z7612,Z2637,Z2637⟩,Z3757⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5366 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1931,Z6710,Z1931,Z1931⟩,(R u57 Z2939 57),(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4856 u56 56) u120 120),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z1187,(R (R Z5518 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2157,Z7090,Z2157,Z2157⟩,Z3372⟩,⟨⟨Z436,(R Z5143 u84 84),Z436,Z436⟩,⟨Z1566,(R (R Z5684 u56 56) u120 120),Z1566,Z1566⟩,⟨(R Z2423 u43 43),(R Z7339 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3609⟩,⟨⟨(R u7 Z725 7),(R Z5276 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z1768,Z1768⟩,⟨Z2662,(R Z7735 u28 28),Z2662,Z2662⟩,Z3822⟩,⟨⟨Z971,(R Z5398 u90 90),Z971,Z971⟩,⟨Z1977,Z6900,Z1977,Z1977⟩,(R u121 Z2961 121),Z4469⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z4895 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1242 57),Z5567,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7123,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3449⟩,⟨⟨Z493,(R (R Z5178 u84 84) u114 114),Z493,Z493⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨(R Z2475 u64 64),(R Z7491 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3649⟩,⟨⟨(R u16 Z783 16),(R (R Z5316 u90 90) u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1824,Z6178,Z1824,Z1824⟩,⟨Z2700,(R Z7762 u28 28),Z2700,Z2700⟩,Z3874⟩,⟨⟨(R u117 Z1064 117),(R Z5424 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R Z6949 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57),(R (R (R Z4681 u56 56) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4723 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R (R Z5430 u91 91) u127 127),Z1079,Z1079⟩,⟨Z2030,(R Z6967 u108 108),Z2030,Z2030⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z5061 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R (R Z5576 u114 114) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z7135 u28 28),Z2253,Z2253⟩,Z3471⟩,⟨⟨(R u107 Z523 107),(R (R Z5186 u84 84) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1653 u80 80),(R Z5746 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z7515,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3670⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,Z6382,Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),Z7777,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4788 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5466 u91 91),Z1124,Z1124⟩,⟨(R Z2077 u120 120),Z7017,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u62 Z3191 62)⟩,⟨⟨Z334,(R (R Z5086 u84 84) u90 90),Z334,Z334⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5609,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2313,(R Z7163 u108 108),Z2313,Z2313⟩,Z3525⟩,⟨⟨(R u14 Z609 14),(R Z5212 u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1700 65),(R (R Z5778 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,(R Z7589 u28 28),Z2584,Z2584⟩,Z3729⟩,⟨⟨Z877,(R (R Z5346 u90 90) u114 114),Z877,Z877⟩,⟨(R Z1895 u53 53),Z6594,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7059,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z396 1),(R Z5117 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1496 u125 125),(R Z5641 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2356 62),(R Z7268 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3572⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5255 u56 56) u120 120),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1749,(R (R (R Z5840 u56 56) u114 114) u120 120),Z1749,Z1749⟩,⟨Z2645,Z7637,Z2645,Z2645⟩,Z3780⟩,⟨⟨Z926,(R Z5374 u90 90),Z926,Z926⟩,⟨Z1954,Z6889,Z1954,Z1954⟩,(R u57 Z2945 57),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4865 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5536 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7101,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3385⟩,⟨⟨(R u14 Z452 14),(R Z5152 u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1581,(R Z5696 u114 114),Z1581,Z1581⟩,⟨Z2431,(R Z7357 u28 28),Z2431,Z2431⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R Z5297 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),Z6030,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,(R Z7743 u28 28),Z2668,Z2668⟩,Z3833⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5406 u90 90) u114 114),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1990 7),Z6918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4532 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4762 u84 84) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5436 u91 91),Z1088,Z1088⟩,⟨Z2052,Z6986,Z2052,Z2052⟩,Z3104⟩,⟨⟨(R u7 Z317 7),(R (R Z5067 u84 84) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5586 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2257,Z7142,Z2257,Z2257⟩,Z3498⟩,⟨⟨(R u16 Z547 16),(R Z5195 u90 90),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1657 u80 80),Z5761,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),(R Z7525 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R Z5329 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z6410 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2761 117),Z7834,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4793 u90 90) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z5472 u91 91) u127 127),Z1128,Z1128⟩,⟨(R Z2081 u120 120),Z7025,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5094 u84 84) u91 91),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5615,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2320,(R Z7178 u28 28),Z2320,Z2320⟩,Z3545⟩,⟨⟨Z644,(R Z5217 u91 91),Z644,Z644⟩,⟨Z1723,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1723,Z1723⟩,⟨Z2619,(R (R Z7593 u28 28) u108 108),Z2619,Z2619⟩,Z3737⟩,⟨⟨Z882,(R (R Z5351 u90 90) u127 127),Z882,Z882⟩,⟨(R u117 Z1903 117),Z6646,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2843,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5508 u91 91) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z7063,Z2136,Z2136⟩,Z3322⟩,⟨⟨(R u65 Z421 65),(R Z5131 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7316 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3579⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5265 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1759 u114 114),(R Z5846 u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2649,Z7654,Z2649,Z2649⟩,Z3787⟩,⟨⟨Z943,(R Z5380 u90 90),Z943,Z943⟩,⟨Z1963,Z6893,Z1963,Z1963⟩,(R u121 Z2949 121),(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4883 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z5544,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),Z7109,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3422⟩,⟨⟨Z470,(R (R Z5166 u84 84) u114 114),Z470,Z470⟩,⟨(R (R Z1602 u91 91) u127 127),Z5710,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u107 Z2440 107),Z7371,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3632⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R (R Z5304 u56 56) u120 120),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R u107 Z1805 107),Z6094,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2675,(R (R Z7750 u28 28) u108 108),Z2675,Z2675⟩,Z3859⟩,⟨⟨(R Z1047 u53 53),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),(R Z6922 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5442 u91 91) u127 127),Z1103,Z1103⟩,⟨(R Z2056 u56 56),Z7001,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u71 Z322 71),(R (R Z5072 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5595 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2261,(R Z7148 u108 108),Z2261,Z2261⟩,Z3505⟩,⟨⟨(R u68 Z574 68),(R (R Z5202 u90 90) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1666 1),(R Z5767 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,Z7533,Z2566,Z2566⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R (R Z5334 u90 90) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R Z6534 u28 28),Z1856,Z1856⟩,(R (R u117 Z2769 117) u125 125),(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4799 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1137 7),(R (R Z5488 u91 91) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z7046,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R Z5629 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z7217 u28 28),Z2339,Z2339⟩,Z3550⟩,⟨⟨Z651,Z5225,Z651,Z651⟩,⟨Z1729,Z5821,Z1729,Z1729⟩,⟨Z2632,Z7599,Z2632,Z2632⟩,Z3752⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5361 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R Z6690 u108 108),Z1924,Z1924⟩,(R u117 Z2864 117),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4842,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R u71 Z1174 71),Z5513,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,(R Z7085 u28 28),Z2147,Z2147⟩,Z3333⟩,⟨⟨(R u65 Z428 65),(R Z5140 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R (R Z5660 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2401,Z7332,Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u7 Z720 7),(R Z5271 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u114 114),(R (R (R Z5854 u56 56) u114 114) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2659,(R (R Z7693 u28 28) u108 108),Z2659,Z2659⟩,Z3799⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5395 u90 90),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1974 u110 110),(R Z6897 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2955 121),Z4431⟩⟩,⟨⟨⟨Z289,(R (R (R Z4891 u56 56) u114 114) u120 120),Z289,Z289⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5563 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),Z7120,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3428⟩,⟨⟨(R Z490 u90 90),(R (R Z5172 u84 84) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R u16 Z2461 16),(R Z7384 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3644⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5312 u127 127),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1820,Z6138,Z1820,Z1820⟩,⟨Z2682,(R (R Z7759 u28 28) u108 108),Z2682,Z2682⟩,Z3866⟩,⟨⟨Z1054,(R Z5420 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6926,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R (R Z5458 u91 91) u114 114),Z1116,Z1116⟩,⟨Z2067,Z7010,Z2067,Z2067⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z5078 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5602 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u43 43),(R Z7159 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3517⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5207 u90 90) u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z7572,Z2576,Z2576⟩,Z3715⟩,⟨⟨Z864,(R Z5341 u90 90),Z864,Z864⟩,⟨(R Z1865 u108 108),(R Z6550 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u62 Z2789 62),Z4021⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4812 u91 91) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R Z5494 u91 91) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z7054,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1485,Z5636,Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u14 Z657 14),(R Z5234 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1736,(R (R Z5835 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2640,Z7618,Z2640,Z2640⟩,Z3759⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5367 u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1934,Z6884,Z1934,Z1934⟩,(R u57 Z2940 57),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z4857,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z1193,Z5519,Z1193,Z1193⟩,⟨Z2159,(R Z7091 u108 108),Z2159,Z2159⟩,Z3373⟩,⟨⟨Z440,(R (R (R Z5145 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨Z1571,(R (R Z5690 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2425,Z7347,Z2425,Z2425⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R (R Z5289 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R (R Z5866 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2663,(R Z7736 u28 28),Z2663,Z2663⟩,Z3823⟩,⟨⟨Z974,(R (R (R Z5400 u56 56) u90 90) u120 120),Z974,Z974⟩,⟨(R u7 Z1981 7),Z6901,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),Z4473⟩⟩,⟨⟨⟨Z296,(R (R Z4901 u56 56) u120 120),Z296,Z296⟩,⟨(R u57 Z1245 57),(R (R Z5569 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7124 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3454⟩,⟨⟨Z514,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z514,Z514⟩,⟨Z1637,(R Z5737 u127 127),Z1637,Z1637⟩,⟨Z2488,Z7495,Z2488,Z2488⟩,Z3651⟩,⟨⟨Z811,(R (R Z5317 u90 90) u91 91),Z811,Z811⟩,⟨Z1826,(R Z6218 u108 108),Z1826,Z1826⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z7764 u28 28) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3875⟩,⟨⟨(R u117 Z1067 117),(R (R Z5425 u91 91) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),Z6953,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121),(R (R (R Z4683 u56 56) u114 114) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27676 ok27676)
