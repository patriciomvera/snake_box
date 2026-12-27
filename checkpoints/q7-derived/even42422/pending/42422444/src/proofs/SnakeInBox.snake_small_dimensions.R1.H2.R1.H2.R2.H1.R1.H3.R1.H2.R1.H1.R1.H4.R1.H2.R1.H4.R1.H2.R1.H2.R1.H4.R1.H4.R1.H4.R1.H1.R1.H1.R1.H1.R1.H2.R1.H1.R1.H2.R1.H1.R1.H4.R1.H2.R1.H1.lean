import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868290710913048) (lf 1044936279626416164) (lf 90117)) (node (lf 102816082665643) (lf 864793387331960872) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 9371972920119112007752) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 425995) (lf 1071965575314260038) (lf 614411)) (node (lf 864788446912544912) (lf 8265096202707324796972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 8412724223781565628506) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061709118554302) (lf 909801896485896200) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 945853788618653843) (lf 14630469639) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819325087) (lf 119853881704500) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 1103509461182251016) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 76971719835660) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 7822257240352062128152) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 139650460008506) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1130514568150859812) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440993) (lf 1044916484390453268) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204359) (lf 105562444922920) (lf 1044931877552914470) (lf 1204359)) (node (lf 11068532859376786243596) (lf 1144026463994478632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 8412697194487219961932) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 630578717172793352) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 12482723851) (lf 999910174259609674) (lf 253963)) (node (lf 12819308723) (lf 9371954890327439704108) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 125359358771296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 101164197281800) (lf 3285391) (lf 3285391))) (node (node (lf 10256524826167014998022) (lf 15301959780) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 869299194305118384) (lf 16643981364) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 1103509461450686476) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 8560181039900245147660) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207314849808) (lf 109961363914776) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 128106595147913) (lf 8486457142587358347328) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609034) (lf 138002668584998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 909820588183601174) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 139647305891880) (lf 1044949469739221030) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1144040757645852712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 13691076684) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 666607517547266056) (lf 1007675) (lf 1007675))) (node (node (lf 1302663) (lf 954873081225707592) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909018) (lf 12482723892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 15435907174) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 17046757502) (lf 101715094446217) (lf 101715094446217)) (node (lf 14295834819) (lf 8043699252721969889338) (lf 14295834819) (lf 14295834819)) (node (lf 15906709733) (lf 137999715434518) (lf 15906709733) (lf 15906709733)) (node (lf 3227975) (lf 6272586620770541846548) (lf 3227975) (lf 3227975))) (node (node (lf 88255274378863047984037892) (lf 119856968712216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 125357211287616) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 138001058758704) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 891797393312628762) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926082057) (lf 105557411659787) (lf 909828291610361904) (lf 40134926082057)) (node (lf 12819226795) (lf 8412580083304722071596) (lf 12819226795) (lf 12819226795)) (node (lf 14832804051) (lf 9150593983432754987092) (lf 14832804051) (lf 14832804051)) (node (lf 2007277) (lf 7305604282303086018568) (lf 2007277) (lf 2007277))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 5436219409) (lf 5436219409)) (node (lf 105565801365676) (lf 954875276826345524) (lf 105565801365676) (lf 105565801365676)) (node (lf 12913288357932668928030) (lf 137997836271624) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 792710503452557324) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 8412490000317058220056) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878649868420) (lf 981886980462428218) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 131407143526599) (lf 1130500273828397082) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 1044916484390043668) (lf 3490133) (lf 3490133))) (node (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 8412670170690432434248) (lf 14027432077) (lf 14027432077)) (node (lf 1144045712428351662) (lf 138002669437008) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 83571943604235) (lf 909811793030365210) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 155659) (lf 1008889888743620632) (lf 8560226089090658467876) (lf 155659)) (node (lf 837765199746654346) (lf 1116994970222805032) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 136352864600136) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 139646432870411) (lf 1044949475108126800) (lf 1663115)) (node (lf 3959857203) (lf 9371900847131911159852) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210304249880) (lf 9150593986731289870426) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067233) (lf 1071931485487153160) (lf 17249067233) (lf 17249067233))) (node (node (lf 5704458261) (lf 1117012563415990362) (lf 5704458261) (lf 5704458261)) (node (lf 17114325151) (lf 1035951066443415604) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 1103463281961631756) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 7453250294686092181516) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 9371783742546483036184) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 8265042170506912530496) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 1130534359360454692) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 855768595756695574) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 116557292929064) (lf 114361557975078) (lf 1335435)) (node (lf 95119232770189) (lf 1008926169741606952) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 9371927886321861476428) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466164312) (lf 7305541231908302716936) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385055) (lf 900825487650652224) (lf 1044949469739286608) (lf 385055)) (node (lf 1556664) (lf 126455380754476) (lf 1556664) (lf 1556664)) (node (lf 9224371956933029609626) (lf 9371981940512506298464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707))) (node (node (lf 1252017190627065862) (lf 15436144742) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1153027620231119024) (lf 7527136375461634375738) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 1130493676355878932) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 8560226075896518934540) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 8265060162915189489688) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 9371900858127027437632) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 134705744511014) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 12348751894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 981879286095626284) (lf 1071984262045827110) (lf 1155205)) (node (lf 3288719399) (lf 17046683688) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 139651667968076) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 738665108095549448) (lf 1007725) (lf 1007725))) (node (node (lf 1695903) (lf 109960491778120) (lf 1695903) (lf 1695903)) (node (lf 105016045559963) (lf 954868679756480564) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 16643981418) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 101165338624136) (lf 900803493189976088) (lf 101165338624136) (lf 101165338624136)) (node (lf 15369674947) (lf 918836585679126586) (lf 15369674947) (lf 15369674947)) (node (lf 9003074085041039229092) (lf 138001460477974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162443) (lf 7453178241490100633620) (lf 3162443) (lf 3162443))) (node (node (lf 125355869642914) (lf 8486511163792654336024) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 12885770304) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291503) (lf 1103492971191943216) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375485) (lf 828755800259641370) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869320014209030) (lf 116557561364532) (lf 1071957878195994672) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 125358553464916) (lf 14967005383) (lf 14967005383)) (node (lf 1941693) (lf 6493992579054663139336) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 116557561544788) (lf 11879456905) (lf 11879456905)) (node (lf 11732417495893935505438) (lf 112157300195380) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202833862875) (lf 134699301519368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 6272586616372495335436) (lf 3195173) (lf 3195173))) (node (node (lf 221205) (lf 837753097467363352) (lf 221205) (lf 221205)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 130857387704518) (lf 1130514567479771162) (lf 130857387704518) (lf 130857387704518)) (node (lf 3342681) (lf 8560081965106489327636) (lf 3342681) (lf 3342681))) (node (node (lf 26940786647049) (lf 954857684640038952) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9371900862525073948744) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130512370872401982) (lf 974931) (lf 974931)) (node (lf 83565568262155) (lf 101166075920420) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 548883) (lf 1116976279532273688) (lf 101166478606374) (lf 548883)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8265096220299510841420) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 138004682096728) (lf 991349) (lf 991349))) (node (node (lf 112711552868493) (lf 981886979388424203) (lf 1044939574134636606) (lf 112711552868493)) (node (lf 1466531) (lf 981879283881033772) (lf 1466531) (lf 1466531)) (node (lf 52232909905947) (lf 1035947768177016922) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 828759097586614280) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235091) (lf 15033171979) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028272) (lf 1035953265466703924) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942032) (lf 1130493675819008012) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 792710506137124876) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 8412580072309605793816) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 7822338327135587500096) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 16443179046) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 765702099425329174) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 126450682626059) (lf 130854232637478) (lf 1597603)) (node (lf 103915728511117) (lf 14630469672) (lf 103915728511117) (lf 103915728511117)) (node (lf 8265082710607389065360) (lf 9150593979034708475980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 5682263782215928414216) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187979) (lf 1008911878976176192) (lf 1187979) (lf 1187979)) (node (lf 16711622809) (lf 1144008871808679980) (lf 16711622809) (lf 16711622809)) (node (lf 6510321755) (lf 139653010145376) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 909801897425715208) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 1144040758518464614) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630403) (lf 8412580091001303466042) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1103478675661520916) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 8781695091172493295628) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 8265096191712208519192) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 9150566950839874437184) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 1130512369530224682) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 999907975236206614) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 94567328989228) (lf 8560081977201117233194) (lf 1105927)) (node (lf 4228243499) (lf 94565113954348) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 981901274113589332) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 891787497707847688) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 981896874993221643) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029098) (lf 1116998268757737524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008927827197329612) (lf 137999716098084) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))) (node (node (lf 3959676955) (lf 10200875032) (lf 3959676955) (lf 3959676955)) (node (lf 14295834757) (lf 8043735281518988918842) (lf 14295834757) (lf 14295834757)) (node (lf 57731273252903) (lf 16845045782) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 738671705299648532) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642884) (lf 9371954879332323426328) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710733) (lf 9372062987713613070400) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 134701986283568) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473789) (lf 7453277323980437848090) (lf 3473789) (lf 3473789)))) (node (node (node (lf 7379382255801213173892) (lf 123154362794036) (lf 936845485422542896) (lf 7379382255801213173892)) (node (lf 11215841098488869093392) (lf 9150485875051465343020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1818822) (lf 126458065109076) (lf 1818822) (lf 1818822)) (node (lf 69826438225983) (lf 738665111585325064) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 106115691405487) (lf 981901273039798324) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862863) (lf 1130500272620437512) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 693631314334793740) (lf 3227943) (lf 3227943))) (node (node (lf 761877) (lf 1008889885857579032) (lf 761877) (lf 761877)) (node (lf 12027736546106338197510) (lf 125356808634426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 134701180567588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 7674737328758622568468) (lf 3490139) (lf 3490139))) (node (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8412724213885960978504) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 1130525565012131902) (lf 1007667) (lf 1007667)) (node (lf 83571943833624) (lf 7674611236765148987428) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 101166881308710) (lf 1138821)) (node (lf 59926403915789) (lf 954875276826345512) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 116561923440716) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 918828891447050372) (lf 1035930178205564986) (lf 936857580050448454) (lf 918828891447050372)) (node (lf 1387172460461703204) (lf 8412724198492798189612) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357895706) (lf 1144034160576118874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 8560081958509419560968) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312338) (lf 1035953267949748324) (lf 116558434312338) (lf 116558434312338)) (node (lf 141300197744825) (lf 15435874356) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668560) (lf 1130512367516958732) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 1044936278015803404) (lf 3473717) (lf 3473717))) (node (node (lf 532497) (lf 9371810764144247308312) (lf 532497) (lf 532497)) (node (lf 15638012103) (lf 918839884214009920) (lf 15638012103) (lf 15638012103)) (node (lf 61030211084331) (lf 138001997414438) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342697) (lf 96760244781078) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 327691) (lf 1071965570347876390) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 1035953265466703912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229187940496) (lf 9371972922318135263308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056315) (lf 828743704423596040) (lf 2056315) (lf 2056315))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 918836583665713204) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 15301689444) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1044909887320686600) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 136348770959466) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 7822320309438543102010) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1130531059751780372) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522881) (lf 101165002047508) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 9150539907251877609496) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 1008911876761583680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 1130525563669954602) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 7453223280784909303834) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 8560199070791429079082) (lf 581639)) (node (lf 7449600047) (lf 837764095804915756) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262711230546) (lf 8412724220483030745172) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2105589) (lf 1044909887320145928) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 112159515033676) (lf 3288473609) (lf 3288473609)) (node (lf 9224227823600260169882) (lf 1026930672914726964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 138004682154094) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 8559955859918876213260) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 7084324427007554584600) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369609349) (lf 9371900854828492554298) (lf 15369609349) (lf 15369609349)) (node (lf 108203214782563847118798918) (lf 138004682096662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 792714901499199508) (lf 3342673) (lf 3342673))) (node (node (lf 10847144907794660253702) (lf 9371981900930087698456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980237) (lf 918844282260521032) (lf 13758980237) (lf 13758980237)) (node (lf 139654017630382) (lf 1130531061630828592) (lf 139654017630382) (lf 139654017630382)) (node (lf 3383707) (lf 101165405241370) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 125353654517812) (lf 909831590682116158) (lf 1138699)) (node (lf 106114751766673) (lf 8265060173910305767468) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 1144030862041235540) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544365527102) (lf 792708304429432840) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 14227767348) (lf 17114341567) (lf 17114341567)) (node (lf 14967070879) (lf 1130517864806744072) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 8560027917512914272268) (lf 3162411) (lf 3162411))) (node (node (lf 253979) (lf 1116976278525083672) (lf 253979) (lf 253979)) (node (lf 15503794375) (lf 12483117114) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 792723702625468452) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 8560199058696801173524) (lf 3277151) (lf 3277151))) (node (node (lf 90067113590792198824411146) (lf 105557411659816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 9371954905720602493000) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1130525565549002822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 900803497418096664) (lf 792723700276658212) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 155653) (lf 981868287690473483) (lf 7674737337554715590692) (lf 155653)) (node (lf 102815948431523) (lf 981886979388424232) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 126457259802696) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 1103509465611436106) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 1138740) (lf 936859785516154954) (lf 1155211)) (node (lf 105564995960976) (lf 954857686116761644) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287234073) (lf 8486511200076538052698) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061709118423230) (lf 74772696580104) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 14630469684) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 1130531058946473992) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 1044912086343532556) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 8043618169236979400728) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 9372062984415078187066) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196222757367775272) (lf 1103496268921569316) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490145) (lf 1071938082557329428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 109960223064104) (lf 104465953177638) (lf 1335431)) (node (lf 97318390292645) (lf 1008922871206674472) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 8486484170782192386124) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 6272523563778688778248) (lf 8523800679) (lf 8523800679))) (node (node (lf 385035) (lf 12483387450) (lf 8781650089261079969866) (lf 385035)) (node (lf 12752191666) (lf 125355869110316) (lf 12752191666) (lf 12752191666)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 1044936277747367944) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 1117018061242564708) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9445602264933595545776) (lf 17046683700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 1044912087619141644) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8781541968785162420236) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 954868681233039424) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609002) (lf 16442392614) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506539) (lf 96762929217558) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122437) (lf 94567060111404) (lf 1071971067906097190) (lf 1122437)) (node (lf 8707709976289488437388) (lf 868392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1117004865827848268) (lf 1745107) (lf 1745107)) (node (lf 2089211) (lf 8191020976244990836744) (lf 2089211) (lf 2089211))) (node (node (lf 1433735) (lf 981894679258415176) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957843482) (lf 1144016568389681204) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761933) (lf 1144040757645885542) (lf 761933) (lf 761933)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 17046683659) (lf 101165338624136) (lf 101165338624136)) (node (lf 15369576643) (lf 8265060181606887161914) (lf 15369576643) (lf 15369576643)) (node (lf 130307766132901) (lf 16844636182) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 828747003763834900) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565667) (lf 9150566928849641881624) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 9150611986836148224064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 909811792090546202) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79790579942186610048679940) (lf 105562444922932) (lf 936849889374634032) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 9371954912317672259668) (lf 14295916693) (lf 14295916693)) (node (lf 2007261) (lf 693629115311538184) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 981896874993221684) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 1130488177992351752) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 76971719704588) (lf 3178785) (lf 3178785))) (node (node (lf 981886983952621706) (lf 94568200896536) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1026937276696379524) (lf 119859250413626) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1071984270166999238) (lf 138001058578458) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539285) (lf 765693306419363860) (lf 3539285) (lf 3539285))) (node (node (lf 26940786663433) (lf 94561490010152) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 954873079279550536) (lf 14832738445) (lf 14832738445)) (node (lf 974965) (lf 138003608961118) (lf 974965) (lf 974965)) (node (lf 9060024331) (lf 1044919782925336602) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 286731) (lf 10201653272) (lf 999889283538681892) (lf 286731)) (node (lf 837764100167843978) (lf 1144016568389681192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 139651399532616) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1103509466014089296) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 864793387331960843) (lf 1071971072872398928) (lf 1155085)) (node (lf 3557187619) (lf 8265123224305089069100) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987383320) (lf 9371954915616207143002) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249067201) (lf 6494019600652427411464) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801155093) (lf 1144034160575987723) (lf 46732801155093) (lf 46732801155093)) (node (lf 9371810785588751483038) (lf 15033172020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12986944728738600517712) (lf 666609718919331852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 765688908372852748) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 7527136356769936703512) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 8412616123096857378880) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 138000118136870) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 891797393312530454) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 123154362794024) (lf 12348751910) (lf 1597579)) (node (lf 103915728511141) (lf 1026940568519524392) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 8412724216084984234060) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 630578720528236552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 954868679756480523) (lf 8781695128555888640080) (lf 647199)) (node (lf 1556658) (lf 9371981911925203976236) (lf 1556658) (lf 1556658)) (node (lf 9224362949183415074970) (lf 15033253984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 891787498916200456) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 15435874315) (lf 1253401) (lf 1253401)) (node (lf 1153027620096901296) (lf 7822284280641524072506) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 134700106825748) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 999876089399148556) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 112160387203096) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 8265123235300205346880) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742821) (lf 138004682096678) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 891817184522125334) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 828759099868315690) (lf 11074183301)) (node (lf 4228259887) (lf 918828887084269612) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 8265123246295321624660) (lf 1794259) (lf 1794259)) (node (lf 1007709) (lf 74769341005832) (lf 1007709) (lf 1007709))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 981890277923356724) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 17046683754) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 12349284488) (lf 981868287690604568) (lf 12349284488) (lf 12349284488)) (node (lf 14295867593) (lf 112162668904506) (lf 14295867593) (lf 14295867593)) (node (lf 1892455) (lf 138001997414422) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 693635712381304852) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 1008889886529028120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1116998268758081600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538450182190) (lf 1130514568956166192) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3391869) (lf 7453250302382673575962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187370117) (lf 119852807651339) (lf 7305766433879904206896) (lf 110511187370117)) (node (lf 35737416605737) (lf 8265042159511796252716) (lf 35737416605737) (lf 35737416605737)) (node (lf 14899888326) (lf 9150611997831264501844) (lf 14899888326) (lf 14899888326)) (node (lf 1810621) (lf 828752500516749320) (lf 1810621) (lf 1810621))) (node (node (lf 14026940553) (lf 14228185172) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719620923834398) (lf 13690830900) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321423) (lf 137997836402696) (lf 15101321423) (lf 15101321423)) (node (lf 3309861) (lf 7010456379322219577356) (lf 3309861) (lf 3309861))) (node (node (lf 221197) (lf 864774695634239512) (lf 221197) (lf 221197)) (node (lf 12027628456416746422278) (lf 9150593969139103825978) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1908841) (lf 84670247796762) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 101165002588180) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128485) (lf 981879282806915112) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 8265123239698251857992) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899)) (node (lf 83572212170776) (lf 90165859368996) (lf 83572212170776) (lf 83572212170776))))) (node (node (node (node (lf 548899) (lf 1116976279800709144) (lf 891806189405683750) (lf 548899)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 8412670172889455689804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958565) (lf 1130534363252768862) (lf 958565) (lf 958565))) (node (node (lf 774698310208405636) (lf 981886982677020730) (lf 909835982286176326) (lf 774698310208405636)) (node (lf 1466515) (lf 119858310889516) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 126458467762266) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855778496) (lf 7305703361494888349704) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 117108257235077) (lf 15033524320) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691421881) (lf 15301640244) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095056) (lf 137998104838156) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 8560081960708442816524) (lf 3375413) (lf 3375413))) (node (node (lf 794655) (lf 864774698452910104) (lf 794655) (lf 794655)) (node (lf 57729796874249) (lf 8043699256020504772672) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 16845832230) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 792723697592205334) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161960) (lf 909835981346619430) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1144034160575987752) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 9371954907919625748556) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200461544) (lf 6051198663690790535176) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1187975) (lf 1026926277485690944) (lf 1187975) (lf 1187975)) (node (lf 136902151184537) (lf 136350985551916) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869909) (lf 9372063005305799114848) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 936823495189987336) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 1106026) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 105565599039546) (lf 1663171) (lf 1663171)) (node (lf 13134604257418583777378) (lf 792714906532446228) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3350935) (lf 693635708220522516) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 8412670144302153367576) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 9371927879724791709760) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315693613) (lf 1103492970789290026) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 114355115524118) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 11543830572) (lf 7674737340853250474026) (lf 73735)) (node (lf 7449468971) (lf 11543150636) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 119860995244116) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 936823494652641288) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 981896878281670732) (lf 139277) (lf 139277)) (node (lf 9224227824150620029082) (lf 1144019866924613684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 138000521404464) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7674512144379207122956) (lf 3326231) (lf 3326231))) (node (node (lf 3959644179) (lf 1143997876691861528) (lf 3959644179) (lf 3959644179)) (node (lf 15369576581) (lf 8265096210403906191418) (lf 15369576581) (lf 15369576581)) (node (lf 61029808365607) (lf 138003608223766) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 6493992585651732906004) (lf 3211601) (lf 3211601))) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027432139) (lf 7822338331533634011208) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452495) (lf 138000521166896) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506557) (lf 792718202718519322) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900799099506311300) (lf 123151745187851) (lf 8560226095687728234544) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 9371846803936382615596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14899888326) (lf 9371981933915436531796) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544902529118) (lf 8560027915313891016712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 1144030862041055243) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117051) (lf 1008922871206674484) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 138001058430984) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 738667307253137420) (lf 3260711) (lf 3260711))) (node (node (lf 761869) (lf 1026904284635496472) (lf 761869) (lf 761869)) (node (lf 13490512067) (lf 9371972912422530613306) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 137999715450916) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 891794095985967124) (lf 3539291) (lf 3539291))) (node (node (lf 58827831877675) (lf 1116987273641295912) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1008916274808094792) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091)) (node (lf 83572212269080) (lf 765702102512386084) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 1204357) (lf 9328558120) (lf 891809487940616230) (lf 1204357)) (node (lf 11068262641749675245580) (lf 981896874993221672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750363153) (lf 9150539935839179931724) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 630578716099051528) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 102261695397899) (lf 8560226107782356140102) (lf 253969)) (node (lf 1387172460461703188) (lf 1008900881645305900) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 136354072559706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3219847) (lf 891813890416492552) (lf 3219847) (lf 3219847))) (node (node (lf 954846693886673028) (lf 125353654567012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744817) (lf 1144040757645852724) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652176) (lf 1130514566540247052) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506485) (lf 7305766414088694906892) (lf 3506485) (lf 3506485))) (node (node (lf 794641) (lf 7822320290746845429784) (lf 794641) (lf 794641)) (node (lf 13490512009) (lf 9150503900445091135552) (lf 13490512009) (lf 13490512009)) (node (lf 59930565173291) (lf 134703730999334) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359083) (lf 12348342294) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 1138728) (lf 1044946171204288550) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 15301640232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1035940071595622476) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 7010429355525432049672) (lf 1040507) (lf 1040507))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 954865381221548084) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 1144039658134257764) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 1071931485487562760) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 16644104312) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 8265042167208377647162) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777316) (lf 1130534358286712852) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3547567) (lf 81369766215700) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 9371900836136794882072) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 123158187999296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 1103509463463952426) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 738675007189975066) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 999892582073565226) (lf 1122439)) (node (lf 11879702699) (lf 102266124582956) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 8486511196778003169364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 6051225685288554807304) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 13691314252) (lf 5435957257) (lf 5435957257)) (node (lf 12953559227) (lf 13422362676) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451359) (lf 1130480481410842632) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 8781316788803793485836) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 7379472332187444281368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674885) (lf 8265123232001670463546) (lf 15369674885) (lf 15369674885)) (node (lf 131407277777123) (lf 137999044362266) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 101165002178580) (lf 3375445) (lf 3375445))) (node (node (lf 10847144907794593103878) (lf 10201415704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 112163608428616) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 1130534360165761072) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 855768597501820954) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 126453166161972) (lf 936857586492899398) (lf 106507)) (node (lf 864788446912544912) (lf 112161729380396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 136353669906516) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358756543) (lf 101164196872200) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 1117009263874179124) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 134699301928968) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 101164465307660) (lf 3195179) (lf 3195179))) (node (node (lf 253975) (lf 1143997876691959832) (lf 253975) (lf 253975)) (node (lf 15503777987) (lf 1116994970223198266) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 1130500274499485732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 123151745187880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8486529204579442917448) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1103509465343000646) (lf 2056437) (lf 2056437)) (node (lf 900803497686532120) (lf 8560081973902582349860) (lf 900803497686532120) (lf 900803497686532120)))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 891802892078989348) (lf 286725)) (node (lf 6862972516324592599178) (lf 102261695397928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 9371981927318366765128) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 1130531063375659082) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 136348502523956) (lf 114361558040656) (lf 1269899)) (node (lf 105564995944592) (lf 116559775957036) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769369) (lf 1008926170412744794) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555359906676926) (lf 999873890375483400) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5704425491) (lf 14630469643) (lf 5704425491) (lf 5704425491)) (node (lf 140200551866543) (lf 1117012562409111604) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338137) (lf 1130534357481406472) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 1071933684510408716) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 837753100688637976) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 7822320312737077985344) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 1130525563267301412) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8781695095570539806740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 109960491499560) (lf 108863999754278) (lf 1597575)) (node (lf 97318390292621) (lf 14227767336) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 981896876067078220) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 647179) (lf 1116994971229945914) (lf 8781695125257353756746) (lf 647179)) (node (lf 12752191666) (lf 9150611975841031946284) (lf 12752191666) (lf 12752191666)) (node (lf 9224371956933029675210) (lf 9371972933313251541088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 1071957875511640072) (lf 3350935) (lf 3350935))) (node (node (lf 1252013892092182534) (lf 1144039659006836836) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1153027620231151800) (lf 1144050653250650164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023779) (lf 1130534357749841932) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 909804096448970764) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 9371846792941266337816) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 116561118134336) (lf 14027399305) (lf 14027399305)) (node (lf 109412288167125515646877738) (lf 16845045798) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539307) (lf 108863999754262) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 837764097751072812) (lf 122052099637286) (lf 10000375941)) (node (lf 1433647) (lf 139646433312808) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1144026463994724428) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 8781316786604770230280) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 900825483422728244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 136354877866086) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 666609713215078412) (lf 3293455) (lf 3293455))) (node (node (lf 10268868744) (lf 17046790270) (lf 10268868744) (lf 10268868744)) (node (lf 14295867587) (lf 8412634134196832010298) (lf 14295867587) (lf 14295867587)) (node (lf 15638241445) (lf 138000118136854) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 7010456383720266088468) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565637) (lf 9371927857734559154200) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 126456722931776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324271) (lf 1103490772168654896) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 84668301230106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929076) (lf 101166881636400) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 8486529211176512684116) (lf 14832803989) (lf 14832803989)) (node (lf 2007229) (lf 738665108229881864) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 1026937269984591883) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 1008918473160097844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1103472077786349576) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 6051225687487578062860) (lf 3244321) (lf 3244321))) (node (node (lf 981886983751221386) (lf 9150359763266782461976) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026937276964814980) (lf 9150566947541339553850) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 130857454854370) (lf 1103490770692259866) (lf 130857454854370) (lf 130857454854370)) (node (lf 3178841) (lf 8560054943508725055508) (lf 3178841) (lf 3178841))) (node (node (lf 57727649128487) (lf 837764092583575592) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480269) (lf 116561655005256) (lf 15906480269) (lf 15906480269)) (node (lf 1007735) (lf 134705745166440) (lf 1007735) (lf 1007735)) (node (lf 1105931) (lf 1071941381092212762) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 548875) (lf 10200743947) (lf 1044925280483475492) (lf 548875)) (node (lf 837765199679471754) (lf 900825483422728232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1130534362313244752) (lf 1728691) (lf 1728691))) (node (node (lf 5167751181) (lf 900822189384204346) (lf 127555697705048) (lf 5167751181)) (node (lf 3959840803) (lf 8412697176895033917484) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1026940568922259546) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 828755799051681800) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704425477) (lf 1026943867054456843) (lf 5704425477) (lf 5704425477)) (node (lf 1581121) (lf 1117015860944044084) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1130484879725854732) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 8560054939110678544396) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 7822284261949826400280) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 134701985955878) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 909811792090447894) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 125351036780555) (lf 122058139484198) (lf 1335443)) (node (lf 97318390243469) (lf 1035947767908483112) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 1008918473831350348) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 8559919828922833928200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647215) (lf 981890277923356683) (lf 1044957166320730200) (lf 647215)) (node (lf 12953526425) (lf 11543593004) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956382669815962) (lf 1144037459111002208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 15436177510) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 8043645209526441345082) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 137998641709076) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 1044912086343942156) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8412697187890150195264) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1130500274902138922) (lf 7315742797) (lf 7315742797)) (node (lf 3342703) (lf 936857579513495574) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1220741) (lf 1035922481355735084) (lf 7305703380186586021930) (lf 1220741)) (node (lf 7449485359) (lf 954857684640104492) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 8412697198885266473044) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 792708304429301768) (lf 893021) (lf 893021))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 1008911876090232884) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1144050653250650218) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 101165338624136) (lf 1026904284635398168) (lf 101165338624136) (lf 101165338624136)) (node (lf 15369609417) (lf 9150503897146556252218) (lf 15369609417) (lf 15369609417)) (node (lf 61029942616135) (lf 138002265882646) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 8559982885914686996500) (lf 3244363) (lf 3244363))) (node (node (lf 125355399856260) (lf 123155503644696) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 136352327729216) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 1103496269726875696) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 765696604954247194) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 119856096297012) (lf 7453376415266868084784) (lf 110511187435657)) (node (lf 26941055115281) (lf 900814490588217388) (lf 26941055115281) (lf 26941055115281)) (node (lf 1818834) (lf 9371972926716181774420) (lf 1818834) (lf 1818834)) (node (lf 9445858999802391134396) (lf 7010501413119470108680) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14027202705) (lf 14227767307) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070832476190) (lf 1117004865827602484) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114603743) (lf 1130496974085505032) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407))) (node (node (lf 1812111373) (lf 954846689523826712) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 9371954898024021098554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1130525562596212762) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 1044936278552674324) (lf 3391835) (lf 3391835))) (node (node (lf 57727112224777) (lf 1008900880973791272) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 981894677043822664) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 1130517868430622782) (lf 1007715) (lf 1007715)) (node (lf 774702707851493400) (lf 1044925280483065892) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106439) (lf 909820588183601190) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 8486457149184428113996) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1103512766159634536) (lf 958549) (lf 958549))) (node (node (lf 918813498284261508) (lf 1026922976333217803) (lf 8560199086184591867974) (lf 918813498284261508)) (node (lf 12550824099) (lf 9150566939844758159404) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 14630600794) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371))) (node (node (lf 83572884127876) (lf 1117015861950873696) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691421873) (lf 1117018059967332404) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668572) (lf 1130496974353940492) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391797) (lf 936849886958714892) (lf 3391797) (lf 3391797))) (node (node (lf 532505) (lf 105563317338136) (lf 532505) (lf 532505)) (node (lf 57730333745161) (lf 8265060184905422045248) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080077512) (lf 138001460477990) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457383) (lf 90165859352598) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 9329000488) (lf 936857579513495590) (lf 872488965)) (node (lf 103915460010125) (lf 1026943867054456872) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 125358016593996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754200461496) (lf 666607514191822856) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1302673) (lf 1035933476740448320) (lf 1302673) (lf 1302673)) (node (lf 136352328261784) (lf 139649520484396) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869901) (lf 126459138850916) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 8560226073697495678984) (lf 3326217) (lf 3326217))) (node (node (lf 5972893719) (lf 868363) (lf 5972893719) (lf 5972893719)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280612) (lf 134700107235348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 738671705165316116) (lf 3408193) (lf 3408193))) (node (node (lf 1017911383730454691) (lf 8486457120597125791768) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 58829979623499) (lf 8412724209487914467392) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 1130514568553513002) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 127550328864790) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 11543085067) (lf 8781541985277836836906) (lf 188423)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 74772696449032) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150619963546) (lf 954873077803057204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 138002266234954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 666609716570521612) (lf 3195163) (lf 3195163))) (node (node (lf 6107127827) (lf 774702702281457688) (lf 6107127827) (lf 6107127827)) (node (lf 15369674957) (lf 954865382698156090) (lf 15369674957) (lf 15369674957)) (node (lf 65428391780391) (lf 134705744510998) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 7674584206371291693076) (lf 3244369) (lf 3244369))) (node (node (lf 10846892702916925472774) (lf 9371972893730832941080) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301387) (lf 8265060189303468556360) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452463) (lf 1130525564072607792) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539325) (lf 891813891624452122) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900803497552822404) (lf 123154631229492) (lf 999895880608448560) (lf 900803497552822404)) (node (lf 11215908654132681310224) (lf 7822338316140471222316) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 14227947604) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 8781388844198808289288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1812127763) (lf 1812127763)) (node (lf 12953575599) (lf 1026937269984591924) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 1130512367248523272) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 828752500785184780) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873453092876) (lf 1035911484024455192) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13893181639) (lf 1035930175990972474) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 1130496975964553252) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211615) (lf 8191246162823429537812) (lf 3211615) (lf 3211615))) (node (node (lf 58827831894059) (lf 1144008871808172072) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130514570432561222) (lf 811059) (lf 811059)) (node (lf 837753097467133963) (lf 8560054952304818077732) (lf 837753097467133963) (lf 837753097467133963))))) (node (node (node (node (lf 1335429) (lf 102263909990440) (lf 96762929217574) (lf 1335429)) (node (lf 11068532859376786292772) (lf 1008918473160097832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 9371900864724097204300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 5682227753418909384712) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 102263910383674) (lf 8781587036667273412678) (lf 385041)) (node (lf 11363716796102272647188) (lf 123156845821996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 139652607492186) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 15301927012) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171377) (lf 868404) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1130517865075179532) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7674737324360576057356) (lf 3522869) (lf 3522869))) (node (node (lf 794689) (lf 8043681219631762702360) (lf 794689) (lf 794689)) (node (lf 128107132035271) (lf 8043735284817523802176) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564976683) (lf 138002265882662) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 5905891350) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 1071967769371164710) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1117018059967332392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 126457528238156) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 7305577260705321746440) (lf 1007723) (lf 1007723))) (node (node (lf 1433739) (lf 1144019866924613643) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 981886979388424244) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 136354743648356) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 8781695088973470040072) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 16643981323) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 109963645616186) (lf 15235342531) (lf 15235342531)) (node (lf 15638241507) (lf 137999044263958) (lf 15638241507) (lf 15638241507)) (node (lf 3162439) (lf 6051225691885624573972) (lf 3162439) (lf 3162439))) (node (node (lf 55528894308389) (lf 8412697165899917639704) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 9150593972437638709312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1130531061228175402) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 765696601867206682) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 1144008872681259052) (lf 1044928579018358826) (lf 1630343)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 1008922871877861460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105565) (lf 693629111956094984) (lf 2105565) (lf 2105565))) (node (node (lf 401425) (lf 13690830859) (lf 401425) (lf 401425)) (node (lf 12685107373) (lf 1117002666804314164) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 1103463281693196296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 738667307118805004) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868947) (lf 7822194189957278826520) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026937276964864194) (lf 8412697184591615311930) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108608643271) (lf 1103475377529241626) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 936830091722539028) (lf 3391829) (lf 3391829))) (node (node (lf 26940786663461) (lf 1143997876692402200) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832771277) (lf 8043735289215570313288) (lf 14832771277) (lf 14832771277)) (node (lf 139654017433774) (lf 138001998348358) (lf 139654017433774) (lf 139654017433774)) (node (lf 3506559) (lf 7453376403172240179226) (lf 3506559) (lf 3506559)))) (node (node (node (lf 221195) (lf 425991) (lf 108863999901766) (lf 221195)) (node (lf 105564995961004) (lf 9150503889449974857772) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972287513) (lf 139652204838996) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203773386943) (lf 855758700152143880) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 119853881704459) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117023) (lf 1144030862041055284) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 137997836812296) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 891789696731234316) (lf 3244331) (lf 3244331))) (node (node (lf 516127) (lf 7084387477402337886232) (lf 516127) (lf 516127)) (node (lf 15503843527) (lf 1144016568390074426) (lf 15503843527) (lf 15503843527)) (node (lf 57731139051561) (lf 1130507971080994852) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342687) (lf 8560226080294565445652) (lf 3342687) (lf 3342687))) (node (node (lf 90068884532267570048622602) (lf 426024) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 125357748158536) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130534361642156102) (lf 2007267) (lf 2007267)) (node (lf 954846692946640920) (lf 936849888569327652) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 548869) (lf 1008889885857349643) (lf 936838888352776228) (lf 548869)) (node (lf 783720904639398026) (lf 12482723880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 13422641224) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 136348770959412) (lf 999913478834339920) (lf 1400971)) (node (lf 1466419) (lf 9150539918246993887276) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 123159932829786) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 1044909887320277000) (lf 17249067257) (lf 17249067257))) (node (node (lf 3556974613) (lf 14630871130) (lf 3556974613) (lf 3556974613)) (node (lf 17114325167) (lf 1026943867054456884) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 666609718516678668) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 828755799320117260) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 8043681241621995257920) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 1103509463061299236) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 765696601867108374) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 112159246352424) (lf 111063023042598) (lf 1204363)) (node (lf 103915460059301) (lf 1117009263874179112) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 119860458373196) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528440295513) (lf 828739306377019400) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 385031) (lf 1116994971498381370) (lf 999913472794493008) (lf 385031)) (node (lf 1507506) (lf 9371972904725949218860) (lf 1507506) (lf 1507506)) (node (lf 9224371956933029675162) (lf 126458870415456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 1252017190694215686) (lf 126453166194790) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1153027620231151792) (lf 7379562422871689527354) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789635) (lf 1130488178797658132) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 936825694213242892) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 7822338305145354944536) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 9150539929242110165056) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176132714901618730) (lf 138003608223782) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3244399) (lf 114361557975062) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 127550328864806) (lf 11074117765)) (node (lf 3288719403) (lf 16643981352) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 136353133035596) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 693629111150755848) (lf 2056379) (lf 2056379))) (node (node (lf 1433759) (lf 1008916277022687304) (lf 1433759) (lf 1433759)) (node (lf 105016045559979) (lf 918839882200645684) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 139653412798566) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 12349284500) (lf 774702701744554008) (lf 12349284500) (lf 12349284500)) (node (lf 15369609411) (lf 8486421110491804434490) (lf 15369609411) (lf 15369609411)) (node (lf 15906676901) (lf 138000520839190) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663))) (node (node (lf 94569074278532) (lf 8412724187497681911832) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 9371981922920320254016) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438291535) (lf 1130512369932877872) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 6494019610548032061466) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 116553870114827) (lf 1044936280431722544) (lf 79791760605864921497911300)) (node (lf 1071961176731410602) (lf 7527172396562072010796) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1098999269653364884) (lf 1026937270387376212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941725) (lf 6272631650169745866760) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 116555346771979) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956063) (lf 1026932871938015284) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 1130493675550572552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 693631310979350540) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 9371720692151699734552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026937276964864132) (lf 9371927876426256826426) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 127558852821190) (lf 1130512368456482842) (lf 127558852821190) (lf 127558852821190)) (node (lf 3277145) (lf 792714904183635988) (lf 3277145) (lf 3277145))) (node (node (lf 57727112241161) (lf 918828887084204072) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 9150539933640156676168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 138004682702958) (lf 974947) (lf 974947)) (node (lf 83571943735320) (lf 792723697592221732) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 286739) (lf 10201686040) (lf 8781695104366632828964) (lf 286739)) (node (lf 1417261) (lf 918839882200645672) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8043735291414593568844) (lf 16040714439) (lf 16040714439)) (node (lf 1126034062429536434) (lf 134705744511064) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 81000834017446539126980612) (lf 954865381221548043) (lf 1071984267011932264) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 8486484153190006341676) (lf 1532083) (lf 1532083)) (node (lf 52233044189211) (lf 125358956118106) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 7305676339897124077576) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704687637) (lf 15033491552) (lf 5704687637) (lf 5704687637)) (node (lf 4362592305) (lf 1144037459110920244) (lf 4362592305) (lf 4362592305)) (node (lf 141302345490641) (lf 1103472078054785036) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 7305703363693911605260) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 8265006119719660945432) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 9150485886046581620800) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 138000520839206) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 84668301131798) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 125353654517800) (lf 127555697704998) (lf 1597587)) (node (lf 130304007577765) (lf 119853881704488) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 123158993305676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988130267224) (lf 666607513118081032) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 1116987273641803820) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 8265006138411358617658) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 1130496974890811412) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 1071933684510818316) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 8043735262827291246616) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 119859653066816) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 1130507971483648042) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 108857557303318) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 1035922481624170540) (lf 792726998811541546) (lf 1351813)) (node (lf 3154468903) (lf 1008900880973856812) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 8486484175180238897236) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 101164196741128) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187857) (lf 954875280517398604) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 12885426228) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 139654620758136) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 83569997578264) (lf 1269787) (lf 1269787)) (node (lf 15369674953) (lf 9371864826031473524794) (lf 15369674953) (lf 15369674953)) (node (lf 61029942616103) (lf 138002668584982) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 8781343814799604269076) (lf 3293515) (lf 3293515))) (node (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 139650862661696) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538449985582) (lf 1130517867491098672) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441021) (lf 7305703371390492999706) (lf 3441021) (lf 3441021)))) (node (node (node (lf 684626317392527492) (lf 123151745187847) (lf 7674737344151785357360) (lf 684626317392527492)) (node (lf 91880723694654925561987088) (lf 109962706092076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1720518) (lf 1035944469642133588) (lf 1720518) (lf 1720518)) (node (lf 2089087) (lf 7305649318299359805448) (lf 2089087) (lf 2089087))) (node (node (lf 936845489248239752) (lf 14228217940) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953575611) (lf 1144026463994478644) (lf 12953575611) (lf 12953575611)) (node (lf 15101321375) (lf 1103478674856214536) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 172045) (lf 981868287690702872) (lf 172045) (lf 172045)) (node (lf 12027736546106405347334) (lf 1026922976736215098) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498697) (lf 1130534358689366042) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 855765298966937620) (lf 3440987) (lf 3440987))) (node (node (lf 57727649128457) (lf 94565113888808) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 119860189937736) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 138001460691006) (lf 1007699) (lf 1007699)) (node (lf 774702708119928856) (lf 1071946878649942052) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1106053) (lf 94560953106443) (lf 1071950177184858150) (lf 1106053)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 954875278302806092) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 1130534363923857512) (lf 958517) (lf 958517))) (node (node (lf 918828891648401546) (lf 1026922978950807610) (lf 8781560015069509140550) (lf 918828891648401546)) (node (lf 12550824083) (lf 9371927868729675431980) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1117012562409242714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 8191147077034557440008) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 1117015862219309152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691389105) (lf 1144039658134208564) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 1103490769752735756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 101164465717260) (lf 3424565) (lf 3424565))) (node (node (lf 794649) (lf 9150449835259330035736) (lf 794649) (lf 794649)) (node (lf 14027399367) (lf 8412634137495366893632) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084363) (lf 134703462531110) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309929) (lf 1044925280483049494) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 1105960) (lf 108857557303334) (lf 1409359877)) (node (lf 130303739076749) (lf 15033172008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 9150611993433217990732) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905574121656) (lf 6493920521460625080328) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1433745) (lf 12885426187) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 9371981942711529554020) (lf 761947) (lf 761947)) (node (lf 3178765) (lf 999873890375893000) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1138794) (lf 48929945346057) (lf 48929945346057)) (node (lf 1859779) (lf 9371810782835944980538) (lf 1859779) (lf 1859779)) (node (lf 13134604255219359170596) (lf 1103509461987557396) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440961) (lf 81366410772500) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8486511185782886891584) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1130517867088445482) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 1071984262045827094) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 11543863340) (lf 909820589123387434) (lf 319495)) (node (lf 7449468967) (lf 1144008871808237612) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 9371927890719907987540) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 999873890375352328) (lf 2056381) (lf 2056381))) (node (node (lf 139273) (lf 1035940073810214988) (lf 139273) (lf 139273)) (node (lf 9224218816401005428890) (lf 1008916274136809524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 134705744666728) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315))) (node (node (lf 6107389979) (lf 6862963498122637312024) (lf 6107389979) (lf 6107389979)) (node (lf 14295867525) (lf 116560715481146) (lf 14295867525) (lf 14295867525)) (node (lf 61029808136231) (lf 138004279394326) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293521) (lf 738671708655091732) (lf 3293521) (lf 3293521))) (node (node (lf 88859811084653856798556166) (lf 126454038577176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 8412634141893413404744) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630414) (lf 1103509463866605616) (lf 139654017630414) (lf 139654017630414)) (node (lf 3359103) (lf 936849887898239002) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900803498022609030) (lf 125351036878859) (lf 1071953475720118320) (lf 900803498022609030)) (node (lf 106114751783085) (lf 8043699245025388494892) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 1117009263874359380) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 765686706262556680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 1035944469373550644) (lf 12953575583) (lf 12953575583)) (node (lf 17114587355) (lf 1130514566271811592) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 738667310608580620) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 10200973336) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 126456320278586) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273269289) (lf 1103478676735262756) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244383) (lf 909808494495481876) (lf 3244383) (lf 3244383))) (node (node (lf 58827831861283) (lf 102258474123304) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 9150593976835685220424) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987)) (node (lf 864774700667502616) (lf 828759099465662500) (lf 864774700667502616) (lf 864774700667502616))))) (node (node (node (node (lf 1597573) (lf 105562176487464) (lf 999895880608120870) (lf 1597573)) (node (lf 11068532857727317475340) (lf 13690830888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 8265123241897275113548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 6051162634893771505672) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 12483354682) (lf 1044943972181147718) (lf 647185)) (node (lf 1387172460461588500) (lf 9150593961442522431532) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733439131) (lf 1026943867457142880) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 936849886690279432) (lf 3252619) (lf 3252619))) (node (node (lf 116558434312324) (lf 15301640203) (lf 116558434312324) (lf 116558434312324)) (node (lf 141300197695665) (lf 139646433312820) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 891789697939456012) (lf 3359035) (lf 3359035))) (node (node (lf 6510092313) (lf 8265042148516679974936) (lf 6510092313) (lf 6510092313)) (node (lf 114912455614601) (lf 8265096213702441074752) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 134704133701670) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 792726996127137814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 114355115524134) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 15435874344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 9371981929517390020684) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 7674512142180183867400) (lf 1007707) (lf 1007707))) (node (node (lf 1695883) (lf 918844284475113544) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909034) (lf 1008908577555300404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 139653278580836) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 666609712141336588) (lf 3211535) (lf 3211535))) (node (node (lf 5972893705) (lf 16644137080) (lf 5972893705) (lf 5972893705)) (node (lf 15235375299) (lf 7822338323837052616762) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 134701180551190) (lf 15369789605) (lf 15369789605)) (node (lf 3211591) (lf 693635709025861652) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 981868288764755992) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 9371954901322555981888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1130534359763107882) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 101165404831770) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 102258474123275) (lf 891813893100847152) (lf 1122313)) (node (lf 16040468655) (lf 9371783753541599313964) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262711230484) (lf 123159530176596) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2105533) (lf 6272586614173472079880) (lf 2105533) (lf 2105533))) (node (node (lf 663569) (lf 13691347020) (lf 663569) (lf 663569)) (node (lf 12953559213) (lf 1144024264971190324) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1130484879457419272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 765688905285681164) (lf 3490077) (lf 3490077))) (node (node (lf 837756402512576650) (lf 8043555118842196099096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 954875284611940484) (lf 8486484160886587736122) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407277777095) (lf 1130496975293464602) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 81369766346772) (lf 3424597) (lf 3424597))) (node (node (lf 22542605918217) (lf 136349643374616) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513101) (lf 8265096218100487585864) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712428351662) (lf 138002266783818) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539327) (lf 7674737332057157451802) (lf 3539327) (lf 3539327)))) (node (node (node (lf 352267) (lf 1105972) (lf 1044943977549987910) (lf 352267)) (node (lf 97318457409680) (lf 9371864818334892130348) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865689) (lf 9372062998708729348180) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061709118554334) (lf 891787497707978760) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14161240211) (lf 119856096428122) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 1008926169741606964) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 1130525561388253192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 909804095509151756) (lf 3260715) (lf 3260715))) (node (node (lf 778271) (lf 7379535382582227583000) (lf 778271) (lf 778271)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1130512369127571492) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 999880487445659668) (lf 3408225) (lf 3408225))) (node (node (lf 90068884532267569981440010) (lf 136347495333928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 9150611991234194735176) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 1130517869235929162) (lf 2007251) (lf 2007251)) (node (lf 954846693215076376) (lf 101166076330020) (lf 954846693215076376) (lf 954846693215076376)))))))
set_option maxRecDepth 524288 in
private def p32986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c6df8ddb00fe091c69d80c102ee06440c68e131ab235bc8a5805501ba02bc360869f0de236ac8ad81e31a0a01bc095916e9a7734ec8b88d048f271e4c3764d3b9a4a45846b7804722a6379c02d806f028205a469d5191830204828b8cdab1a4a058c1168ddb03c608a46df81a9048e45c46ac510f84de443c0ea518d8f8a1bb28b5c05b00dd3496692916b031a46328b5c16323160974323864322d60c2a8c7c7c70da946360b58d6ea317195c3298647047e090c8c4c08704c246128a9c1630cae194c3238643016202d405b830b04f2454c11f9187848646160d5820ca2a7058c32380b50c8602dc18582791bb60c3405c80b1041e191404880e701c60f1c7068d051c0e457402980811b5609240f19152a3071f1439e518187da01640c2917b815e1b0434f874106d545d63e386be82c7058c6f3516f81ea01548bd514fa29e1b1286bc6570ca2191c32190d68cf3181c15341638c8e190c8ba81631bb60c5c18580b504f5058e8b48dbf0cf208446c482131a4a011c04182470c8e19148ae91791a0a024c05a81631ade35646d580f5035245ba8bfc0f522fb02bc8bdc6c10d3e1b340915179808e020c0718092a2ef063442e5175816e02f48b48dbf0cf209746ed82111b12084c6929173808e024a8b8c05703aa1bb434b86ab01b245748b781330006018a8b7c0570266078c09081d522a31b3c3d486f29093048403188158d921e4e3e286aa8cf320546f383171bb619e43c981c91b1207746d54815902a191c32191510615205640a8848a2a319e43c9825d1b56376c0ee81c91b1121263228849016a06348a8516d879a0ee28b5c3171bcd45a63239163810e458a8b2c3d7078d453e0ea89e58d461bd240ac6450c0a205233cc6450c0a27ac33c8815832206347098d6f0926381c75684728cf327bc32389e5103245946df81f503ee1e4c55185ab0a42205440b864513d6190c4fa915d05c6453c185825d1b56376c0ea86f10d3e1b0433c80dd015d19e631c914b076e19e42d087db0f3b1f343ce514f9bce0c344f7864713ca20648b28dbf03ea205440b864513d6457432183171bb6454c06e8e0d22b20fa48a583b7229e384c70384ff08560f1a8b3c6f5015e1a8c36251658c8e458e13082088393072400e81d0a2c3191c322915f810a058a8aec17b1ab1456e0d481d4a2b309bc8abc0af0e1a45563e286bca2a71914070826f0e1a1a5c35e80af07d60fb48a4514f8c8e19148a781631add45466b7914f82d205ac69d8d25229b0114049514b8c8a0fe41fa91499bfa3ab4703514783224516302846ca27f016c03a50d7816e03a4195830a99b3190c55a49678c3e19d485b86288f27194c32886030bf638443c9896719b215243198e17009e29c41c783951c1a435c6824cd999b21e4c4b3858514de384489f8e0d070637f402e8331227944fe708913f228743646fe5141803e00c40e3513f871629cc6824cd98f262aca539c04321ad259e4b3858b15651aa63eb86a90f931f2432749678ca219142fd8633069a0d0c5578a9510b629f41e483b51c0d2176323864502cf02140b347938c8a190c302860305c61e4c2b2846d08de064420690d921ba13fa3c9ccd90c8618e4302856b21722ac442e8a730b0e2aac29186210c561edc35487930ab20da4237485d8c86191454b864714be217470886550c0a17ec243847b12ce2a24233811102ca055c6b750b98c3e42e289ec60506fe1034236513b8c0a11ba89cc0c9061544ae895871ea26f18642c486328c5b116c3b0862d0d4f1a9c3e051358c3e44ba899c7b90e2b1f3438a46358c321a3c1578634a26306bc019512f8c7619da896c7d722571f6438950f785361c5e32790f70e2d44a6308862c8f671ecc2fc475f8f7a1d7a3b5c76b0fb21b6a340c6430d01449e3b887850e4d44963ad91238fb21daa890c64705a60b5414a8206a23f1ef438b511d805a00bc297511b8366098c103478184c2081221cc50b0f761ef43c0442f885e02e421c5119803600bc1af511785a6443404381ab04c2081a88ac1ab044e0812889c05b01d201ba86fc33921bd3ab6044840706720f2a754cea91d660e147554ea99d5a3ad41c48ea8a22309c4887c6ed0f8a1c3216bc64705ba0b5a886c64705ad442e321868b22130b7c3364ead871e0e0c75651078e8644163d486cea2070174203910186fe43fe2ae860ea1fb02fc0628032a1f7184c29d90f98c9e1e2c87bc7bd0f9d06be0d681af0c1d43d655982dd16fd43ce20880cca1e3182423650ef94ca0b7459a50ed80b60ea403950eb8c3218d2874c403086d439e02d80e900e5439602d83a700e5438e3e28750a1c3097c2ef50df8112101c1e150dd8ca2195428d450d8a1e143433650db880610dc05a84fea1a3022419990d0a1b3100402e839706620dfa86bc05b01d60e9403950d580b610041cf837ea1a7016c07583a500e143461e983ff0785433e32783110f961f3439a4495896a18fc1da85ad092a193c3b590cd8fb21f22865c26304114326308862b0a6a431e3dc87898f9a1e22862c64f0e121ebc3e850c38c0a17fc2dd90c1899a19b285fc60906fa174c2b150bd8c7e12d41da849aa17712c424b442d884e10b406650b98c5619d485bc7b7216b1f643eb50b381fe0582858c6110afe12043174447888e112401950af8b5e290a314c6110c51) (ReplayFast.packedGroup 6 0x190c32381dd03ca42e452f8a9714ae055c3f44953928e01d4132804300df016c321806f017217724a3c85d00ea45a406e8953003645dc8b88cd1128e253c0f191ed008e012c66d816f19bd334603a89ef84ca190c32389ee92a701d413286430c8e254c4f7d147055a0c2a4a9d16912a645dc8b8807501ba21744a3894f03c6338467191b312ad257e32185d892af1914323895f02ae255a4a3cced1a8a078c0998946929f099432181a9129e45ba4a9c07504ca190c4a980c90bb9254e016807504ca037442e824900ae190c323830b061a071c8f6881722b2253e1f485dc90bb1914323817722be1be203ac0750c8a21740b191690c061a6c2cf8cd90b7e253c75685691551253e0bd8d4c90bb01d40bb86450c8e2a444f78a5903ba056437c864714b20b8c31c885d005a006c0e38cd114a21fa614491e48df305ec0bc8d3c8d3705ec6a241d18ad23ab48e940758df2078c0b1916901ba01d4676869b0fd101d637c81dd01ba09a403a8cd90256058c124805722d205040e88d751a8234a403f81a901e646842e341d1a2d2074403f807b22f234520e8c0dd04d201d409581630492015c8b481d11a8a46c409086cf0f521b0c05783f707f647ea0e8c04104d201d40a086f903ca037466c812b02c6092402b86450c8e06a40e881c7005200b40b285c70f521b3c4a785451aad253e09080f501e6349a2e3c0570d861bcc05785c703b51be666c81630492015c4f788170b860374354469f815e45d437d45c18f8a1be203ac5c12276016c021839b00e91a5e19983ca8b83058c8dd85c10d2e1a6e1fb83fb23c51a5e0b191bb0b82338406e8057049a1a5c676807f015e1afc360869b0d3e1bec378894f12a51fa602b8163049a01fc05786c10d3e1bc435f869b0df606a43f44953849a254c6a58cf70b3e276c8d9c13519f9352e3228603075a3ab48f185690aae46fa4a9c1a900fe191430181fb0b3e33dc75685692365253e0d4807f00ae093410787e983f6167c8f891e28d2f191c0438261041208348c58229005a068c8f6917722de01f467145c181ba191c0f185c1010e0984104820d2316008c016803122ee1a5c8fa807d0fd204cc69e46978c8a0fa41f883f707fa0f2c6ff8e0101ce064406645c183c6037402b864323f247dc1f483f107ee0fec8fd85c10d2e1aac6a58d4d0266254c2e1894e9a97191475691e11a9600d40998062a3f719146da8ead1b6147e603f87e9026635128fbc1e301ba015c1268643015e1af436086970d3e1aac378919d1a8a04cc0318953129e00142df81d6a33b015c126919ca3eb021c1308647041a068c8b751f3835247c62ab81daa3df1ed437851ed83ba078c67346ed8dca1abe3da86ae8b83015c12686430d7a1bb405783f707f6478c0f191c30b82171c52251e38c8a33dc7568cf4a19b015c0f190cca37746ec06e8d4323c605dc0c091611ab546ee323807900fa01fc6ad8d8b031a46ea8f1cd4323c6058c8f3824d0e2147ae02a8122a3d3167c6ce51e78c8a0fdc1fd8d9d1d5a3662388c0550e21478e07880f523c5479614c912b05811c7e3ec871ea3c745dc6ad51e18c8a022475683c71a320f5c6fb51df8c2e0a648abd1330c55433601b80628f6336742ab8df48d731f1c35c46a9a2ae09c22fcc5f90c9e43343d846778d5219da8eec6110d5244d28edc0e722e5476605786c10d3e1bc40ec51d78f8e1bea8eac057238546fe32391bf1981474e6ce8cf72386036488851d18d7a1f1435b516587fe45928e7c3f707f637d28bfc7470d4b02bc35286c68d471bb437a86970d461aac3a2917ea39b1b04057515da2ba0934323864522e2357c6d88ced07f6324c5bb8159239702bc35e86c10d2e1a7c355874122ff45fc03351c98f6a1d028e3c6f50ef61d128e2c07f049a191c32291c507e233046498b7703e609c438686970d7a1bb405791c302b2356a8e2cda11bee470c1fd86f50d461d141b751c38352075a8e0c55723794596041864522c946fe0f98b76a37b0cbc1b851bb90ba0984016820ca373015c32381d522b6068c6d68261041946de32283f707f646d66e58ead1b8d46ce3218aa9155a16fc55a51b181e203d48bb8d5ea35f290c0f98a06a35b018c8d5c003024146a602090eca34f02241ff80cca347468c05751a58f6a1b328d1c6cd0f6a1b028d0d10502411c4605786c10d3e1b34094427384e61a8c3885197830206146a9517f800e0db28b8c07d00fe357a8aec0e101b233e28aacd610302351a8a9cd5f030235128a6c08322991b263e286c89c2f06f45294d8980aa45fa69dc0631a4b02bc8aa86aa8d430e5c1b041639a76362469291530c0a36ac0b181df03c2341470b805b007a01cc1d0846e82c745746d586470c8645c46ed825d0d42058c8cb519f862e19e20b1c1631a4a08946df824f00fe015c0c88e1322964676057919b8d82466634f86f122b51a866d581631a4a45c46ed82251b7e093c69d8d89034a454c06b8d05007a46640c68d591ade03d402d805703aa1bcc03786a102561b3c090519984ba191c32191978c0e46561859193862e0a9a8b8cd3b1b1236ac0d28d250106058c32b86530c8e09a411d8261041a00b48bb8d6f00fa45c406e916ea2e3191c1308d2501060834011915307d2452c06681911c2545be1248de780ae453c0574d3b9a4a454c0b18229045a)) (q (ReplayFast.packedGroup 6 0x1f40c28413048a014c249825b1b96036470382611bd619c415c84910a9643643d84491815e1b143bd87ab0ba1104e34b84931c0e452c0c2807d00a6104c6da825301ae3532247c0b90505104e34b84931c0e452c0c2807d08262a54905441381b203446e591d11a350ae634b84931c0e123c248914b030a01f46ff80db08260ae46da914f1bd609742a9cd9d1b96078c8ce42b9a29601f40c28dff01b6014c12280af0d8a1dec3d58e0719aa18e4321864704c2096c6f58d9d1b9619c40f185cf1702174435482b90aaa154c2d785f88827124c6ff80db0d2e381c8a5818500fa014c209920b1b6a094c6a6c0af0d821ed43668d4ca417014c3238087041a36740118031034606ac12b8d81015e077c01c86bd22ce1f142a5920b0f61104e2498dff01b61a5c703914b030a01f48a280530c86191c2098369152a36d412980af0d821ed4378914f244a0c2c8bacd9d00a6456c0f18ddf062e372a8a7c4931c0e0aec33886430c8e2e0254ac0bf0d2e124c703914b030a01f40298647041a36740d181ab04ae360405781df229d1a5e32292330d2d1bf635786fc8d2f1a5c0ab807d00a6190c7009175080a4924122825f04ca098c6ea8da71be236e406c81a903c6060c92783b71529493e20280530c86493a924d24922e9485e06c83f3242d45d634b8e0100fa014c3218e0901b60fac8ba80cb048a097c13282631baa369c6f88db903c606a40c1924ea2eb190c8ba85dca47b0fac029832f24794936029923d870e0db28bac6971c12103c6fc919722e948be8ad921d0d4545d632183870d2e380419783eb00a645d49174de3862e378a8bac0530e861ea43678d4da2ea35320aac155002948be1b6921d8a9617628c0c0530c8e08346d381ab04aa48bc6c246978d2e493406580bd092606140ab807d0c8a4874131825f048a032c0298db51b96367406c81e30352190c32385d70a96459c26c8b808d2f49341328245019602f424986450d2e48946f58ded07960cb48c04697a49a097c12280cb017a124c0c2807d0c8a48f434b9250a45b48b4057525180a6190c6ff8dcb1b3a036c1f781a903c6493e4fa9166a47b49341318493030a48f2926c6430bba18142078472a483191c043820d0046195c3298647010e082410680cd03564902925c01106d548f691e91faa493101440b5247804a0332922c21100dd490e13285dca483039c121523f8c8e021c131820d0062191420583caa47b0fe4249807d0c8a48cc918c0530c8e36d46ff808704c6036c918523b848a177291cc405246f190c91ac2630bb948ce044840b0d2d460603e80db070e4602918c20d070e36740d582551b0248be05781df007248b636086af00cd48ae68f91651c11354e6dc8d151b6e124c8b28db48d8f1b1c0574d4d9aa6124c6a652299ab20fdc6a65227a3f60fdc6df51498c8a4522912c6451bd237c475684931bd5488e33884e2a443014c0998122a43f02d4063827e877f167c1df521d87a60f1a871c50721c5486e3578754a433014c8ba8d46a42f07bc1c691cb80a6472a8bac13322e9473e8e78dfd07e6381a90ac6bd015d45c68b88d5f0352459a909cdd90abe371a908d21104ae09646ca52119b5609546f9520b8d56482a907c2bb05d948362cf8b60a28b48348a25167a2ce075a906c60703220aaa905c37f0702019a904c607240f0b8c155520580a6077c01c8062a4070aec17452018d5e1c3a8ffc13301ae078c12488488bc3152c2f051fd84a2091c6e151f98c8a1a5a8fbc30f04e946b628384229093014c8d6877b0dea07540078005109146b602986b30da246b28a5c3fd229547c60298133024d1cbe3d4872ea3db02d406382828e031dec3804d7b8c8e35ec6d69185810e46128f2d1e51add46860d591a0a3cb0aec6df51e3835608fa3a3c7330e8d474e18b8282a3a3020c3238225041146fe12f85dca377474405751b38d7e02ba871c0af0846438c35e51b19b5a0aec6e151a18c8e021c111820aa2f30c5c15551778d5e1aea8bac0f5024145ce15d81f8a2df0974185514780fe07e2696c6111a59435e17283109aeb096c1064d6d8fb61c863e687209ac746943724d5181ca3542116c08301ca08b48b946a58d4a1d626abc4ff081a11ba6a8c22d04fd352e3158d418c9e1ee43e687ca9a7b18142354d2f9a5e04d409f8ce09a5f35440998cfc8c5b184421e847f096618b2353c6a70ec134b630f862a9a5346ec6c7476d8f9a1db23ddc7bd0f75349e36280ae8ebb1f343ae4cd98c2e0a2414d4cd18c0e0aaa54bc3171ac52a560ff86fd0f6a1bc452fd1c313eb152c2eb49ef85120a624f5cdeb07ee37ca4f4c1a30415278e321826512af10142ee47d78fb21f5c89a4679816a435a037c06f0cf1254e0ac84db1ad9253e20280cc8bf7091c1248d8a80eb01546dc91b1031204a2037c075237609942fd894f12a6278c6a18d5b00de33ac099895680df00fc03749e39ab605a46964953a37609948bb802d003601bc67581c703d235ca4a7c0752376253c32289eb0c8627d432a8651080a104428b89ed09aa369a4a7c0752376251e13288178c8617722fdc07513de46ea03ac6550bf6181403a885d128e254c0a08467056203742de82e30c8a18e4323881703ba297c54a8a5d14aa055c3f4c6170fd1205e8b4881713d2253c4f1810f1a5d297e30886450c72) (ReplayFast.packedGroup 6 0x493415c8dea93d7451430386430c8e27ac66846c58d8a36e26acc24f22b5351632291cf21a237da6a1c0ed1a2934be39f8d1d8f8e1d2a68ac08704b603321e3c089078d173e02983870b9d1ec6925815a8dff014c05786bd0f8a1aac033800522cd173e1b4836b06de0cb419785cf0f62381a37cd21d24790ede02986bf0d821f1c3da86d50e820dac15cc18302aa01f4008832f02b60aec2a9415581ae191415c8643228a055427f8501029e017c1db85bd0dfe3454502913b1d5a1be46978d291a3a46dc8ff92289a3b01f402980af0d7a1b043e287b50d561b8c3668d1d04c248640f1919d00c646ac6a24d1da28a190c323830b061a068268ac6ff0c864514303864713d709748ca46ff876e16f468a92090c8a37a46a18ead13d50ede0aa92090aaa251c1db46cf928e15521dbd20902aa19146ac8d1500fa36546f48dc31d5a48dc2fd81791bd635246d78d1d076e03d40d492210d9e1ea437f815703fd3356301864319a9350e9088d1da41201f40298d491bde03d40c0813722f93466003836a902f190c91d46f5870e0fb40298817048a09941318daf1b2a370c0d481e30dea0dac196832f0b9e37aa37ac6430e8a1dec37a89f503ad34561b4913a8b9f19141e5c0890795055690482b90c06190c20684110aaa05542e78cd59b8e36642b481e3170328fc52185bf1491173e8a286430196191c90482b9081a33540aad209057210442aa840d0806180c0aa85cf1b9e36842b4855703c628fa2e7d1450c86032c32392090572100c0aa8ded06160c5c6f041558572104420185cf241215540aa8253070e102420683e900fa053c02986030c8e15a45c0859f152a02bc0ac8b789703014c6e58d9d0f62078c8e24a958d821ed43a0838700a62a525bac0af0d821ed43a08387152b0cbc1b545cfa4120ae40aa8409019645143218647152a173c6f5830b062e377a2e7c2b90822103430185692412155406591450c86191c2cf8b750aae173a54ad209057210442aa815504a60fa4065807d00a6056405786c10f6a1bc48f98a9482ab0ae4208840302aa0e1c9048555081210341f480cb017e053c30186470ad21a6c104820f168e05645c0864716ed2d1e502807d00a634646e58d9d03c61aa2502c24d04ae363a34dc05300be36b46c581e30aae45720aad209057210442aa8409081a100c1f4807d00a6180c2b48157169e2d1c0aa8a051b16095c68e869b22fd05560bc8154968f1954329808b079e0f9c5a34b4f8c8e350a5a3c6430c8e2d245a785bf168d055690482b90822155420483e91a2a344c12b81549b6b100c2068df69b4b02248fc4d598c8646fa091c0531ab203d409181371c2136162eb8d8180a6152c8b381e303ce484a6bfc0b91a8f032c13f4d438f622dda69ec0531a8603d409181371b49346e0298dd31a8e04dc0934d1980fa014c05786c10f6a1d041978d191a360daa68fc0870d7a1f1435580530c8e08340d58d73007207a40338d1b8716369268cc32f00a6344605786c10f6a1d0469e4155810e01f402980af05724514323825b23422814104820d041e008c0d181551a3234446fa4d198caa19143218651081a13fc06680ed0a35344635f87c70d321af43e286b700fa014c6bf8d190072346a0aac07d00a602bc35f87c70d32344401c8d1f1b3a0cbc0aa4d1f80a6155c0ef91669a231afc3e3869900fa014c6c08d11065e00d40aa4d1d80a64702522c32f148a0e2c7084a4580a60daa4a9c1e310911a5e12582551b1d18e602986471b3236c46e3808704c608340f181a303ad154e6da923924610ae632286970572254c7568df90aa6291431c8df1232e384c6d3825307f601f402981a91a3e155c68e91668c73291403e81830c71291606880db245518e67098253148a19147568df907f6014c05786c10f6a1d0431c4b818c86191c5c085bf16f1354e1e483cd083d18e67098df907f6014c6d3855706dd154e34b82b91c2619144a98ead1bf20fec03e8db91b4e095c2ab85530d8a37c40c186388aa70ae46dc895301b2154c12d8dd48c73369c52286451d5a37e431c91cb1a3b078c6ea4a458c8a3ab46fc838721a2382231cc6451d5a37e4044914504b6460431c83871c11254e06b8952940b096c8e849538d2e0ae47098e0107ee34746f886c51b72167c6d386970572384c3628db900fa053c32186471a3e37540f18a45233a254c5024d1fa28a190c323825d1bc60c2a362c07d00a6191c04382611b4e083412b81a3035636140ef81d50dea1dec3628179015d347634b82b91c260fdc03e818300a6096405786bf0f8e1bec6d38d1d1b72167c15d81a903fd347615c8da70d2e384c1fb807d0306014c12c80af1a3a37540f18d1e9a9b02bc36087b50e82470269ec55706e1347e0438259015e1b043da86f10c8e1aa4107820b0346075268ec0870d7e1f1c34c86bd0f8a1adc15c807d00a6191c12d91d10412083468f820f034600d468dc4130762055266acde906160c5c6ee4a95a28a190c32385cf9b2a173c1854639811219141ff80ed248e0f2a2e7c3171b2515560b18df280eb1b3403a8d448573191415c8ead1a79154e04491450c8e033c06c80d101b6354c1068023019a0ffc6e791d11a39104e01a808e8573124c34b914b030a01f47038413057236d49048deb04ba035c2a944918a02138215cc6972296))) (q (q (ReplayFast.packedGroup 6 0x5e44f5807d0c860ae46f8855523fa178434b85cf1b291a5e03e8053015e1afc3e386fb0daa0edc6f882bd13d6055432286470576224c0ad800f03f2083c10982110d2e190c6c245e1876e05e403e89eb0aaa47f415c8df10c86173c6d04555876e05e415c8df10aaa48dc6d745558aaa0edc0bc82b91be20af4125923723f6362c4fa838100fa014c05786bf0f8e1d2c1db8df113d6055432185dd0bae02dc6c085538866004c8b642b98572154c4f591fd057a055403e80530c8a191c05786bf0f8e1b5437d85e11b2a0aec449815b001e07e4107821304221a5e68991db1ae5178636087b50de21014029864303c6297a2a9c2bd076e055432286471b4217846f642b9857a055403e80530c8a190c2aa84052472205c6d78183015e27d435f83810f8e1b543a590d1057217742a980b7077217ee1e684328aab0af41db86471b4236dc6f68255010e098c106818303461a6a15ec3b713d605548a286450c86191c6e78cd30bf61a5c6ed8d8f0dea371c2aa84010e8236b42cf8b61193228bc15e81e703be37646e0839d17da01844df82b11602325c14c861f22ad1d0613092408deb363c6ed86570c8a180c329864706d2155c2b48c9116be28b40ef86f503e2167c0f98dcb151e459411f46f59b5a09846bd46978bf60b8c1db89eb1b9e16f420286ce8bf727ac6e1818300fa014c34b85fa876f181c1db83e907da0fc41f59149128e0aaa2f0c1e31bb9155632291b4876f27ac0aa86450bc215541db8a310c73078c69443b7876e27ac2f0855502c6335439e807d029e014c6c7863922aa02ba31cc0530c8e1b043da86f10c7236b40438261041a35ec0d181df03a918e63228ead1b96055452245559a9217849088639076e055403e80530c8e1d042aa8d950dea257c0f180870a961aa48b3820f13d11d062f0921100fa014c05786c10f6a1b3435e87c50e1a18e40aa86450c86191c64e8b6305ca09d40f18d3c8deb19142aa8de91b5e3ab454a469b80fa014c05786c10f6a1bc40f181d48c7327ac2f0807d00a6370c6ed818304b217ee05786c10f6a1b3468d45e1876e17844f585fb128e01f40298411081e36646fc81e3049206148fa80af233636c22fdcdc7081e251a2f0cd49076e17ec34d89eb00fa190c2f08d95246e09242e78dae8bc30edc2fd824b0bc2190c1db85fb0d36175c2a585dd04c601f402980af0d821ed437889eb0c7227d42af83931b791a6e4f5807d00a6190c0658411081e377c6cc8de904aa078c05786c10f6a1bc490e8d9900a6470c31c45fb93d601f43218dc31b8e060c20792371b5a363c34b85cf835236121dbc1550c060da41db85cf02c615a44af45e185761a6a2e7c3b70bf60da40aa807d00a6180c90885690b9e281405745cf8d821ed43a085ce876f17ec321924313d617ec1db81830de90ede1c389eb00fa014c1db91fd015e1af436087c50f6a1aac3a085e10d360aec6ca81e31a32019a2f0c07d00a627ac8fe80af0d821ed43a086bf0f8e1b540f8815523621ec21dbc9eb076e178434b82491b2917861db85fb070e01f40298643015e27d491f82630bc2374a4fac07d0c86362c0f189f50dfd0ede4f58dc31b5a48fc1db4a959bd629162cf8c948d370554322864716c517ee1b481550c0617ec2b4869b140b060c2aa895f8c8a190c64e8c950b7e324a34dc9eb0bf61cf403e8053015e1a6c36087b50de2257c0b191f31a51257e4f585fb0e7a1a6c0f8807d00a602bc1b486030ad20e1c0aa895f148a28146d38d951b56102415d8a95169d29161b486030ad219143238d8f2362376c2ab8b5e92bf07c44f5873d02aa257c5028d951bee36aa502c07d00a602bc35f87c70daa1af43e286ab02aa053c0f186ff00ce155c001855523ca056a4afcdc31bee376a39ed211140a058a34dc9eb019602fc323814f082a0e1c2fd869b04120834107803100fa014c05786bd0d821f143da87510e821cf45a38a451c0d1cf61c386451aa51a6e1b486030ad21a6c6df45fb81960e1c4f5914500a6190c32384110bf602a40c28ddf1b4e375418581e3061a1be49178db88df3032c05f8647041a08240d1820f221d17ee4f586f903e21cf42fd824f1b1d1cf637c91450c86032c3238d7d0616102c03e8053015e1b043da86f122ea01f40298b748df3191c06586431afa102c05f838713d601f40298de3041a06ac4af8df3049236746b9803903d2019c35587c50e7a1be26f9c0cb13d6014c6c78dcb1af60cbc01c81df00ce1aac3e2873d06d5257e06580bf0c8e0e1c8a2864306160c346f18209041e102c02980af0d821ed43a086f11be6257c8ac854b03c648f46ce4df3819602fc6c78d7b03be46e26f1c6431b5a362c12481e3243a1bfa6eec2bb140535f620580cb017e0e1c4f5807d00a6191c6ee8de3041a06ac1db8d951b8635f412481e3007248b21dbc38713d601f40298697076d377620580cb13d601f4029864323fa37740574de3881627ac03e80531b5a36bc12583b7876e02ba6dacdb51be237cc6fa8dfd1bee378a6fecded080237a26fbc6450c86191c15d867116cd37d66f88e0d080237f26f9cdb7080236c26f8c405081e37da6f7c0af1a3a1afa6f1c6450c8e37e46dc8e131d5a0aec9068e0089bf141c26f4d49830606046a44ddf830606146f84ddda43a374e36087b50e821afc3e386d5247a) (ReplayFast.packedGroup 6 0x18ec85c47c58ad63aa23dec647222d04860bd81208aa701742a943b780ba0eda3dac17b24411ece0bd91fe882701ec20947af8c821fa23d6c63b12cd019e029806680c7014c031406580a60192034c05300d1169e31e85a68b4b18f42d245a38c7a168a2d0c63d0b41126631f84988a6f184c29b45398c2614e20eac05703a9023e03d808e83f701fc0fd415b80fa056a1b6c05906d90eee04083ba86d701641b5437180b20dc21b7c05906dd076e02b81da83af015c0eb41d980ae0762094c0550251049602a8124824f015409343b981020ee21dec08107790a7630b829c8537185c14d429f8c2e0a7a22fc61508bd117630a845c88b7185422d42998c2e0a620ffc07f03fd18ae308862a8ce718ec33942bf8c820afa24dc63f0935125e31f84968f5718fc85d42c58c820b12161c64105850b0632082c08c5f184431744598c2a116233ac63b0ce907f603f81fc8a77184c29d45338c2614ca29ac6130a691ea63de87b28f171ef43c547858f9a1f2a382c7cd0e091b763e686dc802b1ed400a47498f8a485234ac7c50d291cee3e287488e731cec39c47298e761ca238ec73b0e391c2e39d870a8dc31cec37047838f0a1e0a3b8c7850ee11d863c287608dbf1e1436f47a18f5e1e823cac7af0f291e363d7878c8f371f643cd47338e661eb23ccc7330f311df6399877c8ed31ccc3b447598e661d623bdc77b0f551e5e3bd87968dd71dec37547798f521de23b3c7a90ecd1b9e3d486e68d331f1c34c46e98f8e1ba2327c7d50c9d1f463e9864e8f971f2c32747cf8fa2193a34ec7cf0c9d005634e80148d331a6400a46958d2a00525afc0571ab12d3e07a805523212d1e071803d22d527be30b89ee952f021c88d4781810e1e0254ac08722292a3e02790e4878702241e14099810602622a4c61b0a910f1604483c4879302241e4420d810e0832102c0870409081e04382068413021c104420b810e082a342c6430d090b4e32382d28cff190c33f46838c861a0a319c6190c65119e30e8466894f191425344a98c8a12a2255c6450955129632284a486ff01741bf407180b601c203bc05b00ed025604180948127020c04940978106025a039c05b00e518de30c863685b3191c16c42d58c8e0b52168c64705a1297e04290b282c302140b0415f810a057a0b2c08502c912b632284ac8d87021c3614a458082439a519c0eb235101d603a8d04945f01d467f4a2d80ea33f2502c07519f1280e03a8cf693eb01d467a49e980ea33c24f1c07519d9257e03a8cea92af01d4673494780ea338242ec07519bd20c603a8cda902f01d467147b180ea340a3a5c6890cd91d062db866c8e7b0f8421947098f5e1c22398c0d921991bee2dd823a8df305ac0b48ed08deb13fc22584aa8de31dec398432984aa015c0c192030652456a36ac25503060aec8ad82ed06531bc43da872c86430ca432f83208d9f0104889412181e604b409046cd81ca0a0a362c02f06c91b0e3238d748d8301d467946bf873e11ba35ec37908dd02be05786c30f521de426e469b810e432a34bc04321a518e602d804100e5178604386570ca6191c8c382088aab1b0c0574553874201ca1dbc0ed0802033215ec0ed0573100c06641f9a376023a0b1c25f050501d642e80d703a20ae44f586451d5a334403a80530c06356c6b38d6103c609240fc81630ad20fec2ab9171106247d215cc0d7228a0ae48b0864719a245143218245061601d46ad8249152e358215cc1d113d6334417180751ac235a46ad82b907d20fdc36742b983c601d46b4808119a2014c05791f50d8246646af41f9881636920e8d14522c105568c186aa8247014c040917f247901d606b8155228a27ac03a83e9015a334415c8163024607e41fd91e70e82489c0f181d08573334403a83e9128d07e603a83b70c8a38341fd83f71a8a3ab46ff4123a36e376a03ac9eb02aa0af409182b902c61cf403a863903a3014c02f86450c06190c3238a03146628bc2df81f30b3e0744516407593d6048c15c873d02c60af41db815500fa053c8a280530c8a190c0fc80750e82362c0f18a33145e16fc8a991d880eb0edc15e812303f227ac15c873d02c601f4029840300ea02bc0c286c480eb451432181230c8e032c185830d076e0af40fc8401080627ac15c873d0d821ed403a85530aaa36622a9c05303c61be20fccdb704c207e215cc643024609941db82bd0572091c4ab807d1a9e03d40c0871085730af41db812304ca278c0fcd1450c86191c185830d00a636dc0439169041a368410781a303c609248874123876e05e415e807d00a60ae490880af0d7e1b043e387b50daa1bec37881230aa607e46f68de91b2a078c8e185cf8a9643620fcc155076e07c46da921102f201f4322864705762d840ad800f03f2084c8f085cf23d236aa2e7c05303c6456a2a9c123076e05e403e80530572484415e89eb02aa451432285cf1bda37a46fe8d951b5e3ab492081e31bd602dc86c80af0d7e1f1c3a586030a9615948b3839d0aa5173e0bc807d00a60ae490880af0d821ed43668d3d02460edc0bc807d00a60ae490880af0d7a1f1438682bd02aa191432181e30b9e47642a591431466191432385bf16c20b9413a45cf9c1a47642a5895e8aab032c68f4123857205e4908860306d215a40aa895f00fa014c05786c10f6a1b3409142b9876e)) (q (ReplayFast.packedGroup 6 0x495c48152619526495c53d525f98a6495c60c525da45e4964916c44b2459496e205833f0789496625b84c118a5495e2f285e7076a16b43e787a10b41459616d916492e725cc083810f136525ce4b9810915e9495602d8144a4a71ff408787f0a4a304240838864a49f1ee43c48532a49b191c16d866ca497110c30751098d224422924c5210a6548362f485eb2419491e17c91fca483187c314523b86860d4c01946c580361b1291cc04901311c5e30b8716a46f4044813859f206148ce3478632a46314941bc85669b833704033453b837614ea2fcc51f0c2617e2917c443245b13b4236522b8852146a914c76108b123662da88d8a44f1ee438a8cd89a9335240d0522585361c743e1912890a316b44285223898612dc46952218106021c11f82390b7247ca90ec78d0e3148663bd8d26a42f05ac7614921907615ec49047178e2e27ba90ac7ff120d21e638a89ee905f21e40dc81bf105d21e640d81bb10f1484e29085349e833d040b58f410106021c0b48ec6a1db12e430884770fa21a743b090ec91b316bc46c5209887a116a3ffc089010a131c90447f3a4261fcc08787fea42704240838868a4230ed42d2520d88b60a6c905c71d0ec5482622284aaa40700a40e351ff806a018a8fec68b0d0547ee14182388ab7156c30751f98f9e1e342994f418106021c0428ee902de3d028fbc23f017a02c41414ded87e637b28fac5250c1d47ce00c8029039947a685c85a2895b0224042844b09ee12b28f3c6412381471649085ab126d3bae0418085238a3baa7a2c71d1e89479621b83e6a3c30a2487b51dd89aa125a8edc089010a476622584aaa3a300d4032917708251a9e353845aa39f02f4058827ea207440c34e51cba2aa11627a2c7c30c553bae7a2816f1dd547160b4816b1d99470e221846d08de10346dc51c18b5e07cc3e4871f057d46fe0d881b30c1d46f630781b322191a5602b81a50d2936e61988db8a37702041fa8748a37309540c591cc89c3140c27051b7831a0b340af51b58c4619d28d8c401086546b612d8223035608128d5c579180546a62b9856d17f91f5e3eb87b6a18f431c31551a39daa04dc75f51a180ba11c28cec40f0cfd466e24983b8a333012c08d5197810e098406640f581e603d4760519580aa45f237ec6fd228d46460278032a30f1a2433f51818a56183a8bfc0b9016e19f42ee517587f615341b65157880e455a8b9c17b2346049a8b8c2cd0f0145b625c850b0efe1d7422f42858b460b8c0f882d084fb0a1405b827ca2cf447c39b516585de0a3c1685161964245764fe857b1625456e28f8534823f03dc0af4119823e006c08c51598b1618ca159c68f056643aa8abc33906fd0d9e3c5879e86bb0d7400f8366a2ab1d843e85153898e1114233514f8b5638028a5c75d0f1214cc2f98458a2930b9416151458f9e1e842d251438c121524027833506bd44f6265911b8886119a88bc723222b447c66c511385c60b4a887c5290065441e26a8498a2071d7c22d51018c3e44a2879c26106151d06264861b0e8143b63dd845b0bd244a2872c5290a4e00ca869c4450949433622584a6a1970b743364dff896637fa85dc10f02e942e63d087cea1671c7c36d4ea98c9e17948944e138f920a2438f82c49c2335043144e0d85120b12700c08100fe3802704cd412251381e3b787bb2251380629085a49bff10f424d4dfd80ae1d148e489e5239a002c0eb4df981020fdc3a44df78036071a6fac4c9095537ce02480949be3012c0e64ded865e0e346f5c36d02aa019a3e9c0550fa6441c0944de98c3607326f3c03d0129378e12f84050bb5377e2508a5e8a3315342e645138a3219742894ddd81d2376e02190e49bb3061c8f54dd58896131427284a49ba7057c8af80ff0949373e13f80cb0865372e076827e9b8f1584307433d8a5e183a19dc33d0676183a6e1c74706d537063c981d69b7f0cdc1af4d05834a34149024dbd81da0a0a6dcc39906fd36de18e866c9b6b1a2427686829b63093c0d4807f1bcd36be258869c9b5b097c13f4dab8d161a026d3c4cf0cd93696147910c9b430c5c12e82829b3b06446c24d998a960dfa6cac33706c5363e0eb801306d935f62088d7c9b1709242a785cc9b0b09948794d81a2a207626bec67d1a7935ee14482be9aeb03ac8764d73899e119a6b1c031039910c639a8310846f10042184235846e08d43364d618a96164a18cc3190cd9356601883609a9f1d2436386ab0e8e353a6a9c39100d1353e033800706d535266b191ea9a8b09242a7911103ad34f613285de9a53008c0e345438a86073a673cce700d1347e0d781ce9a371abc0334d19881e344e198837e9a0b1aac8c681d49a07099411ec40f019908e611e8669047133fe198839906c514e687c853899fb15141b14cf987c2025267bc0fb0c1d33d61988362866f0cdc679c3350c1d33c60318815169d33b634390ea99d71a24276867e99cf1aac36491ea99c712d43c24ce18de644140944cdfa3de2d7a395d1d70e55336e8d2812883f301ec0fc4cd580ae459a669c05723b119de31d86768b8f095c2e34c9780ba4402648c081242d048e1f981228d4701643514bed8672440a36ac0570da92dd603f917292cf0fbc8d647e9849647da1dfc081077d1f661fe92228fab01648f947d387ea46f23e6c63b23b91f2e02e913c8f8f) (q (ReplayFast.packedGroup 6 0x3a663a191c9220a4734743c00923d5105e2808416887314842d58534882f10e41c080c5016610dc20b4e578a4a15226b0c60908dd20a674c8e86882f105c20a805b1cae3aca21cc8290ad6105c6b0838b08723df631787c10f0612f42854eed84aa212241ec7b31f6510e66b0838b105210e420b8381082a03140598023086e40fc776900703be20f2776c5451be1358620a8e57082e0e046b04e57890211d494988f09ac30314059805d1cad20a620b8381018a02cc02e88291ac20e5472bc437213135861c080c50166017421b909a90530e2c1c68417070203140598437215110e620b8381018a02cc21c8829071a10dc7be4d118e2a0a7a414c41707020314059805d105110e620b8381018a02cc02e8439105310dc7b84827899e446a21cc41707020e2c9358829087210542ca44399eba15ac20a83550a8a3d540ef883d104e18bc25d843890530e2c1c0926b1eba240c7aa81df105133f667e8395071641fa67ed07d071a42324a0c38124d5240e012801719f921c69399274905345b441447e58a8a49b221fc16f02d23bb220bc43f072221c420b444182663cea20dc61f0ce5105e21f83930722105c20d838100ba009400b909f08824a4c1b1444180ba3ebc0bd90370a8a40149309204887f142420b805b00ba3aaa20bc417083610541c18385070e24ec31787b90f6e1d7485a9291252a23ac25c845f08b217a4220843f087a240c3f2812d1ac2202a3f2c7e500b6014472b8e4b09ee2504897867302fa09546884d6182560e040bd91eb0da61d1c6b08370a52b106446d9291082a0e041aa8594a5230e141c1838700b63ae2946c2e522694a2e19783b89b1306046c45283818200840b052278e2a0a627fbc1bd13dd3ed6913862e9e6f3864718c16b1c6138760b781691c3937ae00980051bd514ee2d9853a9d6f1aac8c1836a90cb16e4885481f839a1fe62dc866c882b18d44328eb71e6e1fe47da841500ba016c40f8ff707564a0a7fbc80b002e008c94c81df253607342c592829d6f3cdc43287f9018602cc02d801700463adc74192890d0e18cc31a92830b160a0c74a81cd1ce2077440fc81f0fcd3cde43287f91f6a3cdc405805b1caa008400b812d252e390279bc80b10e301741c381331f5d21968d082b125151fe641b86351f6a105402e805b002e008c43887f910ca0eac946858b039a3fdc79b8509100921c602d82b1029521963f8887108f24a4c432528d882a017402d83ab0b1624727fbc1bd0166030c141805b251a39a47c98ff7026e0ac4405528d80b6078c7358e49056204d44054e7f80ba016c1c183911cfd3ed694682b11f694a3e0ee81df1d29230690e82988ff31fe494988c09f6b3ed440547f9900a1fe494984750ff94a2606280c100ba4a227dad29500b6008400b92911f6a04fc09a813b252e38ba7dad299253a04cc40f8fb303ce4a3c7da529da532030c059805b1d664a3c40f8eb903ca0a0c74a5291a52a030c02d80170046073479b929125364a74759881f03ba36f474a529d83be207a94dc05b1f2a04cc738529181663cdc00b8023039a030c02d802125224a6c949811b05064a7471981311c914a760f1813d1ea54a469499290a537030c059805b0042005c0ef81dd2526046c1418e4d026238da79bc01700424a6494b8f36a533016c74181331f394a5e949811aa51f0314059928e9e6f016c94b8e4b027a3cda94bc05b026e04c471a5295855e4a32949c05d118b110c23748c1918211f423c88c49183238c24188c0a52320ac23c8828a51f162c21b50759b7a41d2946d1a125170314060805d21d61a1c944c4ff250f112c2375285825a393a79cc13302723ce2670cce103b5207e415819f103d3a660ee8e98a50723143fc819f11514a060f28e68a4ff030c0598282a4fb0b6c1935253a4a2494a93dd20b19b149e61819277851e0aaa93ac05b1cf640640f48fe8a4e7078c0ef8ff6a4e30174937c5250acd417e0f1905ea4db005c01181cca4d703140598436a4d30be415452638d621d0c1c3836b000e0192930c815024d497e1248cd48d471a8c0eb52578c1218340da5219851e0b7416951c1834a095c0eb4d1b883a346c3aa4b77807a038c0384901a1fa0dfa44fc40f06fd128625081668e47124c0ad470380aa06246934511889a0cfc30743b381f2007408a43af849e076a136c187025107de071807283eb02042cf81a903ea075c0fb86f683eb07d40fd870303ef1ccc2e641f584da48642e641518c4218443448db519d613b4132815103ee48bc15f8b771146227c5ab85d3061203345bc81f5167a11ec1d7815316950ebe2f485e5097e16b48e542bf860636d20fbc4af099a131418185bd16962d8c92b8b7883eb14448d0842c82a336d46758151061248b492e826505c613b42f585e9192a24cc49b815705821c8c3af9267099631d422c847b0a2610b460341538856145a0a8d22d24ba36d467582650b7a0b8c27686210bd617a42f285e70c220c2493384cb099a497c93192690ba647044808907120a309c06685ad019e193c3e487d10e521e6c3b082bf058216840fb81f502a2054c1d983af239a0054086845ca383133493185eb0bca4704930866b0cce0adc92b815711be0b0406687290c9e16ac61a851301ce03b411f824303860832934cc9324ae30f2933c4ed24cb1a2428a526391b6) (ReplayFast.packedGroup 6 0x2a56025811c92a7254c65c85b11881254e2d685ab1869251e2658466922b12dc4d749038a4a158a478c0e905051ef688682230f79227e5ff91a917f5128607f84a0910b016c0718d8490e30e442848422907b4544093482b834a09540ea480581c6379a0e5c2230a8a06ac0e54801888a129a3f3c18f023d1f9630783370fc314b4019473d8abe227a2ecc01f0229175e2eb80cb0bb1105e02183a700e10f762d885328593188428f924f0c55009601282c9082e1cf41c58f9d0702016c4a383871f660f747d181e30206051409c87e68e7b016c1c08e550706394c39e816f1c351f16259843d08b10146259843d00a11d6e0d2908c8e63128c0b04695858e2a52287c17b0fc10f960bd8d48825f01ec0408efe80a31d7422c4025870201441648025070e0e2c097909f207e4914853851b05920e1c1c5883d0a1d04be0288417004a04bc164838b01e6040c02d8145248a0f9489e84e50ffa200421e84b308b21d6c8918169092d10560b781691de10f961c0841702060f9439e909f21320b241c68387082e00dc1c580c3215a411479590a120ea01ec19787310d561a543f2900a80a349140288025082e04bc081805b082a05144084131a48a1052028c381018a02cc21b802505920e341c3838b070201743e2847109a64a4c7be903f120620aa012c417020601440988381004a005c438929306bd04c640284170702427c098888511c71a3428d4885820644f4478810f110904c6028805b082e04c4081847b227a05143fe4805882e2014028487180ba11c441384d3082a238c23a847b1229201609881030702017402d814508e2134c40284e50e7a4a0c4384805900a1054240881090e3016c70e4051882e0b24081838100b601441f683f31d660f94758405192a6016c20b8103028a014443847e181ba4652028c7e102f6016c079838100a233f48be80df01a63acc39e8e2a99fb016c741824904aa3a5493a8ea692a704b420b49418c1a0aaa438c41700b621c44a0812f02623a824a0c2c900b6393c1c58fa890e341f420b805b10e20e0439e816f1c4d1cf606280b30e7921c606b82c9071a0e1c4a088712052422490287e51ff921c620b80371282018c02d86c10702254c1ee87e510e10f767ba8f7f018a030c0598dbd086610dc13f83dd2211254e02e8cfc92831aac364841705920e2c02881211f511bf60c491ea87cb009400b83d321a2454c1af43e3845634a2164c2c91ca2105c09c80d7018202cc02e8021002e05bc0b483e3206a3eb478e8fdf02f6024c0af820f056e0f9411682252006414c90281a5049e1bf21f2c05d1f5a40d4837894112a50f8e728805d07223ebc1648e7f082e39441f1839102de01741f28f1e99f313241f343e5818200840b082c91ca2105c0598017012a024c2dd83e520fa132402e805b13ea0e047bf929087cb0f94059801707b202521f2c94102f60e4409c80d700ba33e41f283eb212533e6040895320d9250602e802104920954127906b236e41321f2c17b01e604e406b805122f90f8e0b4813901ae017402d89f50166014400b8d65087e3f047ea8f8b012a05ec1f183d907ca3f74948808107d63f3c39882491a490b261c080c501860304059805d19f205ec0bc817d02fe3e947c58fab1f622504941831305920c2c2748436928339844a04cf98702031405984371e1e33e47308e51082e1b943578eaa9a53005c6944eab8272030c06080b300ba00840b7843f1dfa057c39882db05ba3aaa787c5011ca2105c09c80d701860304059805d004206840b7830d19f210fc0af8e6105ba0b2478d830f1d5709ec7874e61882e33e40b783811eea017468b805b13ea14348d04cf98166005c67c4e5180ba016c20b8eab253611d402d805d1ca204c408180c1004205140b488051cc240dc238529b80b6017408180c100424a6c0b481611cc14a6e02e915308e2134c272841511c7238c24088f0a13f009400b84cb213d4a5e02e8566a52b085c0475291a4fe36de18f8db68d4b1a942105275862e49fa935c60908e5498638e829e882f105c922c4d3234148263159133053542a606c81e304921d248ca86ab0006018a84cc6910a2941f602e909920fa0e2c1c39084a0fb41f41c8907a8f8b017402d90a90f8a48241c18eb4a1530e2c854520980ba016c3e28eb8a1530e1c1c690a8a3ab06a466a5071849e47527bac0c501663dd2682c1df1a09143e34880c3070e0e2c83a850f24fe41c283ad075214d20f6287883ca2db1f5c696513b8042005c08a509f899a0d7a84cc05d00b63a6c75083831d3d42360ee925ea06f13940b0500780ba44ea802c13502f6068220bc4172526008400b811c9eff009400b861d0c360d8a7bac3df08653dc692289e29ebb12cc9044f5583be3ff2415c82b200d3d1e2f5829a9cff017481b8e7f2069105e20b805d00b638f47a38f7107223dca7a3c05d082e3dd41c0894100ba009400b913d09ca0d7c94183e11c7f3d1c0b58ece882f38fc1c6838b1f0238fc20b83811efe49ac1c38f5d0fca3d527aecf5d1057077c4154f7f870238fc1c583871efe44f42728f7b004a005c1af83e12506390e76a816b1e9538fe02d8e43200a10547208383211a38fa802c41700b6390c92a805b200a0e0c71f908d100a121c48a508d80b60e04012801709ca44f41af83e125063cda802c05b1c81))))) (q (q (q (ReplayFast.packedGroup 6 0x11f45fb4b0d98c612045f44add970a2e7a188c26b06212b5e644843d18c12b5656a8add161a11d457d4ad595ae3ec42408ad495af2b5c23d8af2970b12045c249a3939e268c23a89b8a3cb020c04480b1017e4792580c63f0c7a2c029a3c9fd0afe2b6a9a2c57516314d0e3088fb2a14713542df83b521452ba62da8ae8a68312ec2588ae2a67f0b4c16a808726754cf622192b2a6770a5414b8032a67314a40da512185aa021c89050f78c2e43da99bc2e30d053aa63e18ea8a66b096c10351218d160bcc89082d52667098c3404a9785a22a5c30752258c3e4892622cc450b5a16bc53f4c45956216d46225331999616bc55a532f869610da556caad0b5a16bc53d42858a4616fc14291b4a65b32542d78a92988733242d78ab2955f2abc2d685af14f92abe55785b518854cae2c28636a65306e414c4a9d8b5e2a72993c1af038d4c962929302993318ec31f8c98a6470a3c18182d29ca30a3c18182d098830bbc7284aad988216d4556532186660f2298fccb90b662ab283ed07d0bca17c4912531d9a5a4c6e86487b90bea489a98cc5eb11814c5e081911aa2b748748ad53038c8e4c0a98ac1bf037a27b2989c52d0c1d4c460df81bd13e54c3e25e84b719112b9657284b515fd4c3688682d304c2081a985c4bd096e2bfa83ec61120f94c263088e08a60f10642854a0d8af22832982c5af151938463088e10a6070a3c79552bfa2a60ccc0268360a0fb4afc34e85eb20f930fe30f8621187d4c060dc8a34a5ff130c25e8c30a5f712f497d52fd8206454a97dc4c318554be625e84c318654bde25e84c315c9444e2618ae6989f44d40a79112982b313c25a8c14a5eb315c25a8c1ca5e716b42d58c12989712dc25e8c4aa4930a3c16c50c78b56431c92452298b661e123c7d2290f1d4bc687c9248a1db043c8764c298e3a4bc2339c4b3097e30a2311c5bf0c4619ca978c5eb05314bbe085924aa5db04244bd52eb88ee2c22887c54906b2443a974c63b0c3e4afa973c28f054d472e30a91caa5cb03cc287446b86f211aa971c5791ee9168633f85bd0b414b2631092c8a5c311dc95f5261a4c2193a96fc7cf0f424b7629185bf0b41292e2d785ad14954b6e16d828f05de0b4a96cd0c5043d4b5e23b810f24954b5626084bd09863042969c4c318354b4623b924ba41a492a967c44b08e54b362d685ab185544ce89986289e9f3d3c0b58edaa597114c0ae84a6a59315b431552c78e361c743b0864f0bde1172962c5b105914b0e1818682a583043c7eecfdd08b94afe30b8e08a303191c1479180a57b0ce420383c49b4b05846d252bb8b561e1295cc30105a14ade31e85210b564ad687c8534a08b2204822891ea197191c86552b38c86183a51cc57f0ae628e2958c19d032a271a3d6d1ab0f594abe0888100a55b03dc08a52ab8c22184c58a52a98d0e1a0a454c02511514a9e12d820ca54b03ac03952a38c321a3433652a1889a00ca94fc33f07954a76345867ea537043c94852958c82478630b91e0a52333648998d2ca507102c1319282836706cc0d58548a507083401883caa4eb113c019526388ee11ec5f9524f88ee11ec5fa524ba2523f7e3dc87150eba3f7a22dc5f708b547f617991fca0df18ec8374f478f0a1a743dc911f1e8e18aa922c511079545568aa845ca47f0c04152520f8b7e329a8dcc5bf18e146ae2df8b189a2334443dc51a980660a5c8bec44f0c1d45ce3048100a28b113c08051078af245b2703c61f1c0d42e62d58bb4a15b007c0e650a79c1a44ac4f750a18fae44a284fc5230b7e169a849c71d053542360878c7aa0fb447c14d50758c22185457d506f8f0a1ee4696506d80aa45ca835c63b0f0a1ee49204bff88ea11dc5ff50538f7218a2826c19713213f563098fd4a08b185c7ea503f816e02d4106802d02bd40de0ce8bcca01716ac6504fd58c7a16ac7ea5003963216fc5914fdf88b63f762fb829a9c2719047094fd58a4245127e7c63b0c3e38227d9cd410c5d24ce49985ab12393ec623a847715b92c7e31d863d163d3ebe5898fad8b562c727d5d0072521346e06d8d1a90e3036c43842c98ada0b227d4c0db24c53e96225846c9f3b038413a4f8b80ae46e2270c3ef09c11f4e0c487d29eff0944907451987f614626a2c1e51a89048e06d8122910b020c4424f7d80764a52391c1850e453dd62d592489e5718749254e018ada46aa6b7c0ed236135a6258910696eb09445ba496781be259a3f4c0dd0fd11f660c587d88fab094c3ea47c78c221f1a0e5c04f0395359e0c787309abf039c04a412180aa04822a9c0e90aa5104e06884129ab701f432280811ad23ab46b3807f1abe356c91f8d6f0c063802727c68b1c9d12860c784a08d2b098434a4f1f8d0e18ca78ec68d21d521462da885083ef00f40fb4ddf831e377a78dc6870d013c3e02380989dff0ccc1e24eb38aae1a8a758c07d00fe383241cc93510722202755c41104c60332700c5570ad224aa41cc6171c0218f42d488550f9e01ec03f8709043e06e441c4e018c7a16a42dc891f2172380273fc1bf043d39863dd862a9ca716143194e51851e0a8a727c2f90d01389e2b881bb0b66456a70dc02d003607326f5c1331dd9379e30682a69b0b102c13185da8d4737ac3514d658822064433e84fe875f06a41d74d49889613dc2354cfd89ee43325fdc6890d05) (ReplayFast.packedGroup 6 0x4c6e2638cfca6334c6c2f39318a6374c6c3155403821e492e260924aa803013c0e7452b8a560dec2b3433f8c12129c255833f26b50f0e20483c2a7ff0bdc19053fd889e11ba9fdc611098641ba7d9c61109863eca893c68d0c6541fe89384968e9f155c2a7907e8e77290c2e0c5ad143d07f62cf824d07ee0f3c0fe8213000e00141dd81fb0e021d3a0fec3cf0426167c12680e107ee023c35b85c10e7607f40ab83bc857303ac02d819105714fe61f9832f06d50f5e0c48128803f039c1ff83d7012a007c1e14801898e20027cac1331f294fde1718a82a7eb036403353f389724b42912c289244944b68968cd8a7e30a2416046ed8dda01929f7c72105814fb60608021249a057a87cd0f907b94fae02e8d48a7d3182c15353e79cf6155c74d46a78d4e18a29f2c60b05553ea6155860d08dd3e761f68fa89eff09347ce418383063dfa9bbc5ab26ed312e2608c4a910b06444424f7d81aa3df26b7c39d1add3ce62628f38a08f16e48234b678c762d9a9dfc63b277d4aae30b92aaa7c71a349b94e9980aa3a628e3d1c703b14f8637986b100c600140eb53df80fa3622914c61324514f7613c827701994f6e25a869ca7b313b428953d7820e33629eac5d50d014f4e0878cd8a7a301341af53cf8d02098c21582d5279b03f40b042fd85fa0bec06652638afe290a62ec4e517c7498c5f1848118b94f2e66485ad188d1f5e3eb9240a793090c120827704194f1e021913e9f77398c7dd8fdb1f8a3e3c0ef8eeca78b021404484aaa78711bc9d5846ca6833a5c8be52859c2611b2572d34115c9231e25984bf11a520262a4852706bd1fee4048481090a1fea404c809090e231a356d18f0d593aa60c8830a97ab3aa425c84bf17a91126222844902cd411e29481c30a9106ce0d9820c9d73403475c81df208d43362428c10843b07cc10e4f3989ca433271ccf39250a38e2418c4430fc901be4f4806f10614f0614493b6a77f190431e8b7c96cf18fc3208b66a77b4ef45ad84b516854ef625884bb168144be2f5912ea7770214043910ca7730b8c18847ef8fde20640308846a7670644169504f8c8a4eca7f9cff3209e3c4410a8ff89fe73fcc10882171e153fce77b82131fe54ede17282c09ee327a46688f7112ad4ed605880bd04f54ece74b935ca2d3096c10449e38dea12a2037d16900de084c4f153a18356082a9b4c1ad26d141ae0c681669bef00b46fb4b3ba0d62cec23d8b52a0d711dc9d044418c2241aa09cc1390882390272ad1eb00121d2209cc12d027239529d8c26104193dc68b18f70a75f167c0fd4ea19d4241940f1902aa0eb185c83a53ad861e3f4a9d5c40d06fd4b9604083f725c94ea674b860ea74f00dc03252738b6a0882748ce911cd649cc7f453a189022ce285bc1b913dd42a60c88470a03f02dc05a830a94d329ac23b8a689d2f0a4474b4a9f81864e82538ca71153e11d45434e91a74e3a4274bc29300652f7e5ef901f03de3a125efc1e503ce3a5a411c0251045266e854899b090a2f7a854c47f08ee267a848c61f216d2f9e82e909105763f8a0fac25703e92e1602b90a893472e144d18be718c14e9e0f481dd1cf5419e751906703c640ba9d1d23b181b113c9d14b0d981a4e9c5864e138c1a0a8a5c7c6171c252b7656e8b8f174e11d45de4add95ba11ec23b8b88981b303463f847519654e9e23d847717f13a4680c92731d214e96026811a99ef03e467b52f5a5ea40640f38e90a7470a4c30753a181820c2c15452f583ca07bc73d46738ce64bd29cfc45107894e76537847d12c5256e9ce847b08fe256a9ceca69090e25729cdc43d09664d8a9ccc56d16314c760df931c8adf15bc66253978af215ec50b53958c3e327263cc63b0c7a31e29c9c2f31b694e4655981bf16414e3e27692c2a6c74d8c3e453338d1a44da215c30526660b42212c42b084a033298cd3190a691f8629587e0a71b17dc24b4c4f887a1ee43db876d216a313c24b538b88ee2be2850c61f2141347e0278d1ea713112c6fa441f81c2107a9c3d12326a54e1624289b6a707038412686a8a70307c42de85a2a6ff07c410e520ba41611729bed3630e254dee50e84b51451483e9078cb0a6f315ac319445b88f2042c34e90f70ebe116a98fd31f0b5e16ac55153778a42168a9bac4b10f0946f632391bd26194dce15890eaa5e318f4978535f89724d7a909c63f0c7a2a42460c8c124254dc631f863d19194dbe2088682a6db13ec1ba8470847b017411e536b8ad63c7a95bc613256d355e6ab846ca6d3013c0e34a978c8e2a5a9b3c58b1e3d42de89490b70ce92f9e2418be6a6cb00944654fcf8c223f3a9b1d123092d4d861588636a6bf12c4629512185e64482666c63b0c7a33329aec44b0c1d4d6e20483c4a6ab14949aa45a189a616829acc37907554bbe23f92eea6af0ab4152535586f2158a574c4971507134c3414a7589022f92528ca510b6a16b45414a51982e16bc53a4a4b94962ba45285353887a1eaa9a8c01d00620d7a642c63f0c7a32129a7c5e9239547d630d91f49d532f4c25d8bde993318f464c4e099d521c7414c85f10bd638228eec4d30c4530b621e91dc95372a6c2d685af14f12a6e61685b515354d369968784970b2e144d1534b88ee11ec23f899ea69331d42d78a8498a318fc31e8c509f6328dc2bf8bf497ef1f145814b8588f2)) (q (ReplayFast.packedGroup 6 0x1dde0c1856b1cde240a3bac083010a1dd42a88e1d1c791dd604180851c3a38d221fc43f1c7d138e04180870b72138a395c083010e158e71185631c3e084471245638426085473444e385ba08fa218c083010e3b1c76182111d910ee605f80bb0112021489386330cba278a0e7c5d7039d060e0c1856b127e0aee058801926c245aa0e7c92d11be02244a28913126e428c48341a7810e02140d34183810e02140e78183034f0c0c9244183839e158c71482bb0a9a154433780830032021c0148085039a399473b8e5d1c423a240d38215077239f40c1872b16e90ee6337867d1c960ee474242bb8032021c01480850ad624644978899246622d441981cd10f606f44f78e5b1cce399438a82bb03ca10c20e7c563017a02ec2b581cf09c624bc498889924660c2c45a82e5003200a441981cd1cfa078473644e3839e38a42b5855109c615c441f80bd017648cc1858841103a218c73e44e3817a02ec4918925112e48cc18588b305ca39f20e7c5631c5200640438029010a0a3c16b81cf09c615443ba884b105e39923bace290aa2006401481cf0ae2206c40c81bf1cc9138e00c8029010e021414782d7039e459405e80b1123221ec42781bf106609ec9408e648773021472e818101123a0419783f30056006424984e30eee1dd48e48d1d06d60ee41c0942e8ac73a4c747856b1cde49ac2b14e6f9cde02fc05e85dc9d271ffc044802b003202149c483649d1f39bc2b5893f017e02ec89384fe9d17197c3194863803200a40e68087010a0b944598863104206f472d82bb1ccd39be9b5893e9c47388c73382171d1538a649f8083017a02c400c8087005215ac91981cd1cde47ec0418e29010e3a3c10a93b5103207ac749510f8b6e443a688c57b037a344469650938c7a16b426187848f233dd486387910bd6424a5a9c4bd09822d4a6fac02f08a237d4a0a84a4a8e712f45cf547185ba089412e910d031a0332a37c64d206b15ec81a474b8c861d2a5adc4b7097a2d6a645c4bd191551b625e84b717554cfe019815d267d51a612080e50129519e27b867ea8cb12f43c254618c36187467f8dc4a8973404a258e0aa2ef45dc209545f870e517c6fd544b870e37ea9ccd3991625489e91385f50a6d4c561ba846ea603036c06c8dcc9b07019435586c90249293e4fd8b070376293a6b1c04f1ac60d8a54cd31526022a6269fc5f50531288e30d86190b191afea308103028a198c32c85ff0d7e29cc28d8a231a1f0e6c2374a238c3218740878ad48d7f519435f8a230a12512c2ff846f1a7e07dc68794669a7f0e841cf8e0a9a1f186c30c85948d7f5184095944b0d7e361c69f81210da61da46878381075212242848d828d7f5184095944b0bfe51b41c094691aaa048436987690912142435f8e0aa8d3186c02081cd03560724a34944ca8db186c02081cd03560724332866103ee291411f546ba3061d92a34c6650cc20e842a981f7047d343e0fb816f1a1d519633186590a361404a25861b0c3251940fb859528cf05bc6905465a8c204aca258381075212243b286c902423552a30c13b28c1288e30d861d18b2288c0de8af2a8c7010c8b5546192ee187408789b682ab05549fc514b8b66452aa2fc04f28a5517612481d6a8b70f641b2545987c237caa2bc51f23f14bc6277851498d716ac9784bff98d62ffc651545588f651525f0cbf117fe2f82a2ac48118b1514e30d861d19e9316e62d84851369272623b847f1391514623b847f1399512ea25861b0c32043c8b0544f8d7a50caa26c5ff08dd512e30d861d289631a430c861d0af631eaa25c61d1449512614481f30589511e2b2856906f21652167c2cf1bbe2a5a9d9c4c121ed4d063f384a4a29706fc98c5053a296414a6acc01d1ab140e6026911aa06b06f498c50218b72152280dd34100653fb627e86829dfb063c9d948299dfa20a47394efd9dfa078c0ef8ffa9dfb3fb40f4902083fb40d481c901b03fa3bf2145c28b0535511632b865304763dc2137c06303d209ba957c445051e0574957531d8c3e16cc98e544389aa106aa20c4c502c150fe333866b047d50f6221846ca877013489e51118822490a06ac21701aa4442a1cc0f701f6129a773c16f02d23b9a9b7c25503b13ace1fd8eb2a14b05f406f86c6a12f175c9b785daa12b098c106503d8c2a13043c2503ba06640ec84a8557214940ce84b90330a9a40f284bc5510a9e425aa1bcec51e7f05ac79f54338ada50cc5235435947a27fc0df89f2962b06e40dd8b148adb50d451d856d147d50d62ba857b196950ce65e8571198950c62be8cbc80c700e40314fa383de01a27cac03900c93936726813f02663e8a726d4311c993926724813f1f2950c609a8e94a85f0f341b04e499ce204d472453e183c64f82a16c02d022950ae0158360a85306bc6f8542789ba03c4900c48d02c109be900826ea84b18942ca4e479c8e398c0998f8ea847149486c4f8982fa3e22031c1e900c5205e0e88816a8430cbc1f9836ca83f00d40324e47827e04d4723541d816a0324219541b87fe3bfaa0cc691282f132c28d540f8036503aa0ac18f02bd504e89582c0a82301fc03e8ee8a81f00bc1b0540d94e6146aa05c5250b0a15224e8cdfd06da004e006801319a926664e88bbf032e26624e8c19d032a2742a04c25f091e4382a03c5af0b99501626284e9094d) (q (ReplayFast.packedGroup 6 0x44140934e1d8eaa1d448d28e549b83016c07480cc849705f412587488f2701fc12891cc83b31e4c0ec4d438492093c7648d431d8d369619b91909a8b09247624d0b86da154476c4d07862e3b2a66ac39b00e50ea61d4807698bb036c0334bdf81c2108a55bc3831da9293676689e3830e3afa4d1c32f1d9e0e6c10c499b80fe4752428c1e503ba078c76c8ec31c321e645198ed28f33155c1fd80e11daa22d41c1878192621d523adc0e104ae078c354c3871d65172e1e9941a8b0703740bf86948b03128c75642b982f63afa138c09b0a9e079483886f70e660ae42cf82711da10ae6171854f03ca01c41248d8b0b960fa41fd83f107fa0fdc7678ed31dae3b442c081a91d8e098415c8e190d5207622c0c3391dae153c2de81e50ad609246838d4503ae1bdc3cc85830b02187c2d98677095e1aa470c839f21aa11a42b28ed508ce317494f46a98dee46343cc86ab0b063e8c09f90a08d2b153c0f2869500fe01f40058ec71d8235141668261041e082234ac24900ae33543ad86a9034606a4761820f1d8e1a548b8878105964c323cbc54f0f2e2142138c27112bb0f4c95e42719da609c47678ead12ba3b040c08ebe92bb128c4aaced7128b062475f47978002002c6e0454d81020fac37f45199d7e468c4244271928a09c420f8f7e84e309c420fc1e51d8909c64a2854d070a093407083ed00b2341c685827112aa0db43a291c90f2e1dec3aa85810b0614642e89407083e108c25d92290f921f6c3cd914f239a0b9c26b913492ab0934070894504e215341c283ed00b200341b7874523921e5c3bd8755239a160c2e89407083e108c17384d709761f324a2c54d070a0fb43878931a3920dba497ce19125b0e2c76a4925a22e4fc2491c3990e79233631e88cc9243268c48cc99b2696121c24089b0922711fc2428c5892072ea45df847717a1238655b8aa108ee2a22414c2dd1051236646c821504223b8246ccedd04263e4a46acba7021e2b42469c6f913750a9674b82a4919f233c08381091499233e4ae810f12a9233631f864116c1231e8d28120916b0fb428483830845225e0bd8126912703448e848578092186c30e885690c7013408e48578666516a428c25703ce1bfa427c0db0722108c90d80649097465474c884180220daa41dc83b200240bc0ef8ea2907720ec0f381e11cd520ee7f481ed1cf520a616b818d05a1207697a90669033063c24e915e8df3043c97644e383c2079c73a418389fe060c06641fd81fa057a0f5c82903d607f4271882903d607f473441eb905207ac0f681e11cf1138e0f28e64847303a410cc04300e5073e074807680e301c449086f91082073c10c8937076a215c47780890106009c00c8883023a023440e421991be0d3440c41cf80e2086440c88410df218fc2468611017a02c40418087050608e4271834d036e073c46f89370b5a1a7488f888313de228a10cc819043215ac41d82df055a02fc05e83791206177434582f9064920ee038883b0aea24b2420c34f1033233440c80708df3009c00c86f9242a0472410c6410c7a227237cc9070ffe020c04280bf017a220c49b88ef1e821be4087859f1e9e12b42ee42d58112021c04282d505b219ac30684aa901f043c9d942198432220a3f9c1f30112020c0438085011a3c2477483b502ae22723bbc4151c851be60448083010a1be43bb816f1ddd1dde0448083010a1be47a44431820e41f210cc071004e00644078821043212144898281822a44f210cc7f300e2208410c87ff096e241a10cc07110421ffc483863f04321c4c38e871f0f8644044a281a711460a243ff8907101e055c160819705c636d44894219817a02c40138019010e021466c829f0536228c0db82870bd61ddc16b828110ae4c2408a82190861208640788ef08fe042c92548198afe20ea3f9c107101d1fbe31f864111251cae39588d50962234a395c4b5097623da1dcc8d910a229ea0e7c8c711c212d4467407180e224fa0c1c645017e02ec044808513c501c64108183017e02ec044802b004e006401480850ad601c448086370c663c7c328865d07721bd40e782b10e55073e1a581ce8e5702f405d856b0032009c03880bf1e3e18cc34786510772021c32f88211b4a0c2c05880890bbe021432e86f50c6e045c3f989990e5620648b587ef17be39143388e3a80e315ac9b08821017615ac03887ff08863c7c6ab42bb8106021c32d865f048101c615d80b1017a0a0c00c8027022e1fcc7a0884b005215ac03881c71d1648823f7c1e703de3d62038c019016201c404180870472213c3f788410861213e04180851e6d212e1bc8182908308541098f52904315ac893893e903b043c768477785b64eea13dc2f91b69060e0c180bd016224fc15d877704f61fae141922084f720ec15d827a8eef197c9bc4775a42e3cf2395c2b10fd60654410427b817a02c400c802904f6071c0fe42bb8ad648ca0fec1e703de07b47f341838eee20640c1856b127e449c2b582bb017e02f42ed80290106009c00c808703fa2074a1f84cf038e04743958775109d20762db884083fb02fc0588435125a07f440e8e8890830d348f2482f851e4eea0fec087105e02248198083010a153c2a681fd1f8120be417854f0a9a404a417d0550aa2405a40ec5511d5d206e0438085051e0b5a40cc0bd016215ac1419233127d) (ReplayFast.packedGroup 6 0x4a9470c46ad8d5a3b2406e802f02520dfc2a5801523461b5c88293e11d891ab60028ed3005e04a41bf8021004e03d435680ed076e253c71d4005805e04a41bf854b1d7e005406f86d91dae3b543918e190dae468c1c886d1220a27943588ec500ca00140ed4723826a205236cc0df005e04a41bf854b1d7e0054078818907de1c440048ec482533b141cd8e190252441435886d113ca0e0400a86ff0db23b2404f86ac8db30e0400a86d903ce0e6476c46d98db2019a37fc1e3170a1b6600281d482533afc0bd81288daf3afc07891a3024904a675f80f102511ab675f8055002a03c401786ad04be097412d8edb1d8a3b34763818700fe336c8e680df1da61b5c1ce8ed90a9e0ebc4f2839f0da238648d18dd88daf0dfc2a5826d22a20eba356cebf002a03c40178021004e03d46868d09019a0edc6e080cf1da63864099817b23d64654882807d00021ac4760806501fa03fc1c08393192e3b622adc40d080e3b5c2498ed089bf0e5476a42c78dfe1e5c2a580a99b723b62053c0f503ca079c7648dc11c3102763e98ebe802b027412280f1005e006c010802701ea3b1412b82550492093c76d8ecd1d923b1c3998ed3002a03346e08e19014e0adc99d82cd058e3b043de8ec322fe176c01c81df1dae141c05484531d7e0f2c0998ed1240a1ab439140a98a9602b404e8d0d1a12183c6e3855b1d9e3b641c38ded1a363b441e6925a814f3b14122824f1d8e00b410640159d8a092476482551d9a091407a80a9002a0c2c1499192802b095c76d840b1da2103c767832f08223b5c01087331da6093c76382491d92095476680ad014e028c078802f0036009c15b933b059a0b1c76087230dae47243de8ec3034a005401c8e191bba2adc68540a984ae3b6c2058ed108223b5c01087331da6093c76382551d9a02b4054824501e200b4337820d056e0b3476084930e461b643be84de8e67095c76d80f5080a350a26bc54f04ae079c0eb86f70eb21ccc26b4d818b1a50cc76c4d0384be03341418411248d074e0e9806499c30fc412c91cc970b078c9fa44dd89ba437a2a9c40f01ea097c6e0801900e2154c76c4a33826a015c040817f07de142406f80f504921b1c6c491950efa509c76044dd891a13724a7c25f129d21060ee81e51d8628cc76c455581ae04fc03243d782fe0e1c06f83fb00b2094c03f85550d8e44143a38ebf10820f5a4e8c253275d259e762854b0aae3b6c208889784be176a396c2551d7e061c93f830d02660bac396872f234a3a1c2aa483d9d320daa40ac331102a3b12415c0f5048a093441e48159d7e11a49d5805b1a1a34245398ed3102a037c4158ed90aba157c76d825727be3b040218085275120ae40a8a731da6103407a80710b8e20ac1228249107b3704764482ba756152c75f817b0dfa3b3406f899b27be3b1c7128ec0902b29cc7698ebf02f64eac2a580ad07e23b6c39e8ed90b8e360237ec83d26dd171e0f081e51d86291476440f58b8e386407a8381016a08622e3c0f50b8e3b4c0e9c3911da903d676a85c71da6074c1f78ed703223b3475f818f01ea037c2848135102a0f920e9c5c71da605dc0e98ecd031a064475f80f51dae362c8f586d30eb2259a0e9c5c71da6037c0e986fd1d7d205605a80c7061a0c3c1418ec88dfb3b142e38ed301be095467041d38a961bf476781d31c320e6c37e8ecf0192344a0e9c82b1d8a09540e988149057152c37e8ecf1d8a03246dc8ed903ce397237ecebf1daa171c76980df1c8604d444b45c79a06171c766818d1d7e03d437e91050f691bf64e88ed90b8e3b340c88ed72346063406b83a30dfa3b3c4158ec100fa3b1402b81770d6248147618b850aa920ae1fe83f51db620ac7684b859d8a031c12782491bd51bf62e38ecd031a3b0403e80d703223b5c75f80f523463b140bb80c707f21bf45c28d89220a3b2412786b11d8e48146f18ec28b8f171c75f482b86721cf22e3d1a302ee049c762825502ee032406386d1220a1bc44f2882b03be078c7618ec91b9636f4111830d1d8e0bac06b807f03520ebc33785c70a96438476d482b9d8a05dc0638eed10562d7c06c8ec31bd73b1c7648de38446372a4e8c0d71cca3b140f381771bc63b3c2a8838d13a2095440acecd2346395440a80689bc7468c6f18ed10102399476a8ec503ce37ac76b839500d21aac35786c91f1639547664de39d8a079c73281771cda0e043cb8edb1cba092476483791bc51e5e0f382570f2d39be8df820c9cdb032405a8e6a9ccb3b140f38e649cd70f4c2194e698d56399e8d180689bd73b140bb81911d7e37ac7664e65813e02b472ecec502ee146272ac177031a395475f4e5b849a09d2031c0d900c5395607a91ea9b1704d476a4d0394e638624aec22304fd09c602e8071019a465c122825d1d8e3b14764807f0352340c0eb80d924be1bdc13887330726362c769859f12ba3b4226bc25703ce0fa42068401080e174476b8ed31da20e4c06d854d09ae108a722c4091dad390e45a87590da538fe5398ed29b0336040934d0380e215442a78ecf1a063b6a71ecedb07e203842a582451d7e3b14670c18700aa00248e6871123de003c0ed40098012002c6704e3b9db602dc1f883fb07fa0fdc7698ecf1dae3b441bc8ead09ca43a20fac3f703e938a61f790e29c4b01742068191232e0b3481f4e238e86)))) (q (q (ReplayFast.packedGroup 6 0x36e40658282813b3b142a5805f1db202746d6827f1db6032c2ab8db91d9d027602f8ed9013a068c1cc8ece8347027402f8ec504ee068c2a5855712ce3b6c175823d1b010ca60aa806685d73b4c1c0820f00be3b640528e190a62062c2a28ec2813b017c76282770a963b642c9809d1d9e155c4b38edb047b341c95485d68317077c0d2803918ba070437586b2813b017c2a58ec503463b4c07a9157013a10340c5840f1db5062e76b8ed107d6020406f830d014a386402982571a0e3b34338818b1a4e1bc4175409d80ba027406641a38a963b6407a809f1db6155c7678401076e0e7404ec02b06fd017e762805f00e203d42a785511db63b3c12f823c80bf3b2c04e805f0186474a02fc0a51c323b140f3805f1d9a09541b8409d814a38640d1809d1db601c40528e1901ea3b141948d15019a3b1c2869071231a1aac73380a509be3862194c25700e2029470c80f501960fa419483771d9e0edc20684071da63b5c76883930a9a135c0c2818b03523b047668ec7059a46b40d28ec286ef0e343514329814a38648e383d4813b01c407a825f013a03320d1c1e71d89027607a807102523b4c0528e1908163b442078ecf247a1d1c35a84111dae0e4c06f809d2346019204ec003013902960528ecf09ba3b640388ec5034602dc05c80e901d6029c7648ed30dfa1b620d1c0a51d9e137476c8ec50aa2068c76d807100b603d41bb83291d910dde76280a503463b6c26e8ed900e2016c07a8377019a101436b8ed286ef137476c81e5014a3b3c2a881a31db6098c1328ec71d9a0ddc83843298252097c37f82831da60334768830d01be0fb41c28411065e3b5c1b6817f0a0e1d0c37381a10256518a052c1a31db6154c7648ec5065203ac7698ebf1daa1424052432983463b6c20784dd1db201c402d80f5065203321bbd1ef0e1e1fa2194c1a31db6099476682631d8e154c76484dd1db23b140f287e919be1c3a0d1c4dd1db2068c2a78ec48347068c71f42ed9d923b0c174c25b12b90ae613f820f13a1068e76a81a31d9e137476c838501be0fec3c088b483af391476841a3834602e40eb81a308023b4c2068ed70a0e144c65341d786ee08620d1c4dd1db2068c0eb841f1d91075e0d184dd1db201c4415805b01ea03a468a8dc11d8e0974762807f03523b3402b85c702fa0e7c76981db01be47bc67041a39d8a137476c80711056075c76b817f05723b341748ec901ba068c3f442e983ae3b5c15c8ecd0ce205fc1fe84dd1db201c4415805b01ea03a468a8ec720e2266c37980df0ef23b4c1cf8491086d0ae61fe84dd1db201c407a85831d9209746e041d78572137476c807110560ba476480dd03461fa47668ebf0d2a0fc47698ed5073e1c8a0d1c05709ba3b64038805b000a1c3c38691ef1bf2075c8e08ed103463b0c19c804100650ba626e8ed900e220ac02d80f501d234546e08ec704ba3b3483886f30e5e1bbc68e80e9000a03d417483290daa0efc1764329861a41c437791d703520b948a3820f04f90ba600280f506520ba41dfcec1056e059c24684a31da20fdc4d183be8db309241f683850aa22f7c3aa91c923de363a052c0a502f6092402b84dd1db203741c78e291dae0e6c39140a582f6092402b80dd09ba3b640528ed5071e04d470e8bde89bb137476d86d91d9e0e84198873c8db337747648d450f2e3b4c06f8ebf1daa00361f6817b026a0e0c36c800d109513766ee8ec91a8a1e5c76980df1d7e05ec02a83f109ba3b3c76a81351c3a22d236cc13507061b6226ecddd1d92351475f817b07423b1426e80811da2455c2a5800889bb0e8475f84dd1dae1c8c76a44dd8f2e3b4c06f83f11d7e01546ee8ec91a8a05ec363877d1d8a141c35283cd0f32137476847999bba3b243cb8ed31d7e28cc76a4797808635d237fc40b04be370237ec5091da91b660bd883c8daf3b3c762824900b2037c1f487991db6102c2088ed11dae02041978ab702fe45ea28cc2490d5e47bc37f43719d7e061c28c41d987163b3c2008db8813f1b6476a8ed90a960dc40758e19013e3b242028ec503c6092406e813f0dae076403446d986e203ac70c809f1d923b642028ecb1d8a078c36c8ed5027e0e8c2c982b112911b6636b8ed486e33b5476c809f1d921b645398e1901ba101409f86d700d21ac437383a301ba101407a8437104a208c28080cd04ca3b340be83708db33b140f188411c311b5e1c58ecf0abe36e21b7c3311245027e76c84051a1a3424076825f074610cc04d8ecb01da36f46db85bb04fd026e21984cd086d017e8d18ebf00e2037476480df1da603d402f850d076e3b3c1c6809f0136388c1b785511d89143670c8ebf234603747648ec504ba3b340f3825f1db6153c04d86fc87ab03d406780df1da601c406e8ec9129e3b6c1db80cd1d9e0ffc1ea832f1da10f8e0b38ec087ab0e348ba4371861e0682094c0ed129d02b670c813306e204a4764805d1d9e0fcc768809f015a3b1476580c301660fa46868d091a0a3b0c13f83e3045e3eac28683d508690dc635680f506e2097c15e46ad800a00a400c802b011201c47688ed907e63b3c2af839d12010dc670c8ec902531ecc76240138aae21446fe801306e1001600293fc802b48f476840059d7e0054078800507d2103420384011dae3b4476981890102037c3884005803604a40028ed30d5a) (ReplayFast.packedGroup 6 0x3b6c71e80131d9e020476884071d8a36e4495854f1db1003e04f8ec7010e026c76980131d9e017400a80f5013a003c1bf9197019a3b341318e3c801f47bc0528e1900a6005406e805f1d8a09240098ecf080e3b4404091b3231e078c2068ed723761c3413a830d013e3b1c07a81631d9a048c33790f3056e0b340ea8ec1001e156c0ad4123802a3b1412480dd014a3864029805f00263b3c2038ed101021b1c3be809b1da610340918ed682c70054762824901ba029470c805300be004c76784071da20204363877d081a3b5c04d8ed3081e3b6c338812389c23b5204fc05f002a3b140528e1903c603746d8409d814a386400a8ec50702146204dc05f00263b3c02e80151d8a09240528e1903c6037407a84010136027c03880cd04c63b1c04e85cf1335027604d80131d9e017420080f5013e01c406682651499026e0098ecf080201740528e19002a3b140f180f5024629348cb8ec70136337c3a6409b813a004c767840102c6152c1bf832d01363b4476d80f500ba048c52691971d8e167c02f85fb0775058e04d8ed11db6004c767840101ea017404e8123149a465c763859f1d8a06a402f80150492029470c81e3000a41c437791d71a3a07fc15b8433079a0ef4246815907c5048e04d8ed10102058c00a8ec50492037404d8ed10102029470c805f1db6004c767840103c60b1c0918ed90a96076476a416380be00547628249014a38640f180dd19a5048e04d8ed101023b6c0098ecf0802017c00a8ec50492029470c81e301ba03d42a78271149a334a04ec09b1da2020476d80131d9e100402f80151d8a09240528e1903c6037407a8381073a14641638ed90e1e1e9c2a782711cb617441738ecc81373b6c00a8ec50492029470c81e301ba026c1b88ecc8137004c767840100be029470c80151d8a078c07a8271047a3b6202fc0131d9e017c769809b21b1017e02f8ed7002a3b1412480dd014a38640f183711d9a004c767805d07e20fac76d8ed10112367204dc0f500263b3c02e809b1db60fdc7688e3b234d026e02f8ed7002a3b1412480dd014a38640f183711d9a004c767805d0d5a367202fc0151d8a092406e80a51c32078c1b88ecd00263b3c02e80f507de0ff41fa8ed31db63b4413291a68027017c055801280bf3b1402f8ed30136005412480a51c32078c06e892d0d45026e2ab8551013e3b6a009c05f1da60da400a8ec50492029470c81e301ba3afc04d854b00263b6c04f856b00e20e341bb83f91dae02747668d9d1ac24a5a04ec1e326de1bcc8c691050d5609b40018b8480270054762824901ba004a04dc0151d8a092406e809b1db6004e1fd80128137017c76980151d8a09240528e1903c6037404f8551071a32447688d851d8e41c48c68e6880bf0da400a8ec50492029470c81e301ba03d43ad86d7070e0fb476d86a30a96017c763808704c6033475f809d0fc6026a04ec1871d9a06246be8ed68137014c6a7405f9d8a06a41f680a51c320e1c00a8ec50492078c0ea86f7231a1aac5c280071b850056762809b1da63b2400a805d01ea048c02f83f107d63b6c768825f0112033202fc16300be3b1c127807f014a386404d8ed301be3b2404e805303ae47320b1cecb1d923684526412380be3b1c0d4824f014a386404d8ed301be3b2400a805301960fa42068407081e3b5c7688edb128a01fc69387010571017e0528e1900be077c176405f81363b4c06f8ec9002a017404e80f500be345409183e9081a101c2078ec31dae3b4476d80812382095c4f282e880bf026c76980df1d92005402e809d00be3b6407a8ec700fe093c83891ef13ca068c0b180cd07d2103476b82e98e063afa0b1cec7011220cc0b18ed083473b1c03f80df014a3864029825f04ba3b6c7668a4d19c1058e2af8edb0b3e20d2091c2e91d91026e76480f500be00542008ec50136017468a8ec70352027c76d809d050609f412e820f1d9a0ebc37786f323ae1de44e88b751da23b0476d8ead0b0212343ec8ed68137017c76c801508020e7404d81631add005602f8ed9002a048c0d183a30866026c0b1c3df02c5068e762805f1db2048c00a81a31da208f61d18e6a83473b3c02f8123013e3b6c1fd809d065e068c1b6873f23ae0a0c13e825b041e3b1c0d489d0834702944974123802a3b3c04e8ed303463b441c28ec71d8a08f475f80a51c3205ec091825505d50e16767809d014a386476981a31da248f43a289e5075e3b120d1cecf1da60fb40528e19070e037c00a809d00a6068c11e8ec7050609747668a4d12621e4a11ec0f524fe34520d1c01501ea02247628ecf07da037c04e80a51c32014c0d18edb04be0334011823d1d8e48d4106866f05e61cb4766423d87da029470c80df00a63b2c18b8ecd149a1e4c0ebd1ef075d068e1f680a51c32037c02982570346077c7618ecb062e3b340be82e91d8e1e4c8f787d4802b3b3c06582831a8e0fa404e805f014a386476280d7047a3b4c0eb8edb0822102c00a8ed71da247240408f8b05d7341c76641d7814a386412b81a303be3b0c7658223062e3b1c52683d70246075a11ec0a51c32035c1f480cb018a02fc02980f5013e0af41ff87331db63b5c768817f010235320d1c0a51c32037c3544015814a386404f840b002a3b4a0b1cd0d1a1236dc765409d80be3b6404e81631db63b142ab8ecf0a96)) (q (ReplayFast.packedGroup 6 0x11ac5a285ab169111ae05388b505be11ac5cb819d185511ae66c871d0f86029c22585ab25924d6c2358c3a916b3eb4573436d8a520b7433592bf0896503c1b6489f8cd60b74294844b22a609b495f8399250d21465cd819d186114a6225866b278a19941ad834910a2212c0118529209d095612a82512021214633582dd06aa0d242259153063609b49ad94389097112c9e28849a2361f669498798814f1f6405383cd069219ac22582dd22a609b49ad8fa4906727340ce89948a3340dc6574483940e4a4452440a78b5a2c7416e85ad0fb220cc5bc8483014e16b463a44838cbe4564424851918be2f942419373136d14668ac8c0708ea11f428c48498cd6197c3f1451988964dcc28c89cc9067112c16e8833109621245ab8b7f08ee14645b4484b88962c8457c84770a322c2a424c8330b5a0f349e582df18ea11dc7d284d309ca13dc5dd8cb1021e2106896928c907b496c2524835a1b23582419c833106216b4a018c74906720c416e8b7f014e31ea418c5ad163920ae0bf8199015d209617290a09047112c27b8cfd0d064acc0c681fc902b2afc566928d161d1fe6a0e815e8a2f139428b47e997822c4c6348ca10d8e067c65e937313a51f6632f866b0fb21f8e27285148fb316c465082df033a2f023eac6010c0e183473747d389f646723dec60b0c0e18348df90950ac90db61b684aa8f4f03f40b247998222044c019479785260842006c0df00191e4e0bd91f08f03037c45a477d878237d210ec5af04391de632394448eb7130485d474d87e64a2a2e8c6910ba11d16280818880df462c037473f81a2507a399c2ad27fd054e2668152871b1a241c6472f898e434a396c07b28211c8e32186030bae159c207924319a11c3e07394588e1b18744184305860a4f3a381c2df27911c062d588c08dff185c70446fd87e24e0a37bc615258d07d602b81f48de7191c7b846f18c8a4d72375c4cd24551b9e16d91208db312cc61646d785224c4a363c4c125ad054e34881528d67184430b8b04846f0e5c11b404b809644c218dc04d02290c5618a831b0cd91a8619886a08d5b065c0ce89928d5312ec23b9052847b12e49a7823c8d471844a324695899a1d2a33ec4b702ae4d8a338c1090d4d17ee308906e8bdb16ec86545d98c361fe22e8c4cb0a29173e18386808b8f162431b45838b0a48ca29ac51b14e6051214ec535243a0a722c0c157193915be66285bf199103560ee80d48ab7043c5d44553811a130c86282208a9f06e40dd8b128a9b14b4106432d865a236476f4537888a1466272846c853b0a2414e450d8d0e4dca278c6152205138e221911b009a0d84270c33108dd137e3088d4a89bb0bcc1bb44d7a28206a413a449189ee3e9220fc6170f9e193c3c6871d083d116e2d981bf0f121c5420fcd3f0a69101e24292e8880b0d2c59443f9974e4dcc4c643e389724b821efc4b90c2e116a1ebc48122010f5625d9306877f04cc09a8e2a875f19f4888439f8c360d64827438d89e20e162e9867e86ef1a2c1924371a26a1f6c390876d271a0b021b6c15f02ca063c252432d811623647c882171f3d0bb61768109021e25d2176c9b5020e2bda175c69124990ba61fc850506d651ac24442e787ea466a163c69d0bda14ca07dc0fb25410ae61b9835104eb3a5c15342718b6216b465d426da6824762132c0451abd093e0228094801f003c12785791471093e2b78cbc83a706f40e9829e847b11dc7084223808244fa109c2132092403c0ef8ebc8427138c74481ed1fdd084617782aa83ff0a3c91f41d98bda43220ebc64303ab110c88d88c5022604441bd8e970fc9074e90e85368397197c33592f08353012c0208148831306249ca41a38bca4d0a0c4c151190d05b601785d882c704240838af8824704240838af081eb272462d401380263c4c77c82111e1902b661385b1191d02ae4d389a908ee26b2054c2890b5606fca2481f31cfe05b414e40a78982043c93d845e814b16d404684c325b1027e26084bd18c1027631f86152735026e30582a280bf0f64990401581ee0582009c01320a208547fd4013842e084c7fa400f913e380460440059d8a3b2c75f80a51c3204cc00780cf00263b0c01c801504aa3b341278ec700be001467891b71d81004e00a82551d9a09247648317049e004c763405f802a029470c8ec50492095412781df1d923b347638ec31d960c5c0094015802a017c76780ab1d7e003c06780b9016e02c40528e191d8a026c1f883eb1db63b4419c81331092029c4918ed881373afc00780a51c323b4c07687b31d91017e75f80a507da0fec1fc8ed31db602b476b40159d8a029470c91a3002a3afc00780cf014a38640bd8848802b3afc00780cf017202dc05880a51c32014c0f180a703be3b2476c8ec301da3b4c099817b002a1d24355805f0006465202fc00f019e02940e98e18802b01fc0e58ec68027088c13e400f80263b3c0078015081a255200ac09b1da6004c767805d014a386400a8ec503c6037407a809d1d9a465c763805f0a9641c48c686ab1daa468c6a9405f813a3b34007805f00263b3c02e80a51c32005476281e301ea3afc0c081891d823b5c0428d9d1db609c4054409d93c6003e04f8ec7010e026c769805f00263b3c02e80151d8a09240528e1901ba014c07a8331001e47340408ed1080e465c0668ecd04c6) (q (ReplayFast.packedGroup 6 0x33dc6e385250d421094122807d02d605e47718f251e5e38ac1df83f701ae4652091c123135e043c4b74413863613bc335865f0826146a1f1c3e3118225a2209c2dd014e457c08c84078e1e1dda096cf8f1fc23f4c7f2812d25c90f8e083810915750ea6335865f0a2a0ea405382dd05be19ac32f820f09de13b48af851b07c60a2420389c502ae271425b8b6721a21a5c3878fe11cc610543bb8ef1009a04540788f8f0f6a1b2c35c841307a243da203c1951766055c34b8e4687c70b7427682df166e06544c443a985be0c6c2768ad3032a25ea146c0eb075107ee172863b0e4240f49db82c3051a07ea19fd27b1eb90ce6144815719b20b8ca09431b8cd6197c28a425184a204240838afa84a326e40878978814f1f8c18d82df05ba11cc053833904a22144239833f161e0674569433f867e2db44198c62867f236432090ed033a2ea2128c33905be0b7412884731331094616e866b04a20f8c8ec433986720cfa1f1c44b0cd60ccc332865708d60d2c480433f85be0c6c28c43398c760b7c05386110672101c19f869d0ebe0f8c5d28acf021e117a1f1c2df0672101c1f184771749101e19c840709eb0b7416f8b32880f4bf41f183390cd609448ec82df080e120419984f5051212f431d80a721ed13d622584a709ea4764562834b0789101e19c82df244a2b3a1f1c2df17760ce619c83d7833a2c2a19cc339097a19ac2258251094e134c1eb928d0512142c3ed871502d20a6a1ebc2dd16d10ce6335844b04a2129c26982dd014e1f341728b69089619ac12884a7014e17ec26986110c761e143dc87cd0c3e0f5c20383e304a2112c23782e50cd6476422582dd0cca195c19c84f922ae2ce44bf86d7109513e616e837916ae0d3c2b6425185be0b7423980a7029e3e9426987e7128a1844128863b09f21e143ed855b12921ab4974915316ae11dc5b446ad833a20522adc0a7128a184416f82dd08e6094431d814f1f4a134c3f384f90f0a1f6c2ad88150d5a11dc8a98ac88ab70b7c16e80a706363e943f3894504a2053c26984f90ab6184431d87850fb6106c30f844b08de454c9848add08ee0de4498455b8c762cbc144880f0e2113e616f82dd097a13042ad84f90e23454c5cf455ba2a62bca27cc4f90a174a346b693c089f3454c5a9425185ba3e943f3847304a212f4260915318c5094616e8fa50fce0c6c239825115862db48a988d884a3251430882dd1f4a13e40af80f109461f9c269814f06360b7c23980a70c821f2438f892315a62e3c9f88251117a2efc30887850efe454c481855b1e76142c7bb817d03361c42491c2dd08e6248c0ce8b0e9247190405382dd08e60a247d287e722a6203c491494585ba0c6c16f8473128a32cc0ce8bd0928b0b747d287e709a6053c18d82df014e083c4a2494985ca18ec3e486770e3e17ac9db4945a2a618ec83a809f0f0a1a743e487db223e1c7c4a28b6b033a43ba4a2c94505ca44bc9db494591aa33645684851964a2e0c63f88338c820e7a411c0d3011d1ab625e8fce86370b7c18d439f8982043c8f0431b8cbe1f8c18d433f898251ca18dd37303fb20cc055c197032a2eea053c65f1f4a13d40fe80a7226e0e7c31940a783fa3e9427284d305ba11cc18d80a708960b7c35680ab067e214435e8c3f128a208c5c884771729208e2b5862b0f6e42d4411928d1259251659f84771685208e55c928d15dd0cfe4288823067e06745c84823972a25145a1433f8ad61b1c41140ab8d5a07f47d284e509a60b74239831b014e112c33593c505be2524823895d01564a244aa82dd1f4a1994378866b067e1f9c22581fd08de0e6c0a240ab929e02ac428847f2199253e4288c3f22521ee438a894f1652262c9eb8ac692bb195c8fa927112ab0a4c91d494f928a06745a14945928a209449649498d5a254a0fdc59903f51fa67e38fbd1f0e1ecc72f46ad8cbe0b7c18d8fa509ca07f41a687e8873f112c6dc846e83fb0b7c16e831b1f4a134c27286ad089611bc33581fd23b2252430583390cbe4dcc239928909ea4f141e2839f0fd33ebc3f485ab18ea32ac3638cc89293455c32f937308e6112c32b82ab23ea0b8c3f4836d0b56301c8838cc883fb13e4332865703fa057c378833b00364eac2928d948d5b3e9427c844b05ba0b7c33286570cbe1ab40fe846f0de20cec9d5855d054e18cc15a46ad9f4a139418d844b05be19ac32f91d90d5a2524319858522ae11ba480d2bd08dd1ab616f8fa509ca240435685ab032e06744c84901920206544e385ab1395252608c82b512423f640b48f6a928b2ae44128aee92632e842df8ba2925f2c3ca018c62925b30cc3638c1c90472b1c55c8aef15da0b943eb4561999216ac51e4473889619ac332865f09ee519c3418823060e1294205856108e5248e0ce8c62920342e45dc48d996b21b1c5c148c1821e041c4c048b596ae227e0878ac08fc713947d2471187d61c422b0c5610bb50db666585ab197d0c6e225866b278a0b7433286570cbe0db41a5877d06364a4c88d863308de0d5c1368e9717d914a65e085ab17910c6e1b688270a52195c332866b05ba0db41a5877d08d60c6c07c82a68a53195c332866b05ba0db41a5877d08d60b7c15a446b8896446c42588c504da1b5c8ab436d88960b74335836d22a609b4081865f0fc60d0444f86330a52029c16e82df10a2) (ReplayFast.packedGroup 6 0x45bc13743f989a64dcc420857922c10ec62d68aea84df05049b9826f0af250ca092c4d30cca195c8b682ab203e0504095850122de3674137837f0702122c3b286c90ade04947db426f8c821494a1481eb13fe289c2b0839e824709d411880a70cd6197c1fc8581024609bc28a84d309da06544e289bb076225ea137c31b09da1be4469810715f9048e053823104ea0fe42c0826f04a20c6c26982e5024605a40b8837084df09d411880a707f21604335865f04de166e269851484df0b942cd8699032a25b44b784c104dd1a660ca89788b3721040ca89b9138613040ab843d20fe4f022c0c443227a040c23684d30b02166c420819513bd166e172819512f208ac4b74581a87644f408a8293245e2c8c89e8103245e3364389871f032a27140ab920727e10fe633286570cbe0fe4a1d913d0b36009c08a43f985ba029c32f866b003e1454277915f09da09d408c869913c216041fc8b228d33029c13a8231032a1a62350caf908fa2b6a34cc9b712ee2704144815727a644ac9db459ba6e6449c221943b227a4a4c236846f02da0e642758e97192d09d611882750cbe4dcc16e8195130d0cee332865708d20e7419d8c968b2f197c335851a8adb2de42d68b4a84eb0b74451820f21ea09d4335865f0a6a09d416f82dd03960c6c2768187020619ac32f851b014e0b7433286570ada15e62bc8863089e3034a11846e8af350ec08890e50b3115b62b68b710af227dc55e8b1d096e15ec2d585fa8af33444503456d94162b0c5be8b730b5640d213ac2df056a09d2294c60b22e510162f4849487c716340f542758cd6197c978840505ba0b7c335865f0a2a13b454f83e3287644f40b6827487c7197c335840505ba029c8af811907c63d0c28d82dd07c604640b5870f0009101632b840508e70a9c149841281e7005c010805b01e5104e0a3814b007e0472202d43b25264fa42cc42318cae0b7c16e823108d611cc2b6865f0cca19ac0538413227a040c917943b0a02083c294840505361c743e185790b2e22ec2cd459785361c743e18713224634b45d981570a2a134c24b85e9241115e659b8d2d21dd101623982310cae10142b6c2871e55101616f865f0cae199416e80a70462104c107859721de48bc280913d020611ac2948b6721ee15b459885790b621014593459780e20b7c118865f0cae199420984732876165c2cdc8b90b333cac20d8e968b2f08c4917913d0206197c32b866505be0b74053841308d61404294828916ce43dc2b6859706962f042bd85b1141d165e2cb857b0afe2e2a2cbca0d142515b6038856b08e6195c33282df046250ec1a79047069222a480d447388d6197c32b866505be0b740538231082644f4081850108e614a62b685970a5212dc2618b9306960d545c385791759165e25b8b2c8a530a2425b85288adb12dc5d8447388e6197c3358d610ab7436428d4529976213e60c4920889eb4eac6b04473846211ac16f82dd014e48bc89e852516ce040c599852923c111ae16f8ace88370cc44624413a27a50ec221912708de0e64198846d2756157467b9373022908c6118831a877f411c91d4231803e029c16e82df09a613bc8af83bf175e04641188b2b159226340ab83f9820e04d47994231966610f4259823084e7055c13943bf89da0b7c5e782df014e2ebc25b84f50cbe4dcc83a80a705ba13b45b384d305be0efc2fb843d174e2b240ab83f90932104c3c28b8f0fb6106c2cf8ba288270b7c32f9373174e13d42698407058a1ca43ef841b0b2e2e8a203c59d17450fe616f8ac90cbe4dcc5d384ed09ea41d405382dd16ce134c3b987710e521f743e88e0d083616645d143bf89ea197c9b99075014e0b742768b6709a60b7c1df8ba71592187c14481570cfa125c3b787730f521ca4706859b17450efe27a82df09a608c6567815704610ec625b8157087a09ce9be8cd884df055c1b84231892e043c88a876e8457055c25b8370803f19ac32f801f0a35089e1fc8ad11762235419f418780ba030c237830b128105ce16e88b480c7013c2a28cfe803f0b7405381cb22be018c7ec801f05ba029c0b981cb22be08c4031822b05be19ac7c78ef10256499c8b7817b01a61ddc0a08fba81e704740a4401f85ba029c0b981cb22be018c7c78fd30256140416f820f1fb2089c00f80f31cc6036413783b1030e049c13986d087633f140f18a010f5e27e2079c12b02823d2c06e80f307c9089e1248fc4803f0b7405381730396457c031866b0cbe089c73181410a2a4eb47a5816f1fb63bc400f88850259089e16e80a70396457c0318f8f1fa61ecc7e2406382d6018c78b817300c6197c1df814a80c705cc0b583b10256035c3878ee3169e1b4488289e50d62018c788822b1dee4814780406380c63bdc1138f0b1e02078c5af43b182e605ac1d843bf900a1bac0fb43b1877e05041d843bf8e1e38aa1d8c14f080d0ea688c8862851703448ff41738a02029c16e866b0cbe083c1d4863b082650ec89e8115020603c407b83bf1ad63e3c02a851b287a434434b870f09a63f847318ef1010204cc06b80350f6a05cc0bd86cb234a1ae4372882303420f444a4864f12d2260c38e83b105161a621dfc413227a44ec05383be88bf110c795855d08dd0efe89e943b022a03e40788027088619ac33286570cbe145428d84ef21a21a5c38788c521b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac24c843b075a2e9423784e306de11b41f38f1b21b5064e0cc812d03aa007c05382dd05be19ac33286570cbe09d40c9819b8206043c88d8ba483272eec0ab82c1067e3364389871f27e20b8c0c9819b174a43ac31985850256110c88d845f028250a43d38fba858344dc454833f032e26343fb911b0c66117c0b6804d01f20ecc0194275803e094e0ce825304df06544e642538cbe4dca0ebc3d7159d075605382df175e065432f80a716064dcc89b894b133a075472989bc83ab0b744c182890afa06f438089be822719ac332865703a904161298113025a066408281d709023ed42bf82df1429075e1298113033204b4082801f014e0b7c5d5815703ae15fc50841d791622eac487946d0702189433586650cbe09bc13a82c115ba121c0eb898e85830a2432f8cd9058a1c4c2f491230e3e125c9fb82c084eb2edc310862504ea0b168998cd884eb0e0456e844308de0cc43e9837e84df4a445df41cb918a072ca1e4253825a06641448641020a007c053865f19b21c4c891871f033a094c94892090bd2062425b815721ee0b04706849709360b8c269859d0d0632b2129c113033a007c2bf8a3684570d2c4a9411384560674115812d020a007c05382df28da094c9688b8d174a04b4082819919b21c4c38f801f014e0b7ca3682890c8243dc335865722360d2c949826f175a22cc0cb81571322044c160426f8b6216ac5cc4253803e029c16f946d045604b40cc81050cbe094c1a78b8c84a74b4466c87130e3e448c144864121ee2e740ab82c48457007c16f822b04a62e2416f801f033222c4487812d020a09d45db862105120b7c90485751421094e115801f121e04b40cc8105014e336438e87c304a6055c5f588f704ea320c2ad8a2884a7094c00f80a7190d094e096810503323364389871f05120b0417193c11c1a1c6c36f91230456190400f865f096e43dc0ba826f069e094c1e88dff09322a0c631426f97f21a0c26984990b3a2fca129c12d020a066466c87130e3e0a2416082e32782448c00f865f069e0d34608892d087a2ba2115c12d03320a243208105003e029c16f865f04562ed45f88c81096e055c66c90f70e261c6c891871f0dbe0b049e0817505c6329434184d3092e126421e83d118b20d2c615422b845616ac00f8caa845704b40cc82890c82041400f80a704564a5490484b7031108ae2bd90f7189608ac25b8bea84570d2c9bd41fb8c223d1a0ccc2dd003e06645b441cb86624eaa0ccc2df05ba06745994173a2362314198879882270b8c089412d803e2c2c0ce846a8227044c9f28598821b134ca1e410988ee3d72082c231003e029c203810500e221d4436830b10d10416118801f080e0b7c082810d032e04b2082c2dd014e041426a801f0c4a08c42038ad5020605140fb8414820b08c4081810500b6051492941058212007c2038231020a043416f8ac9033e25b2084c01f080e08c4082810d05be0424096c19d12d50436579810912e10416118801f014e101c98582df02e6184432f820f020a04b4086938b15e627ec22b81570332156c584827522ba2c1c6358b1c83331ee43df87210eda1e5424b84d308e21a0c33f836906f20b8c2de8b09058218842ba85f50ab104b657f847715e10436086847715922bf417281cb045504365798acd10e627ec4378b0f02ae0b9411584d309b613642388379161215d43e38d2d0b921ee40cc869f03f5041611882df003e101c0b980a705ba04345798acd15fe055c082892f05ca2094880909109a61ee43e185bd08da1c843b68739089e45246ff90d702ca094c1d682690259043620380a705be15e408682df014e05cc203823104de067456981571c0e1b62137caf1159209bc57e45798462101c16f8579020a06745644579814e101c16f810d833a2b2a082d36d003e029c203930b02e60b7432f810d020a055c2bc856b22ba411c4aa82ab02560e041838309019a457c067806d1f1e360c7314579887a19049a1862f0f721c843b684971bfe134c34182e30586167458e44d58f4e457c0c682aa80330064a154407820619ac88d8578858b4fc416282e3080e135424c457985be15e40878ba489ab134c26a8683175115e600f81030cd6446c0878561833a317a2adc6210aea18aa285c5871cad0fe61a6837198ea16b460c42758b0e09d218dcfff20ca0774815430b88ee014213ac6650cae411c29293a284df135441240518c5e01443dc41738cd6040c88d8172846319ac98b41cb95e61354578413b89de11b2091c13f027604d4717401f8cd6197c00f88c50ab6048c32f801f287a13ac4628331227a0444949922f2876110c16e81cb26e60b7c332865706f21b5c01980b1017a177418582ab0c16165c2198355288d0496539814a803f19ac933801f0246197c9b982750462029c092831b09a605a40b8826f06774234590426f85ca142c1b88b02830f0c2c94241259646007c0878c7c803f029c13a831b09a613b400f8c9d096e055c0928cd9164504963899123092e10f463e401f85be0b7409181cb063613b432f8275046219ac1728125003e0a4c0c341258032009c05e811d06163baa00fc0a7046209d432f812306360b7c33582dd003e04940c3c8630a69049632f937309da19ac0e5818708e6146c17284eb22be199432b802f01e2113c606846f02020cec09283f90556) (ReplayFast.packedGroup 6 0x3c72011c1310005005e2f285ef0d4d000e41b93650006008c15680248007202c43f800300ba016c9498017095e243c475847902164b44452833f1211017600193eb2512017202dc1cd0049008e08d8003002e12bc487929301e61fc43fe92d71021005e9498016804307746744017a342000c01280c3018202cc0108017012a045c929817125121a2c93c802302be016c18e827f026603143b14171804a49a49444095804a0ab43d3405d80ba4b3a011c017004602540e34133804a401c119866d012718048bc809280b7016c1f181331c6a077471b413383be07a47ac4095804a0b7c8038017004637a440f40938c020a9a001c7a7004a0ab440580030f4e00941568093002e008408a805b02e2025479a81331c6505c689e9250812b005c01282ad0042045480380b300b605c410280950b76442466e81df1a5508160128021018203140af81cd851e0842062c017004a0ab40108115000a016c0624171818202cc02d8021002e51042668095000a0316a1b81df1c61024e00b87a7004a0ab40019007004637a40e685b9069e4424257880b127623ac977887e8007030c059805b04fe34a47488d29000624ec02d80c3016609fc0f5856b10a624748a5887e8007016c06180b304fe34a40f5856b02e2005c04980250d2214041c090070046186c28587ab0cda49349f68313040a117c00187b510b1000e012830d00b6158c19680c501ae0f940d080030dd91ed60128843109a2114156862105121fb408392088f57016c06180b304fe07ac2b58021002e12bc26284cb099a047492a925310fe0f8c0dc8859155a484c0fd45438c7e137a1f1c05b1ea238cc0f18f5282e3016c06180b304fe008c00b887f038e07ac2b583e30cd216a404980250d220c9c0b882ad004a030402d8021002e0454177800502be38c479f81df0ec505c60128103020e05c492a925310220be41a790350bf627521f1c05b002e008c748854310390eae30e84cb0e95031602d832d0266158a012c0250f5620dc02d80c51ce21ed493f8e94818b0eac41b81e324fe03121d5c7ab25321f42012c02326ca005c0e6802507c60eac3d347aba6ca00943e883e30f4e016c01187dd0f56048a3eed27f0fa220dc02d8e4d027e04d472481dd1c951eae6f883ab8b160ad2062c7d1106e031409b8ff903be4072062cf9303be3e62012c837018602cc02d828303d649b43d380251196016c05983e3018a017415a83ab224e1eaa3e8c3e310151f362c5912687c70f8c41b47b580b607a40ee8e8287c7008c00b87a70f9a07343da82b1018602cc02d828307c51f363d382b112761ed44949365106e21fc2ad87b90eba1c541a7834d11d6236c25f92c08f6b4d943da858724e11ed63d382b1106e21fc499891d206a24ea3d9c63f27b51ebe28f81d28f570d3421a46a98b621aa23d4c5b10a3e43e23d3c05d0f33379c237411b8256016c01080172526046c71c477f83d23a0a26ec2db09b91bde13087d48bef1bdc14d85f10bee4552025c61d19ee118c0254777807e01ca3baca99149d1d8e3b187748ecb167c830476382de05a4772474d8e9a4e5c5fe857f14751d366049431148d1ce6657924f18bd1c461b1835f0b6e395a380c07b01023bba37ccab504d62f3a372c2dd05a118162378d610c0a183434f46d184d62aca35cc07f00f6020478446ad9e4e05bc7bd469f99e6406a2e4c6450b911a6634493d48b93183c228c45308a1166635e844d24e9114622880328b2f11dc512458182f604d48f5457d86660d341e2457b855a051a211c3f1084515e678c816f1ed913d602081cc89b719a432d85a9060639449c0868089b3011c0e644d59962333c59186c718f9126e5c6819d17e911ae09b8ce688bf05ec0bc8f8888af185c260810f24c110de2c5863685b3058416c4415a41e32aa203c4c3097a30ba1e8c0871d550ece05a80c9086d0c2e30e8da6858b13d487842c188f611dc535427589824b4a137c163021e25da129c56f199d08c63a68d2f27f108ae25087e71032119a0eac1d5186e16d455241d58b6616c453e419b8b6616c453d4199837a3fdc2b8915a825b13a45fd40a789a61252045c30727a9007e00f8105014e066c0ea812d01160b741188b6b261e19ac0cc8c6105121904987822a833332240ab865f08aa4f4c38991230e3e0662115c1cb22360d3c081822b21ed066e0cd8231833a07520cdc0a7003e197c33582dd0116066c62581d5025a321c32f866b03362da4118865f26e606544d84231887a043c90593d283ab007c16f8bbb03aa029c16f8bae83ab04140ea82df1799075632f866b05be022c0ea819b1749075616f812d05ba0754599822782ae4f4c28293870e25075610782df05ba029c082812d08aa197c0ea812b26e6089c87741d583aa1d8c38e810f19b2065c4be41d5821e3d720cdc63326e6110c88d846f287a05b41cc93aa8227184c635408b820a022c0898b208327063c8af411385be04140458bcd003e04140458193033a243c48b811304dd064e0c9801f020a029c045930f041e43d432f8cd90e26448c38f819902ae326a0ccd3f1278206741718cb319122b5c5744193820a022c087823118f5022e33582df003e075409681990cbe064c33480a704a618cc2c28157096e44dc0cd8cd90e261c6c891871f0dbe4fc40ba82e301162eec319850526a6)) (q (ReplayFast.packedGroup 6 0x199c32d853485ff23dc4fe87b5013a19a448787fd0c3601c408182ff0c1243c435482a709a603dc15691bd1082285217fc8f713fa1ed404e86530ffa186c077cc0d10c5027648785dd11b61f8c3fe856b069a290c2e080710a9222d43048d61106a43c43548a1504fa4c5409d839b09a603bc294814f144a027451840ef8ffa236c1a68071020648e407780cd10820bfc155490f91b60d4c3fe48419492210450347b591ee236c3fe807105221ed247bc8f711b323643fe48f7921e4d1ca018a248e2315ac29293690aca23dc388493b89862862499ce570cce196c28d839724dd243e50b847b144917762ee88db0ffa0d3c48745979266165c51b49338aea24c6653847718e124be29f869e925b500c638490f8bba23ac2ba8ca716321b1c63848eb921e23aa494ca4917024242491c45f054d247605b8df291d723ac512490f921e15d463884b9194d243e51b84b91449240685789f091d728dc96b89fc91b7236c50b85751805236e2bf8573147d17763fe85dd11b315ac91845dd8bba1ff42b5852520420714823861b00e21ef6302837b06fa236a391c7230e1917763fe856b0bba49ba18cc2ab06260c622eec37d0bba1ff4292856b26d22362388d243055517763fe852500e215ac2a486530bba0d247958291121117763fe856b24de1ff4292856b0a9216dc43487110c4a24841bd837d06be01243fe85250c3615ac2a486530b523f3c2ee91f50de210ec64c91cb18f9177614787bd277e159498485dd0bd2097c480486990d22f52388c7fd11d6151c38848698afe21a451249098a4a0d6c42247118ad61ff4388833124dd1c463fe88eb0ad6194c292861b00e23034484871108be12a2484c04d1207010c0a249019f9e3fcc8e58a8891d71ff42b588eb11ef14942b2840f24dd23ae3fe856b1cae149430d88eb00e24504027845f06be11e415588cb287923ae03887fd0ad6149472b804f068e236e22f88d98556490c2b2473989021ce246ac7d9128d234e221813a9197064427f48c1953611dc52848bb88be3caa45cc44310a522d615682a70a4f182c29348b380e215ac223c347088d149e9b48548858b149c162410188be00cc34f844f03a204023f2c3090fc922c62d683b525bd13c608784f09153447460648a5938e11dc4d948a3898a19b243fc4c318251456320851490e742dc515440990021024136486fa0720452436c147029600fc952426d888a131c1364869897212fc50e4859816a02e427f48538c3a183c32a846690a3187432284450c1d21364f5806e909740e401948458c3a030c3864843803e090241bc4cf106e119c1a287d8906f0d5c06144d98476136411f4833a8760d82411c16f0441017634c805c903f491c2088e4e902b190491447fd8c4a50cc31287fc8e471c8c2b2481186f213b4238480b89ca4b3a3fec74d0fef15ac35e83790c12159a2a9c5b50aa509ce25b827280bb1a2402e829d853a146a3f8c293054d1fb64f7916721ad08ce17c82328fbf0b9484846718c7618f465d45158c7a2dba279c37911891376226842c822f03dc08b449b8982130c5e9443188fe19c21bbc4cd0a35046e348832a8167130425b8bdc81530bcc16d92471c9e0b3c8b2405d89e61452028c49b00a20acc5fe89a115b602cc08382af05f248cc26e83770ad62cf416f8a6f037e046a028c05100ba126c2188adb17fa02cc30980250c9e1c7438587c90e3e0be415684dd04662cf416f8a6f0152301a218cbfd01660144604843115b508ce15683768167126c11982df016510c64d08431245e1f7a3eed0970d011e1e3c3879b26ed02ce24d868b00a2190c2d4830b0165017625e84b717ea01745f7449b8fba126a196c65f0d0102ce059832d17ad1f9e27d80cc8fcb13cc341438589f60e123f0d06b1fda059a34cc3070d311f7e5fa848513411f769178050852f377c0b08297152d1f4627491fc8097039404b40038006012a1e8c00307a1181600186048b93000c2e444518006114234fc0030d3d1666001859882e7000c0b943bf80060efa3dac00312a9135e00184d68573000c15c40fb800603ea3d5c0030fc11e9e0018da48253000c094478f8006340a152c00305491d8e00194708e1b000c9d446ed80064cfa354c00321c9060e00181828d4f000c8d4456380064f7217ec00305f912a6001870c88f3000c82744258006109222fc0031d2d111e001910e885b000c3f243e5800648ea1efc003232d0cfe0018d9c857b000c15e40cd8006033214ec003085900ce00180328187000c223405197ca0cfc343805117fa2fd456d80c3004a0a741ef43e3899a499a028c051067e1a1c9c7433f98120cfc15f8050867f2fd43638ada865b16c45ed429d8b56301a119c5b314dd08162749405273e12a2028c49100a105c66e984a8826716ec8854131a39617a498440f389ee491a062c4bf0d52179c2f4878f07b901465f280c500a20d745fe82b3167a03cc53785b30d0e268456d810b037e18cc2b5811b853a148460340f38c320b7c2dd869517ea065c15989a0818b01443438b8d032a030e9b989a080a32f945f78b3d0e9a302456d82890186493c02840c382a2043c90440c18c42137a059c5b117f9009631d8025181502562c98548804b1244012405d898e13a4932405b89d2461a012c63f17dd008e27b92a88007000c0118025055e) (ReplayFast.packedGroup 6 0x23aa4d9c47718d9066e0cd8aa30b6a30d24d8c5b3197900fe01f90e6935f16544d7449f893e48da3d5c7ab0ad126be3a687b0931b03b42018432816711ec059898c935b063c2384965811a49ca26ed17d09ba00ca3bcd3b10ef1256e4ad8a8708fa25924c6c5fb12dd23262d58a3a918700bc1b148bf93da1ba44f9488d828e2dda20cc9cd083226aa423c4cb221104de81581371f351dfe3bf928f1ce2078c7fc477fa03a1dfc7f547f3809a0d8a3b2c8c9117e223442387f31185127e24f81e31319127e825876520d10c8e24f860e80df01bc19149a981da373a4d3c355085d0c2e2db830a922b10646234811a10240c42a8908e8e73493c39c8be48167245424380b289d31aa445d43c5a1262042160c4c30581081626184b714ed05c626184b71725016e37b84c5134613a402d817108160f14102802f02bd268e181812c8e2f0a3c38b845e933b188430f88da93374f040b48cd8858f18ac3dc87bb0f120b1a4ccc0870be7020c8fb445d8be611724c9c087010609024c8d09505961a024c7c7ff0e55263674e8ea50b3e3a324c5c5af14a526260fb8ddd0485261625b8b02852b0b7414a48298c7a184495d4295852a080c88688290029260e31e84de930317bc4d0497f8a4a3caa4bec19d12211f9e12092a704851ba625e934284df18f49a1416384de058c4db44fd89fa1f9a0e0c6e9038125ee101925692f34ac48268bb4858b149416247e58c2e424a180c30124ed031623b80c48847038421140a18bca0282004c0a300110e4e1c083928efb161c9aa47638b0e48c2277c4ef0a251c5e264877c8e03014460046f78d121f92361c07d0e010b2e16586f6859f195c32982430d860902166c2cd059d035612480d48cfb190433e46ed8c7a47a211ec47704790b1e30982c68d4f014c69d43058c8e1a9a125c0830ec507660638304814319240ec40098142002206ec0dd04950e4e1c9945e85ab0b5437644098c821c5a136c26d14e10b0625b8ae284db29a416084811501005e04e9343002e314208fc26d078a032408f840892eb25a49a144638c1e0cdc23193d092e31cac9a1496f88f6121c4dd47398c4a1ce24b6d03d18d117be23d8487136d10c62f7863d18f210c44ee496b896e322a4b4c09d0c8217942f7863d16aa10c44c247df813a4d0a27dc6410c7a1f7c691808d16910bf66d584fb05f90bce17987dc92cf07c416b495d98a211dc6424955926a453c48f494fa0062c72273c4c309cd252e348851a8dd71a443754811896e303a213c4271022165a4a4c4c109862b824a2c4c10986305a489c4c1122524ee26084bd18bd24b69c58b0a9253319c3638c9e9227130c60c490f960e11dc57a4909a59a327a21fc43f0aa23b9ca1b487f898221fa47bcc7308fe2762475c63d18f211dc65648db98e611dc65448d9a5d62bda452c9131149235653f84bb154122d626084c3183922ce26184bd143921be2d78cba90d3130449d4609898a1822420c4c317b520f61369152906b20d453385ad14d920d62d785b517b112ae255886f22a51f4626184b7184d1b9e9178a48852f0b6c34882f30dce1f448fe8681031e0a5a400c48709022732255c15d0955139e25b8c208957132c22288010956139c77f41318ffa04c20a9cdb509da054c17e47fd8bde11623fbc06f19a11f7e320863d14b11ef69e682aa8c131824274883d00b51ed62b1872385be0c9a2bac3b11639041601986a919e5027604e8105268a27f2082c8d9268e02763fe8105069e1c8c082809d26da15d42cbcdb519d60c1c2ed45758e46165c475857512591c8e46c81048e2333042d68c3c8cef113c9e1410591b6027432187fd0c3601c4082844305c31b5c085c349121104160828fb10cee042a082c09d0ffa15ac6da827b09da0c0c082846d24ce199c8a141058c3616dc34a810505c1042e3fe810b0a4a15ac38885b9204207148a184e106bd1c463888869155a4c242f491cb0dfe28940dc8a848e2318f49318024821701c404e87fd1f62186c3218525181a15ac1ac8347116611e422f870d006606dc9af90bf208e15940d5924505563594181906b0dfe042c9968fcd20ae124c82d4677a49e29d2313cac116461f7c56745dd8b7244222cdcdd5257a202a2bfc9db0b5e258a29ac63b0c7a330a294d451270a317a17fcaeb163a0ed4581409d8bba0bfc04e40c38186235217fc7fd0c3601c42b5834f088650ec46d852506921c8a085c10b0afe301c59e81f314dd042e8d789f0813b177404e8575021631c4663863b11b615d458c87fd0c221f8c649843d069a30f417f852909a61254660452980e215ac236844f077d0bfe55481b90b6a115a085c09d0afe17743fe86110fee2f943f18bef087a042c32d86670b6e301c5ed859b0929042e292861b00e215ac72b804f0e22411c3de409d91ee27f4512809d12a211fc08585d7170204647c1409d813a0bfc29f87fc85ff1ed43fe861b013a23dc46d89fd069a290c29487fd11b60d3452185c10bba18440a28a730a260aac26982fe8a5317043788c99036e1844081829f0e261c7485a864f0ce6187c9038b810ce902763fe856b11ee236c1a687b513fa01c404e9047204204141538d6121e20f94156839b09a628540a28a430b82184408180f710820b4c17fc2e31252189c5248a25098219da04ec8f70bba1ed44fe809d05fe))) (q (q (ReplayFast.packedGroup 6 0xfc0598920807f00fc08dc11b0c4a09b42dc82df0476090c53a80870a4a0d6c1a48df30e1e117c18a426d82360014136827f06431fec0e6832b0627110c1a493c284ff09b408d827f227a50ec53c8115004e0caa13fc69105b609fa136c11b0e6609b440482fb918a29ec95e883c85032a6c240883484db0ab4140411b84da0014312811b0bdd0a8e34882df04ff0bbc193411b8b720b7c1218805023629ba136c625000a0734308827f25aa2f8c4908ad504da2cec156828923ce0b8c190427f800a28ac04e827f0167166c4b785fb0166126a13fc691055a046c335886d0a3505262dc8277048208542c981b280df29f4085403f855a00fa002c06f080e00142dc82df04f209dc6f98241010e08549a88149041a393c923878f051e3bf210ac5b905be090404385250c360d6c1a4831308be1c0c4f591bf08c20a8a0a4c0050b720b7c203852500de09e46f98241043209dc04e861b07524d4410682cf042a052413f8db7083109fe19184d0842b244c16f88a3031732640a1d34301df0dc45338574800b101c292806f039a45a453e88210c86473c085806f080e20844d4804b1c9e0bec29281cd22d20274298827f01d203bc08c877f06de058c0028f571ec639047bd8f5f1ee608541c3818a81df190c30d82ad01de050a45dc5250c362314221817306f619541ad870c90432084203852500de07348b48a7d239e08e4516810a8ba317444c69418904307349df8aad013a145a01fc147007e052a203c1cb080d20261568c40880f01bc31284070b720b7c13b88090b26090481081b30c1608423bfc11920ba40347968f81042a233a2a0d3bf13c513ee727825f212d101e556806f080e012c04e86250b2613ec28bc9132685101e037916526a24cd219ad35106be0cd41989181212a15a2195d3c7040b1494379810b041629f2037c32b0a4a186c03785b905be08ec12192211be6012438782050692117c99e831590a2506442c943c8627191c1018844840b4d441af891d066a4602037c20506561494037868b039a27b453e8643062a2ab404e810b0ffe20844b8420580de48bc18a406f813a07349df806f155a101a037c32b040a1a4418a81cd24720a049e383130cae01ba189d3bf0a4a02741058a7d02161ffc556922326850a064369418840b0cac0e693bf062a2ab4140820b0a4a29f4329809d2472150408580130ffe0812140c2ad099614941a4835b278e145c18982808a2f1a4430d86f30cd90a061568691064e195c45d802705010c5628b9269039a2ab404e93bf13ba02740e68691277e2ab488c83150752051c28bc1cd155a027431282ad0a2e1a2c4f6827b25aa25a491c93c70efd145e15681cd155a145c96a897494fb0a440da420ba2c6082c0d882aa8a2f1a440e693bf055a2ab404e9119062b145c18a88b512e9026e81090472762026a53ac5b905be08ec0e68a748657072c1954a7b8886355a0b6c44302da446a53cd13d088605b60b693c29013164c024880894ef0bbc9d84a758b26411c48e4a7185f21f72195c62514e2164c53a865b0cd20caa53ad3e90a9129c604e8625055a04642c981631f01046e156811a8a2f131428b47c5855a0c8218ac61f24821ee43ae87c485470c546db82a294df24841d48149855a0522356c2ad0a5110662178e3908321ab24d6c9ad02cd29ae19a84e086470a3c19192da94a3186c14786f0942716d455a47f99a5a17ec3dc8a511496284c38a93d28a2f3ce43fc85169267161c49944b194d612ec2588a7694db1ee43ae8a688f67292c58187b315d529ae54587b314f129a65fb8af89307260c58e4a67821e48347ef862894b711ec2fd8ade94b3043c0fd4a4f874e052a203c407268529360748242947f16e412140058232058c0024a399616120456d4a35a2ee0a2a3a5c4af0e964b524e3c9c708f60092519c5e51cc11ff63fe878493ff080c4e149a59386093c05b820c923b1c0c48e820c9303278423f8c7c8bdf26042f7847f17c9251655689748f8b25144ff8a510f8a29dc2d68a9092df25bc5f4847f134928ae41a847b14a1228e34888a285a34cd418b82d0945311ec3e24a139426296a368c6d1148d23264648a42944f1aa42e4455d8aba358250ec087010602c405e91fa805700a4015852e884b10941bb4975813a25d245fc30704cd1dfe7f9877f117d285e52f846c929b25340cb8a348da31b445e647878f0e10e219ec1af0679282e505937a942716d45a54a0f941e28ea17dc68b05f64f52508c3170fb9283e2d88a1e941b27c42da8a1e941712c425d8a1a9403328c0ce8bc293ff29442da85af0f8a30924fdccc90b5632f229cc6130a710996132851a93f3190431e8b7a93ef35644f9c3370a5d27b634d91630d01128683584a10d0906368af818d031e1a0a07dc0fb08d9279665085b1185d106620c89a0928b18447088629078b251426083c50f710816102934293c72ab49a149dda5aa4d0a4ecc0c10bf623da4eacc15096612fc61149b98bce26e24e8c61328ad273e0638207257126c64d88ab2939b31f48dc8c74938b271465e49cb816e02e42ef49c997c251545ff49c78c7618fc62b49c58b62311a4e1d4690475229e42d81f3114d26fe0cb81951779265e4e7819d132d26f64d585b113a5228e32288a2937712dc25e8c1e9373184c95a49b58c7e19045b248eb8c76) (ReplayFast.packedGroup 6 0x50a102d2f9187219c465282710dd2137c2408621042a1c020d1c67114b231b20a1c2050346050c1319035149109b681a8a2084c716c4624421589e632da102c1a3000a32fa100c00512a506ce48481b30d8e4bca0d9c6c718cd068e0a1800512a6068c9fd9035143d068e61a84c30c3e18ec4a984de831740d443485fa82872c8c002862522c22c7469687b90c22424c57540a1814226e426f41318f721e2429d406f89020f5200bcd871b52077c6804005800a01bc00b8a1d0a4a186c098835b0692117c99e800500de005c098852506b60d2450e845f260625fc668901f13d637cc8c54131826201bc29280170b72142c30d801f26a21f9c0248335138504c60378525002e16e42859021000a027430d8647051e0b748fa8dbf08c6262402482410486080414180b502624c8c3788647051e297c8fa4131887605142f7862f0f721d74489845906e231e49a1401780de005c1a78525000a09f4098818b2606050c195922f0ff5050e0378017069e04c404e852526062ab40d188cd0285068e037814d002d062e0378525002e0d3c09886430346062c1058a7d029a2334556809d0c22042c0588219245e1cac34e84df223e17ac3b281450902040c14d88748347062c0d188cd013a2ab43e89342828718bc3dc87150f7648bc0a141a380de149400b818b041629f43ff88ba831701bc9928016829b186c32287ff088a0b82098c06f000a09f400b8525013a2314a1e930301660df4269814d0fa204c20a6c4ff10b202ec10c820482634efc55684df0bd2184489e8745020607ec58e849515d5026e25f847b013502565098a7e802f01bc04e8763155a149430d8017012a1ce42768ceb24ce11c423686670abe450a04ac0950b361ce204acaad138e03042f5861f116a31f44078a5a802f18bc3dc875d002e4b540c5813126861bc41478094828718449a193bd15ca12c485b8a0a823701144d240ef869e0c4a037c06f069e0c4c037409b8c22026c3dc86290bca4d3a04dc75d0ff90256320863d16a901be04d8625023601bc321801f092213442ec809524f20aec00f85b906860d4c4e1845f05560c1c33d81b3073211c2037c06f023623ac96a899d013a03bc26f411b8286166c04e811b01df0dc4388809d0c4218ac3dc875d0e2a15d432692c0812b16e4162809480df026c00f85b9013a186c037874b01de0532037c0ef002e4b5403740ef8c9a03ba00bc9130b36005a0c5c6110c5e0f1400b409b81360274248814325aa2ab40a6895d25aa137c31088d914b231c20a6c491002d050e344859709da1f4c2384017802e4d0c580810f18a1026e04e8143155a026a0a1c09d155a166c08dcc990182187c31088b51636296463940c18c2218ac1e284de81374b5404d899d11d6137a04dcaad00df068c7088b1f14ce31e2025c0cb22710016002804b02361df41bc83af08e1012e037811b05ee0be4177804b05f501be037811b05f20bbc025809d0182026c317861f0c4230fc3dc8cc30fca2c6a037c11b00de0c5c239409ba5aa062a037c06f0136012c294409b855a046c17782f5000a026c2dc82df0476293c0d9409b82360be4025806f133a4b5417793bf013a230426f406f82360be404e806f055a046c17c804b25aa0bbc002809d0a8216e416f823b149e026a08dc005069e046c154804b0d59046e02592d5000a052408d850b0b5207344ba411b8292012c08d868b1c9e207c96a88970bb6098c193916505be251208dc149013a01be0378371280615d2037c11b0bca145a025c005069e0014499806f05de0be4025809d007e03069df814d12262762037c005069e0014499869100de13ec002804b0286027430d80c10b720b7c4518913193249dc4ec814d86e215d423f81630ada4a444f040c1800a012c0378143013a053448993bf155a0302037c27b0d221c8c02587c5155a0274489806e81831fe406088f680df17ec4c0404b800a0d3c02585b9000a142c04e806f05de0be49df82150c421c4428b42159226062e9df80ef1c2101be002804b0b72142c03782770d221f7402582df0d2216e430d88a319a21764257809d0315012e002809d00960bbc17c93bf155a244c2208e110bd218844998c7309e22c6a025c06f0096001404e8143155a05348b4877f0b0e35fc44b8e4f277e145a0a6c2db105e459496d933504b600b4348921f28820a720a1c691055a0c94335894b074a052a037c691000a027403782f90e460be43e28e4f0c36050c2c3829724721a6c3bf414385f21f1408c805b0cde1a449c987dd13da063405b80971fe6233c7b18f671eae3dbc7a58f5f03ba1b52037c691013a01bc2dc82df0546090c4028a2d0bb212bc9df81428237244c28b8441086101be04e859b19322ab428b403f855a11ca002c03f103e393c17c80050c4a046c0a6826d112e01bc13c8df3042901be40f8e4f112e14943458643239e07344f6806e84db00fc17c868b0e461894002803f05f2046c0a68149064105364908149855a0aa208dc27b007f046c0028625007e09e46f98219029229bc10a83128293046c01f82790c4a16e46f982df0c360534423864702910536002811b007e09e410c85ef055a17441d4814c823f0d6c1a484e8816720f48a98333023d00fe059803f0236487c17d82c5260502ce01f811b09961a444d4851a807f001404e86251456)) (q (ReplayFast.packedGroup 6 0x1d44f5824280eb191c4af8057010e19141e6820f00be02441f0822519a2280c50289e907d603840ee824902b201d439e833f13ea28bc19782e7030a37ba0acc6fd1462056450346158cae15144f586fa8bef18542fb445d8ec2117203bc9cb00ed0f0e25183c28dd30074a1646d98392361c34dc69b28691b560f58a468d371a6c58a931114a91a6e51e8b15154917be4378aa68a6342cc3ad41058c360412157c1f10b4d009656d85ef055e3024298805b036e210430880250d361ab63278c2909bd1a6e2988bdb0b5a301a33dc60f0692117a298c2af181214c45f284c1021e1b1c5fa84cd0bde499c6058d2d0f721c543ae8fdc8bdf0abc04e8c088a6314c41aa8bfc8a630abc29880511812302c04e861f218e301a157c635055e2fd433d85ef134119ee1578bf5056606745c64677891e225a314c585224d17be0cf8b8c855f3c742f782af171917be9f18195134117463ae87150b63130496045a9836e21e22d0c09d2639042e30d864702160a3c6df432d9ca20c0c196446188c22f022cdca9304d628c22a9c5ad25b906960e281c3006503560d280d503ba51722a0c46f08e2112c42c453b8482090c12d88f08a670e9c9e3451b8b0a408228bc64712f61b5a28ac04f00921f9a1f3c08301120f9a288c09d0c3e137a14dc4b50535142e34884f089f706dc20444f18c361252274c61724c1139e27284c5213111a623481ae8273139c27489588247048c09c44e984d6258a273c26b1329123e065848e851b0a3447144b18036230a255cb47149a01da24dc9cf02c24c3224ac5b72181121604e87c688ff229c49c447391be16b449b44638b1a50cc3d84461947609ac551445984d6154a17dc20305f5111e1a38301208e00cc0e2844681870d24061444d852645121d7ccc5199e326c623829b199105ce2658172813f0ebc04f4201821e08048928f5c86270534189444186aa0012215c445085510c60df81ca8857191430e804f264d109e02780328833162c9b0440786b6117a202c6150c2e2be21eac34706b2117a10ecb35043a2f2a1e2d4330b1a3fea1dac2dd2645049613e874d0b2a3fea01fc03f024a50621d7c34b25fd061e9f180bf017a02ec044808526e633b4328865d0cbe1bd44178186875306f495b438784d6294a0dfc4430dae05ca0ddc1bb1c2e27c20ddc1bb037e27f21b1c51107910cd611f8243035629da195c613097e1ea2192c28f05ba10ac18187dc8647130c6234321995e24546044315a37e270a164c4c313750b069348a7a84e346ac58e422f8b7608bc02d426d889a00ca10ac04306c500c601890ac840b07240a1420182ae1b620d9c4c115f1068e78185571e41030625b84bd190d02ce5818af9161604240b486d8814f0a5c050405b8166016c0028c3481371ee438a87211335016e059800500b6027404d8201014e4bec0fd81030182454c9b840c180b6026c10080a7000a027405992fb0bf6081406084df26861884240870109e632d2060c09d0c22327c31e943d0922137c26984051901029e04e80b3000a44f429b81030641026e04e805b01660014889832301362c1c58e863d013a09c47d9848109e62b6204dd22f0bf62c5a02dc05b013a02cc002887f0c4a184404d80c1125217ec31e81a32686137c52c89c90bd21884632849106f2313405384708183027458e890f04dd026e059800503660c8a02dc09d0166001443f86110402026c2cd937101821f242f3879b14b2085402d8c668137027457a809b042a2b6421393d8842b17ec6368315162d046e08d87e6816702cc1008215206a22cc19a421586562baa0c5c6110e6a1cdc5198784816702cc0c5832b000a254c917826d064902ce0c5832b013a050c00289530bf602cc25b8171229651bc160881b042a286c14786470996187404e844522a64abc81c8103085a0b243c88c3a842b17ec10a87d0858302742fd946f13cd05c604e861f218e2c72059c5fb1a5a1ee43908715096e05c4160899b01662d020b8c171158e2ca497e92908317062c96a83868317062c1c3925d11690e1e1958387013a00144a9903503f6043c50c4387813a044c58e418b865602741c3864d031625221c3cd2d0f721d7438a85fb0b562c749608c1680b717a430885010d12016c0c483b50b421252160c0b305810cae04e84c306550cd604e82c6865716c4163c611058e179c2f291f8864b48bc577432390622b9a14bc29716250c8627381fa862b043c0fdc1fb0bca17c490441b183622642180c02f0ced0bee2968a7c859b3344321864704ba467c75442b98966313a14dc63d1161098e15c88c4815302a496d424b81ca092a10ac4c70955050e04e8143000a184413182df059a283c10a88b305f60aec14d87cf09be1e342f3853285f708cc4a642cd800a0b344a990350286098c10a82df16160b86119819712ed0b360a1826305be001413d92fb05760b3417085e526863284119848513a50b8628a84de859b2794119819713790aee40f82f905be1a2c40d83010547158c193429b8c82281a14bc5b115d509e630e933c84c700141318215033609e481a827fa29627c213cd2f713fa066c52981bb0141098e0a18005042a098c51d800503364bec5898b71081209de0dc8aa284e3260c3108b1084c7491c72782db22ca4b6c11982cd0c3a229408c89731a69085613d8143813a) (q (ReplayFast.packedGroup 6 0x39c814850901d239ec01b884e81d340ac81480af205a00d477d8083067e40c407b850901d240940349027065e03e481783a701b503e607c917481b700d406d40f9a3921d543c040e9815e020c19f90310322103407480cd048a097480c84230eae1dec2e683310736366207bc00707022232074c069015e22140c883df246d036e0fb8efa81a31c3c8144069806a3bec1ec80af1be501960908f9a80ab051c34b4035800e05bc7ad4011800e3d6c006c18f02d23efa003c0112052001c812902b14e639ec1c58011205229cc73d870f1df60134073873f0d561ac43648767001a115408e80f703f10036815800d0a02039c2444011800e409481580e707da0e0c01a87511f3605ec0084035800e40943c0902a800f001c08b8e7a800f0154006800720520e5c78e8863006a0d5407c4035872e10040578432800f001c77d803500aa40ac006850101ce01941e683cf204e437c42783ef09ca40b2032c0e720560e4439f86b50eb203440068501083a0fbc1f5902d204e359c0744007a056039c057914d049e1c3c1ec83cd2052409c1f581171cf6036c1c881370eaa1d4c3578d1d1f2a01940348fe9000e08b411483bb103a0dbc24f4117809a02bc66a4055801a140407380af01e203dc7cd8fbf00aa01f40c081171df6093c3879029025e47ac3698759026e086473d41378e1e40a4057824f2056003428080db07220372097c3d9204e0fac073838107360e6473d902f01b603743aa87510d5e1d24034824502b64bd208bc0f701d103761e683d9027e1072069c3972361003600680af01a60f4c09740d3a04e03740068397204a0e9473d838101ce1c3c09b8efa801b40a48158509205640a406e838101ce037c069839b204a3e6c1f6800d02f6091400886e30ea240145ef830d11e24062008d1830d920dac00891ea81a740a4069902d009a40ac06e83811cf6045c77d814b048d045e06f80e7015e020c8a6824f079a0f64813808107d610743aa87530d5e34742aa8f95000e3fa41dd822d045248dc80c833f02aa408a069d02907de40ac28184d3009a03741c080d301ce037c0bf8f9b00aa0934403811708e23efc1cc839b046e2d3a126c4d302960e6c238424781a6045c07442379cf6039c8d29105239a1ac4122873f00d23bec40e815b9aa220ea07cc5950e9a40ba06ec0f9204a40ac1238e7b046e056c88280d301ce03740fc423781f2409406980e7015e4f441999027049a37cc77d415b8d62039c1c58f9d0e7e40a41f08efa81f301340698d911b2633d4198835f079a08dc7df8863005a03c407c8f9b02b614948be415b83020cc4073915706fe4eac68c902701960fa48168b4f09261b2c8c78d1d02b60ef415b820d246d08de06980dd81ee218a069c0e701a640a481580dd046e0ba41c7814b133d0e3e06990290a1240aa174c0dd048f02bc3bb4237815e0e443bb8e7a81bb034c06e8399204a0d2c1c0902b2052115407380af049e3bec1a083a71cf63e7412691050ece409c2448503205a0f0c0fccfbf169e3e6a06ec637088640bc1a7944e81a7034c05780dd025f0ffc21a40dd81ba0e0406980af046e40948158455204e04bc8168403086904be19780e705d1037621780d3815e034c8128401265d034e1e9902707e60f840978efb06aa0d2c02c902b079a11540578f9b071e0e2481780d30716105c73d40d39f3605ec06980e7015e04440a58a8f1bba3fa480c803b1efa085c35d86b703f2469406e8247169e408c2349010871f0cbc073805105d24fe4118902d0e86123420184ff220a063c5a78fbe849b0e2c09bc32f07e63adc39f40eb879a0d72030c0610049039e075902a815f039c814824d07da40947cd902b07e240c41b7902f015e0e3c73d81370f261b4c2848769013a122a126d02b049a0e3e153860d0162010c237833108bd093673d8f9b01ce40a43c986d30eb221c20aac05301ba159209fc3eb204d03ae09a8f9a81d305ac7df40af81ce40a4815839107060e3c73d9025205e03a4071836f20323bec8188509049a03ac816817f015e03b602a8f9a81d7039c814902b072239ec0749019070640941c7902f06de40c412683f10a12038c77d807b019e02d47cd805502f61a940b783cf1eb60ff481340af81ce40a41f7807b019e1a9405783cd079e123486f902681cf033c07680e701d63bec73d8035027e40c41fd815500ca0a2c2138ea082ab04fc81880eb1cf60554213902a88d346dc7df4427872a0e2c817836f204905562e5815487fb05ac7df80f70e6105568138155204a0e5c01243fb81d604dc73d413f81da406412680eb1cf6014c0738efb006a01ec067813f204a0fec815838b0aaa1aac3a4817b1f3504fe1cb80ed203209340758e7b01ce3bec01a807b1b22364c815813f07fa3e6c21383f7204e0f4c86884e5085d109e0bd8331019e02c4353850f1d2203c4234842687fb03ac73d902b01da4064126805301ce3bec03d80cf016a40b428283fd02fe02bc0b5848d142e3efa2b2c75110e1103e69c8d370cd90b9e04e916c8493411c2c593508473070c0e28a26830b15942b3840f24690566109867703d503864a88197146d01d61ac85b900ea0d3407083e103ee28143d88025071e28b2070c65701c201cc11c80b70bc208fa070c84d19a101d62a2861503a2356c32b85b9069a0d1c4c4881712ae) (ReplayFast.packedGroup 6 0x1f043c1810d00dd000e0018b13245e05c4591409f813a431a001c09f015e220c0028525227a0d242a280030c8a027417f93211c09027e58c80af15d6027c9628b13069e0c4a04fcb190c42034c26580af0c22220c581809f000a0d3c1a48adb090e15cc4bb862b10921eec0e187b2813f02bc57584b50c7e189458c8621052e027c26f40d381a62c0c06e814d01ce2c8c88087b7216a1ee43ce80af01a62c0c5758b1901d21cbc8ee8b1c81d30eb42a98b1c81cf02740698b03088a02bc3049405025a268c317814f05c6214456087b9050e4fba06ec0af052e034c5818aeb245a2c8c2618fce81a748bc59180af15d612d42ba8fce815f0d5458984cf0c3a027458e8faf015e2c8c0698acf026602a47278a53158216f40f981bb0f0d02be0578b0b0a6e261404e85fa815f12f40578fce81b706741f18b0a81a706749178b0a81a31a2434581d6816f067456740af8a020d2c51c40a1808a4ab204fd3991641025e26692a280db3a940f1906880d74f9c7524065844612aa02ec1c300830714082403d839209f401e8461154628ec58981b9078a04946bc8aa303724c7c279845718d100f6020803d03760174529931f2631017601e804100ca06ec0e4827d0b6601ac5678883070e02841e28125095e04c46968b2300ba13cc49d406b807a01048a54069899a016a032c27f13f9010604e803d956609f436881c90d36049401e91611af226c49558041064613041a58c7a8083193c385871d044205bc14f403d84fa0724368869b1af204941e289b1008232f401e8ab3095e1b4449f8b21179a291c02e845b199e1cd43f6831116fe0166171927680830724368869b024a027c65e827d03921b4434d8d79136200f620f8b20806f2a746554035835a0a9a009c34d000a0034523876300260d340028011001a00d402081ea806b16f412981eb04fa36ac18b883a802700341a680050026004400f90210b72182c2928035006e08ec0728a47008216f4129803d0506014e12e82aa808320ec10981590bae097c18f8a10806f089436a40358b72411c00f90210a4a001402082410fce096c523803524f2094a01ac83b042605642eb831f05e500460068037069a00140088013810e020c00985b91085004e0388083010e473c009885a802300dc1a68005001a0e6c1a9834f0686004403684711ac21524810865b0cce19a4a0680351ac24ff46a484fd08de0f940ec860d13da06d201ad0751276358430d926f08f20eba008c03506a60e6c01b800d0c36518c05b80b9056a1d8c02a85db0022393c32d8667281a150201ac03500d60d0c4914041803e28fa01ac037069a0014006876328c6331405b80b90bb60e6c01a4037808201641cd8547006e021c901801f0be60ab43cc40378a7e0d0c1a7834d0736016403680650ec6003430d83e5034a06ac0578037007a09f423888bf09f900f617e929c806f06ac03683a5073606b401b8041007a188404e8aad08f20aac2388c9905c6134c173867309bd00f604e8aad035606dc29a806909de144c27584e5019a275401e827d0bf6099c0c58a41178e4ee4555403d823a15ea01bc097007a01040688253198a00dc81d8479264100de0298c47006e0f3c79185511e0900f66628d4925660f2481d80d1007a0cb425040d18282135a01ec43f007a014c0d183cf188d02be03283e5035a0e6c3b182ab1afa11c2034c93b20ea2ab4662809d0f0a1ee4696893b1636236c37f405980ca01048b580b10d520efc05c80b5016e1b3c3b1800d0c360d341a7834307ca06ac9d28069015e272c2be80d1198a027402c82ed1ef205841768f851eca3da47b08f4d02f207d2068caad22d6272c05a80b1168e459423c8167277e0344310809d1226137a068c25304a23d3a057c5db1c9d01a61a78065008245ac9d2839b017202dc3b1800d056a01a42ed8597006a331417680f51ed501a6006804122d6019415a834f274a0e6c5a38763139600d4662809d0af10196020861b0736015202cc4e7194e065c4eb4055804e00b430240539f0a05bc7984035806a001a01ed0412156155c84d4037a086154484e40358e9e2042008c54906a6518c05886a8801b18cc347912726c207f2003c0af006a3bec00383cd1be5001e7cd80071eb6003400890290a0e037c034902707ea108446387548023001c07c8f5a801b01a481380071eb640ac00683eb07ee40a48188011007a39ec01b85550d561b24032403d80d2409c00683eb01a100468158007084e015473d400d80b240c4815800d084e034c73d400d80b240c4074902302fa40ac8168069204e02040038f5b015e003473d803701ae014c12a801107a100360038f5b205a016481880af01d2408c06d80ed007a095400683d081b7037c068ca73205100f6816805920621044074902302fa40ac03490270102001c7ad80e7015e1d2437180351df6020c01e81691f7e063c066825f20320c3c0d0850900e60e94814405980b200d477d405380a60342069c38101b50166815805901a603dc73d40d3815e0e441c59029204a0f84069405981d2408c12c817d205601a48138081000e3d6c02c8e7b00a600dc06b80d19a4a155202cc0e9204609648158007022e409402c80d100d2409c04080af01be1424852875901ba37ca08bc39b111903a60038f5b01d203e6387816f1df503a681580071eb6))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41719367049a069413e421d8f9e433c384821d14c90936134834f20ea24ec1a68005136a4f2c8678bcc83db14fc0c5c53d0025004630d83790b0e0d3402a834306a6062c00890fd07ca4d64058843481f30dd49fe826d08dd03de07b80f91c3e079c77940f983da03e2123c6e9022a009c67b8245860a0b343bc8cd0846f0e44012422d87160092113ce1b233105ae0b5940e844712040124221955a05520b8c28f02e23102109c1eb01c108067aa8e9e83ff193c29c871d1a7d07e64f78b6882d700b40138837096102160418f2d010a05ac7f141f58c363034535803283e717ac07641d38982043c0de829f03a6117438d41e1844e08020adc58502b507662d5851083af0b7c03a830a836b1e240de9226835b3a44070c0e1002b075c4f889fd002a28dc25e81ad0206291c9f98a25013a07ec8a581b51419075e0d181ad020627f400a8a3705be065c4a882b3148e08cc404809d090506d61aa8a3a835b06b48a981b5148e02740d68827146218fc00a89fd146e12f402d873b036e05520dac1b5035a005431a8a15032a254415881ff22a633b453d41b5836a038452341b5802a06d44598a07035a27f451b81d7090200941a7805b141e13ea0ebc015116627f404e8641268618bc50787b90b5200120dac827035b27f40708a47002a28dc3638a2481c3068c15980e08347005451b819d1429038600a80e080ab006c02a41878562061a0d0c61d108d062e29685668303149428d417f80de2c820bec98f127505e6348829c82e30c74168416f81fe12820b4c38112b500563f18169144a0054373416993fa005452486891462059c15f8a0682cf043c21e815704e64fdc4924015946205a450a8015140e055c17289fd124a040c087913d144900560b38a4702961ee438a875d13fa0054269943d0b62289200aca31096e0a3c0b38a47029602742fd82e705c605bc15c82d3002a28920b7c01f1201059e9f1895102ce05a64fe817102d205e4512922f09ce292451884b702dd05e626084e7146205c40b4810f02f205bc5244179a72636d419c8a0682e323240bc817101ce24020bcc4cd0e7505c6521890100ea17020b7c6170f0a1ee40a58635148d05a631d863f149248b45184167832a28520b0c3550079056e32385250c3616e48238105051e13720acc65d0ca210c20aac6110d59052e04e8d2c802b234c00a913c827f16b490841378d0e0c92098c61b10c904be37c8a48825b333c1728bcc824b0ad4153412196b64d0a08bc61d0b0a1494319865106b619ea006c58b0019043626685ec8213043c2fb4105809e152207cc1e11c4103de77c8f0303be38b207ac8fb10f6235c44c84b50811036e26180d18b6a1a72059c3451095029e2608a6680df027458e806f01662b040018af9014e2c0c259843d01b603440ab80f50c561ee4390876d1bfe125c2ce84d3266e0b0a07ac98b00de054458581d7003e0b8206dc06f00062be40538b03096618fc9a184df02a224b2037c00315f2029c58184b30c7e2c8c0378b1d13161442037cb2300062be403780db0b7a09c407b847b0efa009206dcb23013a34b43db90b5014e2c0ca218b0b003e2c8c053848505c6334406d82ff01e903de053800314da440206dc0b300de186c06d84950d22189a07acb230c3e02cc56080a71606000c57c81571bfe1dbc3dd80ed813a18aa059c0b3163903761a68004816703b416d800301ba24b4585809d15f2029c581862f0f721d743b681090166058c1198b2281db075c06ec09d0006029c03780dd0b720b740768b231a5a1ee43ae80f50762036c53440f5814e2c0c0018af9096601bc06e85b905ba03b4591809d0c3e150a076c09d014e2c0c31f806f0c36000c57c81510d2a18ac1d880e9a07a1ee206ec09d00062be40538b03096618fc4c580dc81cf186c2ee40a781ce2c7431e80a70aea02740018af915d612fc496934281cf2c7431e80a70aea02740018af915d612fc06ec5fb09be054459140db80de000c57c847b01a70d3401240a78006029c3f1892c816f191414792db22ca057410183590209029e001806f014e06cc58e863d013a132430d88832686262c2f680d116460b7414780b70dca080c1a3835905a902de147809d163a1324322861b05c61f5c3d684d323ea0d1c965835908a2069428b40a7963a1324037861b000606cc053898b01a62c2c06d8b23026602da06dc0d3161601bc441819d159e0d6438b80db05c6065c9ab897681b7027458e864500de1eb422591f481a72c740018ac10366029c4c584c900de16dc322848d0c3621f4440850122122b3c06d8b230c4e20942e185c51055029e58e863d0fbd01be589915d01ba00940538b1925922c4c0378b0b22ba037401280a71632147c310800315f21ee43df87890f2a0f7457584cd24ce2c8c31d86eb0fc62b3c58184b32452294c00f80d306d209c42ac40dd80062be423d862f0f721e249718b1c814f0de40378b0b014e202c58140a78c4a01bc585915d06f2029c01e801f159e034e0018af908e211bc26984ed0c1a2c8c696916d057202be1728ac0814f202c58180a7007f0ab401f40a784f62c8c30f800315f225dc0b1862c80df02740018af908ee12e458e8faf04dd000e0578aeb00062c2c25d805b036e027403780a7162501be037834f004901be0018b0b015e2bac04e84810c5e) (ReplayFast.packedGroup 6 0x478c1214019853e05fa007c00f022a0244462943d081a00640e5837b005219443218645059a3344465918b10660f841bb4029888618740d791f31c361e9a00cd43d118a103400781150122110c30e834b0d7a0dcc19e86510c86180c3228655059a334408b8852801f0454078844300321af4a1980f1001e00ac02d88c50662110c00c86bd007618740488115005233141cd83970732271400f87b104c63cac15680d70cb6505c97f89d1140100ee666927913f10066015800f118a04546ac940f00320cc43ec8903006500ae221834b0b7635cc1ab813a805300a4041802b059e183a007c00f007603e4007803b06960454048801f088618743338655098e3cac059829509e627ca01dc34b022a024400f84430c3a446c1a088b90cce19541a8801b132612a406b400f801e04940a093c70a960454078801f0122011489e84430c3a14ac01d84cf0b760d5c4c981430d821fc421641438b7626bc18c403b82860d84024842f0e9a0c8401d9041201241cc06a8f288283011489e80f10282133c02d808e8283110c0228466801f04540788591008a110c6b9811501e2003c0a0801f0ca612ac3d84141822a024430e89f71e55011608a80450b76199c271404581e2024400f813b003a011442187e726064fa41558a77056904ee00f8993022a0244221846f08da0cc420693ab06c204ec32886430c8a0b34668823b04c2232c0c884248277110c30e80130859046e02680f6816702cc08d4125822a03c42ca4115869e024408a82c51e55045632a834f0c0601d432286430ca2024422188b90692334408a846f06fa11b41668117919609948c540738d8219e403941158886045a078c44301e20d241a781150ca2394c08bc7cb08dd04560788091088604068fa80ee81e3024407880fb85620a9a078c0f1223603e681c80f780260452078c091003e110c30e86670cba195426786331e560cdc2ae80d78a5e0cf4059c01d062902c61e3840b01e1024607b8291052602c40418090816303dc1498291003e02cc89e811502e602c405e803f0fd502ce22180f705220a4c06b80f9051e0a4414980b300321ffc05e80bb0162007c2218a7b0d7a4884141868b14e103e61498291051e181c00f85b9023e0d3c3f380bb00e21ffc2a28085133218d407c82ad058103e63fd8813032e245a059c01f099e16ec059835523e61f9a07bc291051e007c81c86670a2903c6148829300660dec3d540d789c200ca048c41b006500ee0a181cf064210bc8048eb52082077c070402783762a8a00dc0270076004c00d8619028a03c200dc44f0d7a006c009844d03a222a2013c39b27f9006e0098091003600b4013802f0c36062c0804091802600bc00d8027005a186c06b403b8076004c226844f08da063c0e8801b004e00b49fe80f9072e0e6c1cc8797032620643f180f3094603dc17a818301f6024429f861b1819024601686c5280216ec0488cf881f71fc418b821281ef0a4c15540d78a7e040201dc013089a113c0e88293069e3cac35e911c8027113c1498027002600ec06b813b01ee0464232817905ea0aaa07bc03b27fa0e6406b9127002603c6149812481af00ec9fe839b089e1af400981190c3a0d3c0fe863508c622a2047c9bf132d00ee01d844f0526006c013802d27fa03ec1809453011e0b3406b408f80760c04013801b005a03ec9fe840d28a603c400981190526023c17c8e1b1bee151c189897f003e0cd446586510e1e505a078c44f0526334406bd1f52851023e009803b0602046422787f1004e386c08b82b48077004c017801b004e00b489f803b0fe6503c07d808f0c8e194c32b82cd19a24ec426c86f2811f006c89f861d27fa133c0b68027005a03ec227829321fe0aac0c8808f04ba084a047c2930c3a4ff422784cf02da0aac87f801b227e1fc40138213076e0c5c15a88e303f900ee30d8013003644fc0178027005a03ec1628246802700bc00d8027005a1f640099119096200ec3f88141034e03ea01dc01b004e00b40be80751bed004e22782930036009c016846d262a4ff41cb80130556386c6f4853f03ea1bc495990dd1195004e9fe839926c20e6c227931508da009c016801b0b3200ec01787d902561fc415680130d8a0f340098381052603c401682ab032200f4a19820f003e3e5c739900d011e05ec06b889304ba1b3407b846a807700b4013802f0fb204ac14980f1003606dc3f8814105620ab49fe80fb081a069c1c085990732004c36282ab032200ec0d1408f8b76090c26c809107bd00ee1e681b703d6097406680cf01ca03dc01d81b7007a50cc1078eb9011e224c35d8e59234a16020d3d3fd089e0a4c017801b004e00b4258830128a60b1412291f482fb186c1ea892e81eb0d349b381ed095a069c49f8473002205f43f78071000a06dc26f862101e907e60fc8b0a84434d24977857e843b207c34587b483db0d4c1a1845f0556093418186430c3607b41a9834308be1a7c23c82e326ce0d3c83a893b069a233410e801f0b72070c11d800503e24f2c3e4871f164235ec5bf421d8606186c1a9834303da190c22f869f22c64ce417c83030c360d4c1a181ed08f223341719367069e41d449d834d036e1d8c1108aaf0da20872110c34f12760d3404e8221013a24ec5858a4b047a137c3108af6849b0c0c321861b03da30341a9834308f2)) (q (ReplayFast.packedGroup 6 0x191c14791f5089624146ff897f11d90026040807f213e250a000c07d00fe00043dc872100120b8c18182c311410026004892b00021ee43ce8721016e00bc06b800b0b7a1a04344897c805f002449580010f721e7438286dd016e24d4440816d022e148c42a84db05ba0eac4be400b810201fc09d400980021ee4004891f0e42190c005802f051e25048fa402f8c86008c05b830d0c4a03e401791f5056a384a017c525004602dc186862501020a4401787d5212a096c2b48685056a039427b8eac805f008c05b830d0c4a0ad403e807b00fe00ba005c61b0e42190c03e807b00fe0c0c18380f9001647d473782a1005f3c1c7e480a1168e38e2005c30706120c0c005844b01e1002e01180b7061a189403e807f088211248c282b51f91002693c8009004600043dc872100f601fc083800b022a11041aa93a11e1e3c2a005c61b0c861494606800b00f203c449d84f71a921bc441c837b06fa117c082855f0d0a0c2418382cb02be0332005d22d0015002600087b909220024005d26709960afc07840098046002400582231219002e01184910c8601e430d8525181a002c08a8159260611049d087e100bd002e39c80228003190c011809d01da18bc310892b00d21244000828f0012002c4bf87388017008c012890d216220b2004c02301ea13cc486847711c90006000802301da1884040807f00be00bc32c80d51d5a3e8400490148003000400580c7060e1ef2005c20d0faa00b483582aa8003011c01180ed0c4224ac04582090a9a000475692830ad10006107800b0002028c03e80810d863ee47e1822503b63f4437781dd0381022e01180ed0c4224ac03e8081019617540588fc300123e32023c02301da1884495808b008e06ac9d09185212a4ec411480c701961ef436180b19d5a4a7c2b44047804603b4310892b013a190c03c808100fe02c432c805f01aa0dec75690590d7215742af804702de1c3206ac0551359017e03e808100f601fc774805f1f9502c601180ed0c4224ac321807d010201ec03f8385005e35747748fcb046a45041e5402f80460274076862112560e14321808100fe1f8407e93fd005e113c75683791b66325c82c408b804603b4310892b0cba022c8c2818d0cc6008c07686211256190c03c807d010201ec03f8ee91f96011c1ed80b106c501a601180ed0c4224ac9168db50dee499c15f8699071a457c0349189019902de05b80230c4a247c44080d5037a005206ac023016e247c04e80d5126902de09280b70046052c07681511285049607080b700462444858855b004a004449540b7916e1ee43ce80b712a9041e43b8eb1112903c63b6872100fa020408380f11d620492078c76d0e42223c7588106816f050c3dc879d0eda1c5438286dd110224d40b68855016e06dc03e808100f601fc3ad829911da17d42d28355028902de16d8647004601e403e8081000a142c15d8911128602dc078416d8046189403d807f0b5e087c0dc8014828722843dc87211d6201bc011413b8a46169a092cdff1121041e03e808110ce37fc43540f992ee3ac44c340d7963a3ac444d40d588720d9c8a7402381ae22dc06a802310a9035606a88810372038206ac88101aa038e13580e081ab24f403d807f04361c1c88f829f033a041c0b693731019008e007812501ae0354092802301ae038c07c8c5f033a22aa07cc0f911ea22b40cf880281c724f428680e281f301f4040807b01f10496071925d01c648bc49e80e300fa020408b86db22461c7c0928dff0932219c2698eb125520c0c447412581c6008c4358eb1057e224208bc8ed00fa01ec09240e3804601f4040807b01c6242c00788f31bfe1dcc370817481c7038c08b8910824b1d6c4404117927a1a34011808100fe045c3d287a30e521dc4092813b028612dc8224143804624f430c80d700fa020403f88ad11f245247ea8891095e130c2f688d08277008c48285b9127a1a3408b87a30ee21e94394861901ae01f40408dff11da132c865817c824b01f404088fd1bfe003c473411792aa24d449e808100fe427c314892a81e335a448240e3833a050a06ac3d710c1008e08b894301aa24f491680e316d20c0c01140e3927a1a1c06a80d701e2222c0cf80e281e312f441c893d0d0e186416e90cb2646127496140d5822e035409280f122a6040c09d40f1a45a2c2c97e80f0824b035403e807b024a48b4585817318bd049608b807d00f623cc09287270dbe05d63ad8888824b045c09240d5822e067424680d700fa01ec06a84bd10c23ac439386df0eb605d497e88aa82e714c47584141898a4a8a08bc935022e035c0a0817302f105f603e807f1142452445b417980fa01fc42f914910c105ce0a081171d6222820a0c117010201fc39287a1229e427c49588811142247c49e807d00fe16e4a0581b7214d045e0a18141126a0b740ce88dd127a05b408b808100fe244426184c51faa176448f416d8d1a24420a2c5ad11b9050e06b88b68283035c45b893d0992045c16e85bb254625f2072d079061e4182071d3730fe903361848079019a01f403f872d01c603943f4413b81e22222092ceb11111045e0e88d5a81f337fc3b5875a81e3445c75840d78c6a24f206ac8ad117a48b445740b38c4a00f2048c625013a452c0bf4083855a49a2022c2f124f900ee2ab80d480570a1c87b817e8053) (q (ReplayFast.packedGroup 6 0x34623d80a6815309ec079805f155a233416486111a82000a02fc0110c3602a2028c68308221a02008c0030f721c54008881f1c9e225c34582f904f60734079866f00a20e0402f863f0c220c9c16f80d1263e4dd2068c77503f1004617c868b1fda1a2c34085d300220b7c151922123e608bc4c9401181a219ac334931f01e619bc028838100be18fc308820500220f9c001834b08520372008c205263e1a2c34085d301e619bc028838100be18fc3088153069624ec3c287b90021034698f868b0d02174c06b8205039a03cc33780510702017c31f8153069601bc079800304661ee429481630e2a336406840dd9276350206bc68b239e0c9a028c27b284a0144079868b05f207340c682ab055206c41568801013a2f9c5b48197130d034604e8120819b208c27440a3813a028a05bc63f1b5d02ce02087b900061f6c14782dd0c8e16e41da921905ae0b8c0f880b7016612bc49d92a304e902de14783b505ae01043dc8003016e161463d40b78a4a0612059c371139a31f433a91b50bc6179c3768c6e80830b742dc80b3016e01041da921905c631e4323805d02820dc44e6907501ae1e1424288b480bb15845d2404180ba07c405b80b305ba191c2dc8041000a033428e80d118f2035c0a0893b18be037458e861706e2519206ecc7906e21e743c285a30c2e2bdc2df8afc81a3010400280b3026e035a066ca51016d010605b815d00ba080c147881b0c8e010202ec0b7051e206c32382d702ba017437282dd0b7208ec120848f049502de05b81c5000a033205bc0b7019b314416e86470b72035c1b880d1254612bc06640d7983631dc83a909281a324ec066c4050f0902de05b853f000902de147881b0c8e186c05b800503861a7a05bc0b30f3a1db416e828f1036191c2dc861b0c1e02dc30b80d1183631dc31e80cd18aa114c228823913fd0346147881b0c8e186c124869e819b16b467140b78c36191c307843b15f62b8457b8b1d0492148c2e48af1217a04fc0a789668167206c05880b302b62bea059c0b10c2e02cc0e281811836424c63b40b38c8e0a3c04885251036186c26e40b181221494147881b0c8e186c066869e812b2ab4051409183860bea02ac4cd00ea039a004c0030f72027430887850bf618fc64e4003813a03b43108d2d00aa003c048922f00062aac58d914b01de32da001c055012248bc007809d1a5a2ad40048055012248bc04e8d2d0006452c65f400980aa0244917809d1a5a0d54220814d036e327402a8091245e003c04e8d2d096e002452b80950145002602a8091245e000c07685e5013a34b4308800901a23122048c09d1a5a02c4658809100aa0274317848109e60092048c0b100aa003c04e862f01da18846968aab195202442408cb7069e3012058c0b301620154007861d01522da407686110bd203cc0c4924709a600dc33e40b381620154007809d0c5e120401280f506960812058c055000602743178055016211040db80f506aa003c24882c90502028a058c055001e02ca02ac0b1016e027431780d700aa1ce206bc09d0c5e02c449d806f01ae11dc650809d0c5e11dc3128015075232aa06bc06f127631a404e8625002a03561d48c74816f02dc076815101da188404e89310c5d02c605880b781da188404e8d2d198e02743178d2d016e31f423d8024819b07141ac8004818b0de4a2640b780de02dc02a809d1a5a189400a836d206902de02a809d1a5a32fa02ac3790022007c05b861b0b72037402a834313320692008c09d0c5e03b43108d2d0c4a031400880c5013a34b406687e3193a12cc63e40cd818a0274696933100de03b42f286110d3a447c062809d01da17ac6968625156a4ca400a40c581da054405b809d0c5e189439c80f5007902c60a880ec80232c3446d88e1002202444d980b0816f031415680b7013a18bc07686211a5a18940418b0d11b6032e6f386bc818b02dc04e85290c5d02de01f809d1a5a09ec4c0862e816332940488aa0815b187468f4009a23e1eec00440a382aa17942f891de8003000435240a1800241b2045c5451ff90206a1d80f680d30a34335806480bf327402f8c9b004a01a4581933319264d9c6478a31057e2d8c0cc83e3015901a631a8c87175e1a1c875819f0562270202fc06900bd01f63638c5280d309ec64381970106270202fc07d01022c0c5b1802500d21d1402f80a1191e022c58140a1800a06dc051405f8e8a02b400281b7069e027402f406996c62c0c05080ad000a06dc03480a393de1c743e180ec8143309c64384bb081206dc0028c8f011740d40d1408180fa034c5818b6300fe0a2404e800f18a61b1c08784f880fb01f40698c8f013a0afc64a85ab01820b1a03fc09d00fd01f603e8025016600140db8303051e2a4c6138baf0b6a03d43a286f701da1ee43828df70b364dfc16c407f96062a4c8a58c8e80fb009403e82bf013a323c6438c27018a003c629407d857e03d203dc05f06aa01e202fc62b0f721c544f7805f16a101e604e862b0f721c544f78b610fca2d02034c74501e9017e08786c7053e06247a2404787060092017c02909e9008e23e802480172bb40468a54801307cc14c40018002008c04e8935229e1e7c3c58f74800324d4000802300121e7c3dd814b1285002601180b7061a0004004892b00fa020448f894302961ee4390876d02fa) (ReplayFast.packedGroup 6 0x1ee43db8c7d0f3a42d41fc8284812f036c08a85b905ba191c20280e7018a31c404b8c7b013a017463e89cd00b301643e34097819e025c0a08c7d18320a6c00a40c58b72206c16e8647016231ec04b80c481cf036c08a80e70c7a03ac62f8ba501da03be0cf89b681db0a3c07d40eb98be24ec16e864718f6027400180b100ba1ce49a187b718fa27343498371216a510c3a0801481cf045440d82dd051e18d463d8003016200443dc87b718e2164c63e879d216a0a14223837081b30a3c06c40db9972045463a40d98386080c99c407d8b76133403e40d78fc60052067cf1f09da33ac1b78470818b16e42928585208e041408540c3a45a005200bc01702b1030600b81be817f005c45140bd802e0cda050c01721fd027e00b86948127005c0994089802e1a7a040c01705d501fe00b86d680fb005c884407b802e46fa03cc017035d01c600b860e80bf009423d805d18f90136264801480530d242034015809a326c00a93e30051005600a89c0809b2c0c001804d00be1ee2026cb03009a0d540388029002a016c0e281c3120e030c4e0407186aa016c0db80030f721eec38a82990be2184454980db184d019e007803c802b00540ca8bae80bf17446294051810244f2026c00f00fd00a600a8baf033a321a00ac029190e017c58180510c6a326c00187b90d660054026925901ad005602f80151606014431a8c9b0022327430f809f00ce2a3202fc05f0d222c0c02886351936004464e864705b613c4038405f9606014431a8c9b00061ee438a8011193a187c02d81b7053201e414382db22ca06ac6fb849a802b005402886351936004464e863b00061eec3598a9101b6309200acb0300a218d464d80030f721c540088c9d002a017a033c0030f721c542d0806680e32a4c2d08c8e802b005c26685b71526005417590b716c5019e4398b5c80bf2a442d08c8c80a7005c0864051801e00a431a8c9b190e2c0c92c8c53007e4bbc4e040298c6a326c03785010c6a326c008802901820022014c6351936004464e80030f7219340e68029001e01340288b611522205464640518c9a18ec0ec9304809b18d464d8011193a187c04e807b008706dc22040298c6a01f464d4021a186251a00bc021002e17fc6874021802e186c30e85ff008633d423740178c320054028804d0052008402980890cc2005c332861b0392136400e823f1c36186430e930103de078c6cf8da90b2a017c09582271a5604f46d1405f870236a42a5861d00c6215c6cb8d9b247a04743a3805f1a55014e0288661002e199430d80210392136400e823f1c3601342a580290c3218746e68cef1b1a4c040498dd70b2a0e04a3088571ba23724029923d023a1d1c698805f8d6a4e9a029c0170c361874095813d044e34c2028c0510356013c6f440518c320054010c051004233940f18d70804307a40104051802e33bc6bb81df1b19013600b861b0c321634a198d011bae36a40f18014807305fc07081bb04ed00a60148397007100a60388028807300a42b5861b0bfa1864028402980a602f405080530052013402f83a30702005c6eb8d871bf607a406c803900ce1aac8c194210b96380a02fc39700a5013602983970142014c1c08029002e198c33286590cc202fc6eb8d871bf607a406c80390d7e0ca42078e03009a017a05fc54b1445028630c861b1a02163406280538052186c30c85951a02361c7078053014102f61d18e0e8143009400b861b0cca186430e8661071637141ae83e103d20f341218d17042e28d4095816880a7198c33286590cc2014c02686bf081d024e00b81e703ca33ba044ccfb0c36386c30e86bf152a3372038c61b0c321d3202fc61b0c3a0ccc1e9836480a7186c30e839719e900a602780170c36199430e8661039200c46f4836507c200a2028c5672865005e049860100a601446de86cd11e2031430c861b007a083c30e80250b2a1d346f28e0b1a42340415a83930256005c0758a3480a3186c30c858d0c361864a1980a11bca0c5c038865900a23fb40444051814201c405e8de5062e017c32c856300a2022205ec61b0c321b62050c05f0c361864a1991ed1bca0ad40958d55017a05ec09391050d62028412f812911e21b340738d011a420e0439f40a18cb2385433f85cf057a13f46d48e0b019e095c1f880a0817b186430d943300e2022630c85d704a63852043ccb90b7e32fa038c61d00ba02742eb8e150c3a01744e6861900061ee42e8817e80bf198c30d86010cca186430e8087011202f405f807123b64eec66b8dbb1c06176c8e28e150b3e249c49c88e9163a227447f891b0c420a2402f40e7804a3464a2540a78982042202fc43d00bd017600187b90e2a1d7402e80a70b622c72053c0a9014e000c3dc893b1051029e04e80a901ce017403780a701ea493a02ec0a900220172073c06f18d202a404e893b0d8e043c64f900b03f503963638b6881bb4f4c5b440a38f0a192431e80a31639035e466934c8153000c3dc8715245a184415f88cd07c6016c0db808524ba1e12042c57513de15b202fc4b30bf1004613d80850022017c09880f3022a1342042c08500be0b7c119408585f21a2c7f6801101ea017c0eb809d05be16e448c821d13261514042405f802203cc054805f119a0be413d80f506aa052449d809d0c4a24649a1822102fd00de01b84772691)))) (q (q (ReplayFast.packedGroup 6 0x2e0078039002e133c00780b70006042431f84cb095e19ac005812d0085002e955863f0016015414792db221a07c4052808480ab18fc5b4805b00ba3bd40cb80f7055a015422c8094801702dc0ab8ee50812002a00bd11b0182046c0829373118a4d841cc8016818304dc00780d301ba00bc07c80eb000501ce4628331054a01cc0604137801e446c08d88090079030e31d863f0186017a099c04102fe00dc053412f80c20382046c12f2105016e02d808d00b904c678a9063042e3ff2075c52101d614e2097d08709263f5a096c61303fd04a61a789a6824b04940704015829e0052093c10701cd00961c48024824b15dc0124121872a009208ec4750049045e246915e822b12340b24015894e0052086c3c10029042e27280148213131c00a410788960052082c2b3030d03fe8ec84fe81f7149400840c18182072a07cc0f9096e005207cc0fb0a6e03e207dc4c1008103e625e8066813f13dc00a40878b76027a042c087033a0212001c0031979002e001800a81ef000c4ef40f5800604b2047c003011d03ce001833a81e3000c66240ef800611fa075c003272103a6001908c81cb000c19040dd800627e206dc003155d034e00189b081a3000c36840bf8006146205bc00303a902ce001856e8163000c66640a98006310a051c00313f5027600190f48137000c4434097800624fa04ac003166902460018bcc810f000c5cd4085800630c2040c003107d01be001885a80cf000c657405f8006333a02ec0031699016e0018a5c80b3000c5bf405580062822021c00314a901060018c7a806f000c9e5402f80063322010c003156500660438cb48023191c1478070801307dc522802e800b2aa41358bc48007010401081150082000c02d80208007000c008801912d6010c0028c450011001602a8040800700dc0088c9900061ee438a80410032008404e8441036e07e402e8355000900de0e680368087010408a8020808300dc0e6801900061ee438a806f0086010423b80dc808700dc00187b9003224ec00893bf0c2200843c2837100de1c545ab88ef19b2058c15683d5054d0106a01806e806f00dc00187b90e2a18940088019004205fc02f80411666010c02c8ba4800b00140db808480bf0044010862502fe000c3dc87210e2a016402f899b008631f202fc0110042006401b8041012d01660088021003200dc020862502fe115426a809b01c90106312817f01d602c4059845509aa0274363841500b100de3128019008205fc02f803728064d2202fc04100aa2ab2020c09d008200642fd805f1276019c164405f803224ec02ac3550041010600c80030f721c54008802101c21844998812f008202543c283551275010699880030f72184400281b7014600140db88d50082312200cc05500420d54008801900420204998805501c21844048805f0f721c543c280958be218f45589329163d017e04e862f069a017a048c0910f72000a048c64b266240f463e408180aa008408a80110c4a006404e834d004a05fc0688c7c80ab004400187b90032312466587e51645010600187b90e0a259200cc09d0c76187c00c87e300822ab43e884de808300841a68019004a00843f18015013a34b43dc875d06aa28a404e934924b217ea00cc09d1a5a1ee438a80210b72010402a8005036e02443238081034212bc00c809d06e217ea048c0210082015400281b70b720b7c05f809d1a5a1ee438a863b010a00140db806f0fa20552020c041013a34b43dc875d0e2a01bc048864d012a026c44f8fdc8137027494d4095804201bc04e8d2d0f721c8438a8095004215b41aa8b56812300840378041013a34b43dc87210e2a024404a8097822a2d5a04ac04313362e92048c63b013a03a46964041804203ac048806f0082008404e80d101a5010604e8d2d0f721c5400281b7012a00941a780410033189400c810f02fd025604e80eb00de034404840678042045402dc42b0881008604a805b0042004403340958042027402d931f0bf5016e25e84b7002a016c07585371941019e00187bb01d619c430885ef0d39016e04e80eb00b6019c26085fb01b5019e0758c6880b74c7c010c021001e03ac06d4021813a34b43dc8021001e03ac63385d11639008600880eb0ce20274312805b0042019c012817f01a202ca033c0eb013a34b43dc800f016625b44a98429051e0b7406b82b909a6144a010c0eb16e2016c00f80eb013a34b43dc87150c4a18440bf806721264f4c66c8691186a31a4081802080cf03ac312817f01362f0202ecd2d0d461ee202dc05b0c4a0174363817e80bb03ac04b405b81d63282008c05d00b61894008806680b7017400780b700ba11040db805b08560054054809d161612dc04a40b786aa017202dc05d001e000c3dd805d0c22016c00a80b7263e0d54556405b80ba0044312842b02c2016a076d31b0029010e02189ee81d701bc00187b9013a06d407040e7894a005206dc05d197d031608789248167024404bc00f18d1024606d82dd051e045404b8381018a317c0488c710a4602cc63d809d0006017431087b90f7e1edc63e89cd0f3a1e5485a87c7050a1564a2182e30b5a08c415786e4816704540628c5f0c6a2e9420c80ee8123206c147864723ea0244058834d18f60f942c180ff0165031608a87cd18f602c408a8c7105ba0a3c63d800300ba) (ReplayFast.packedGroup 6 0x4641078163000a003c008803d01c6038400981c9000e3d4a009c07d00c24f1c71b401180de003e4bb820f02c60384002826b023200f469980170372083c2bf8456800b012403780e10232058c012820f03720a7c38c878d001e017403e803d03923d4c0028e2700f5003e14f871b0ec2013c0118f5d01ad00260258d3c800f153c0134001802201d40bb80c9018e00642b5801b0026002c004863b01c2001c02b801d0196019c2ef802d1d4201b412b8001001e0e743cc400181be14241f88c5f194e32841958000805b0044070801d00320e848548fa8803b004403a80c9016a004c1d98083001e086400e8046802300b4008801907421e62008c02d00ce00fc0708e91006200e432d865f002201c40098015054e06a422f4011805a019c01f8010805b006c0098019005e00b42a08218805f0064005803f005e06b201fc01b007d002600d800900ea00fe15492e700c5002600d806b003200fc01c80510016197c32d807301c201fc0048ea080d7006c663801900d60e9c07080810636006c005801300fd02062a2858e80d702040708ea100d6006c009808521b2003a042c509196101ae003806d00d6155c82f401d80e600747484009a0ca07dc0048fff048606ec03d40839d4218e418d40818036175a03fccb1023a31f2023c237008e344c74d4011839206b2001c0cf00050016008800480fb1f34001404b8022012a034c069000501ee008846080f3004409c4075802247b2039d32b000501c6008899880df00440554067886e000a031c01122dd017e008940880bb4ccc001405b9e3e000a02cc2b100050156318800280a71a1c00140518d1a000a027c011174901360088bc0809300444ca404580222f22021c011178901062c28002807f1624001403d802209f201dc58b000500e68758002806f004453040358022298a019c011179d00be2a28d62805b000c1988ddb017236e42c2800b0429003600680028057067c4bb4029a24e000a012c011159d006631b8002801f000c31b80e1000600947fe800f0b1633b42e385d7211600640de894e804b000c007858b23e6386c018804f006a00ca00dcced0005003e0018011001e4cac875865b0cbe006c0fb80090a76000c008800f2656006c875865b0cbe00247fe81f71e3a421413e8775026204740058a84801300240e4401b8016000c0078637210a3a7c116907b000e0dbc845932b0a96006c0318cf51ffa080402491c11e2a4634355828a801f000c8428de1004a455c0148e9f0242422468980c9081a43ac32e8127011a480422780fd001d00a601282190172344a012d08520f608b474f81f700064214012822d1d3e33b478a82192112377483189cb0b1e422c045803b000d00760058d628037421409a8fa6802f005c49d84b701ad005e00b8c6900222e9400d8195136d006e001800d05624cac1808412802f005c62f8af901c2000c893856b01a9005e008819d1749005600881fc80273c7400140118c6a000a007c0bd01424f0a001c00b00260044001805f0576003a001c66f0022000c007401182fe0164020864100220e7a009c17f0026083c04880f9002203a494a8059013a000c00e80870029004e0bf80e901f2004494a801a802300dc051817f002201040748013087a005c02c815704e6031405f84d305c62fec07a4017815200440488029002b067403340138152007c03a8011009a1764009805924f2000a009c1070082008407a8693018a042c00a4011815205fc0208011002e1a2c15d816700b1004602f807500fa019c0bf8041012e00bc009805906b24f4c0f08713009a041c85a801101e202cc31191b509a60b8c073810d08be065c9ab80f680230f54008402980061a240294021813e041c236401d801604ca00dc00f00b1005e0268092802718d415d80028023041c8fa40038022028c05880030c2603e434e911f0ebe05fc00580e91fba0102008c17f00160104053803701b20b74417828f0c8e0d641a682c50111003e147821102fe03e4007802101c203440dc829f0e321c2405f80c301520332007c0f30017002c008800f0b0a470a007c00b0022003c22186330cb6194429381008023004c0088083001600fca1e88c5081a202411582ad06aa0d3c1ad8349028e4d6c2328073017603fa009c00b001e110c07b8013069e4f1c028835506920d3c09480e5140a005c07d852500fe082c42281c7013601bc077808103723fc200bc0e501e2164c092812f1d69004e1ad800a8023002c1ad8013227a004404740138026006a008c0110222006a008c443002e002c1628011001e22e401480ef1e81006ea1e8443002e002c16280110456003c1aa80f90206006c076827901b618fc015401b8886005c00582c5002250f400783550132006c1668cd10fee407c10c401b802e002c162844300e20a1c058810301f20d54007811f077243dc04d4017869e002e00780170cba12bc08484cf001618cc2b5801b033606ec31f90fa8037005c265800b0c6a19749b989788017003c01e801b005a007422180170caa003c267809900f201ec0849165022a002a00dc017001e195422180ad002e003c08484cb0cd600e40218045051e023ca1e801b1dfa480200dc01b02d5011640c943c808719740218045022a03f41554045a2ca05c4022820680870bbc17b81168073005c267800f2472)) (q (ReplayFast.packedGroup 4 0x4ac00940058016000c000804f021e00342a58119000a004400c8032800b002c0278023009100060058009000e000c0028119001e00040ca89d28003002c00b810f000206544f04001801a16e4013801500d221742a58019000200462eb8f828003000430b8023003e035c27889ab0536276a002c0e1001600440038004802300d40058011001a005c01e8003021e001c08c801b273a3d9a00dc19500f100460038009006e06544b0400980120072000c001004d0026001810f000603842b887ae8007038400180270022010458c4003805a000c0068b12800700945858003001200645914009801600ac0128b0b0006152c017802d004e2c4c57c801b0b72001c4bb806900c200a475d800900423a9a015c0251616000c2a5802f16460064003897700c200ac02f81cf1d7500ae83b80771d2900960128007005500be0138011001600ec00386a112ed004600580270ad606cc008402d8016009c2b58b1d0366044a014c2dd004e00ec2dc8061004601942eb8eba804f001c014801480432c8c0578024803b002c00b401b870e009200cc5bf000e01140ca89da8027001c024400180aa0002008cb1d02262c4a007c00100b2003c00881230a66016a008c00124f2014c02c8977130e002c00b81670041003e00080590235001e02c8000800b) (q (ReplayFast.packedGroup 1 0xe0018009032a001c4e940038016000c0708017000a009a004c003009a0384013800b009e00162b581d2800300140048001009900160078001000a) (ReplayFast.packedGroup 0 0x1c0018027008200044eb8003004e010400081950085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32986 : (runProg 6 (evenMask 217) (s32986,get4 s32986 0) p32986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h83 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R Z7529 u28 28),(R u1 Z4 1)⟩,⟨Z1051,(R Z5102 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z5697,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7753 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1232 u120 120),Z5270,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2259,Z5817,Z2259,Z2259⟩,⟨(R Z3259 u123 123),(R Z6812 u83 83),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4637 u56 56) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u91 Z1591 91),(R (R Z5393 u90 90) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2454,Z6022,Z2454,Z2454⟩,⟨Z3524,(R (R Z6967 u83 83) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z4816,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z5585 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2689 u56 56),Z6380,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3760,(R Z7168 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4140 u84 84),(R Z7586 u83 83),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),(R Z5147 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2054 u56 56),Z5726,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6718 u83 83),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4411 u56 56) u120 120),(R Z7837 u108 108),(R u7 Z308 7)⟩,⟨(R u91 Z1368 91),Z5297,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,(R (R Z5840 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3324,(R (R Z6844 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4684 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1653 u80 80),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2512 57),Z6094,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7020,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4846 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨Z2740,(R Z6432 u83 83),Z2740,Z2740⟩,⟨Z3806,(R Z7232 u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4188 u84 84),(R Z7625 u83 83),(R u65 Z64 65)⟩,⟨Z1127,(R Z5186 u84 84),Z1127,Z1127⟩,⟨(R u57 Z2093 57),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4474,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨Z586,(R (R Z4726 u56 56) u120 120),Z586,Z586⟩,⟨(R u98 Z1740 98),Z5534,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u98 Z2598 98),(R Z6180 u75 75),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩,⟨⟨Z887,(R (R Z4880 u56 56) u120 120),Z887,Z887⟩,⟨Z1902,(R (R Z5640 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2837,(R Z6496 u28 28),Z2837,Z2837⟩,⟨Z3863,(R Z7325 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z161,(R Z4263 u90 90),(R Z7691 u28 28),Z161⟩,⟨(R u71 Z1169 71),Z5241,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2167 98),Z5772,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3204 126),Z6772,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5363 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2426 u43 43),(R Z5964 u75 75),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,(R Z6906 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R Z647 u78 78),Z4778,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u98 Z1761 98),(R Z5562 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2651,Z6252,Z2651,Z2651⟩,⟨Z3713,(R Z7105 u83 83),Z3713,Z3713⟩⟩,⟨⟨Z974,(R (R Z4902 u56 56) u120 120),Z974,Z974⟩,⟨(R u98 Z1963 98),Z5666,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2877 u117 117),(R Z6552 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3895,(R Z7384 u108 108),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4024,Z7559,(R u1 Z12 1)⟩,⟨(R Z1073 u117 117),(R Z5113 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u90 90),(R Z7761 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z5276,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u43 43),Z5821,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3293 126),(R Z6817 u83 83),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4642,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1598 91),(R Z5398 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2472 16),Z6030,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4825,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z5591,Z1826,Z1826⟩,⟨Z2700,Z6400,Z2700,Z2700⟩,⟨Z3776,(R Z7179 u75 75),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u84 84),(R (R Z7592 u28 28) u83 83),(R u65 Z29 65)⟩,⟨Z1108,(R Z5165 u84 84),Z1108,Z1108⟩,⟨Z2067,Z5731,Z2067,Z2067⟩,⟨(R Z3092 u64 64),Z6724,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4422,(R Z7844 u108 108),(R u7 Z314 7)⟩,⟨(R (R u91 (R (R Z1392 u75 75) u83 83) 91) u123 123),(R (R Z5304 u56 56) u120 120),(R (R u91 (R (R Z1392 u75 75) u83 83) 91) u123 123),(R (R u91 (R (R Z1392 u75 75) u83 83) 91) u123 123)⟩,⟨Z2345,Z5846,Z2345,Z2345⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4698 u56 56) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1657 u80 80),Z5510,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2542 121),Z6116,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7029,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z4852,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,Z5616,Z1863,Z1863⟩,⟨Z2772,(R Z6442 u83 83),Z2772,Z2772⟩,⟨Z3823,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4224,(R Z7632 u83 83),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1135 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),(R Z6750 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4500 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1476,(R Z5342 u90 90),Z1476,Z1476⟩,⟨(R u126 Z2382 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4756 u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u98 Z1746 98),(R Z5538 u117 117),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2608,(R Z6200 u75 75),Z2608,Z2608⟩,⟨Z3661,Z7062,Z3661,Z3661⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4884,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2843,Z6510,Z2843,Z2843⟩,⟨Z3873,(R Z7333 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z166,(R Z4276 u90 90),(R Z7696 u28 28),Z166⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R u107 Z2226 107),(R (R Z5776 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3208 126),Z6795,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u27 27),(R (R Z5369 u90 90) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2430,(R Z5978 u83 83),Z2430,Z2430⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4785 u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1765,(R (R Z5569 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R Z2665 u83 83) u123 123),Z6272,(R (R Z2665 u83 83) u123 123),(R (R Z2665 u83 83) u123 123)⟩,⟨Z3732,Z7126,Z3732,Z3732⟩⟩,⟨⟨Z982,(R Z5063 u84 84),Z982,Z982⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6576,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3979 u84 84),(R (R Z7491 u28 28) u83 83),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R (R Z7568 u28 28) u83 83),(R u1 Z16 1)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5710,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6700 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z289,Z4391,(R Z7792 u108 108),Z289⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5288 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2308,(R Z5828 u117 117),Z2308,Z2308⟩,⟨(R u126 Z3306 126),(R Z6829 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z470,(R (R Z4663 u56 56) u120 120),Z470,Z470⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5403 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z6048,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3550,(R Z6988 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),Z4832,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z5598,Z1836,Z1836⟩,⟨(R Z2716 u84 84),(R (R Z6410 u28 28) u83 83),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,(R Z7203 u75 75),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4171 u84 84),(R (R Z7596 u28 28) u83 83),(R u65 Z33 65)⟩,⟨Z1116,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1116,Z1116⟩,⟨Z2078,Z5736,Z2078,Z2078⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z318 71),Z4444,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1430 91),(R Z5309 u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 Z2351 62),(R (R Z5851 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,(R Z6870 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5515,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3611,Z7036,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),Z4861,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5630,Z1876,Z1876⟩,⟨(R u62 Z2789 62),Z6468,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3833,(R Z7275 u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R Z4240 u117 117),Z7641,Z88⟩,⟨(R u7 Z1143 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z5764 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R Z6757 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4523,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1495,(R Z5350 u90 90),Z1495,Z1495⟩,⟨(R Z2396 u78 78),Z5898,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u98 Z1753 98),Z5543,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2623,(R (R Z6220 u75 75) u108 108),Z2623,Z2623⟩,⟨Z3689,(R Z7082 u83 83),Z3689,Z3689⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4888,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨(R Z2850 u56 56),(R Z6518 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3877,Z7347,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z189,(R Z4286 u90 90),(R Z7723 u108 108),Z189⟩,⟨(R Z1205 u56 56),Z5256,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R Z5780 u56 56) u120 120),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3231,(R Z6802 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨Z1581,(R Z5374 u90 90),Z1581,Z1581⟩,⟨Z2435,Z5988,Z2435,Z2435⟩,⟨Z3501,(R Z6928 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4792 u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R Z1791 u43 43),(R (R Z5574 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2670,(R Z6350 u83 83),Z2670,Z2670⟩,⟨Z3739,Z7153,Z3739,Z3739⟩⟩,⟨⟨Z1023,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5687,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6592,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3986 u90 90),Z7507,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R (R Z7578 u28 28) u83 83),(R u65 Z20 65)⟩,⟨Z1095,(R Z5138 u84 84),Z1095,Z1095⟩,⟨Z2041,(R (R Z5714 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4404,(R Z7823 u108 108),(R Z298 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5292,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2319,(R Z5834 u117 117),Z2319,Z2319⟩,⟨Z3319,Z6837,Z3319,Z3319⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4676,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1639,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1639,Z1639⟩,⟨(R (R Z2505 u80 80) u108 108),Z6076,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3568,(R Z6999 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4837,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u98 Z1847 98),(R Z5604 u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2723,(R Z6424 u83 83),Z2723,Z2723⟩,⟨Z3800,(R (R Z7216 u75 75) u83 83),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7617 u83 83),(R u1 Z38 1)⟩,⟨Z1123,(R Z5178 u84 84),Z1123,Z1123⟩,⟨(R Z2082 u120 120),Z5742,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3124,(R Z6738 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1459,(R Z5329 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,(R Z6879 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z557 16),(R Z4716 u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1698 65),Z5522,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u34 34),Z6164,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3619,(R (R Z7043 u28 28) u75 75),Z3619,Z3619⟩⟩,⟨⟨Z875,Z4866,Z875,Z875⟩,⟨Z1893,(R Z5634 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6484,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,Z7314,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,Z7676,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5231 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u34 34),Z5768,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3200 126),(R Z6762 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4540 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1499,(R Z5357 u90 90),Z1499,Z1499⟩,⟨Z2415,Z5950,Z2415,Z2415⟩,⟨Z3449,Z6899,Z3449,Z3449⟩⟩,⟨⟨Z615,Z4771,Z615,Z615⟩,⟨(R u98 Z1757 98),Z5550,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2634,(R Z6232 u75 75),Z2634,Z2634⟩,⟨Z3696,(R Z7096 u83 83),Z3696,Z3696⟩⟩,⟨⟨(R Z942 u27 27),Z4897,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u98 Z1957 98),(R Z5659 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6528,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3881,(R (R Z7358 u28 28) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R Z4292 u90 90),(R Z7735 u28 28),Z194⟩,⟨Z1222,Z5261,Z1222,Z1222⟩,⟨Z2255,(R Z5785 u117 117),Z2255,Z2255⟩,⟨(R Z3235 u64 64),(R Z6807 u83 83),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1586 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2440 107),Z6012,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,Z6957,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4797 u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u107 Z1799 107),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,Z6359,Z2680,Z2680⟩,⟨Z3754,Z7161,Z3754,Z3754⟩⟩,⟨⟨Z1044,(R (R Z5075 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5692,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6644,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4002,(R Z7518 u108 108),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4019,Z7547,(R u1 Z5 1)⟩,⟨Z1054,(R Z5107 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R (R Z5699 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z6666,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5273 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2260,Z5818,Z2260,Z2260⟩,⟨(R Z3260 u123 123),(R (R Z6814 u83 83) u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z440,(R (R Z4638 u56 56) u120 120),Z440,Z440⟩,⟨(R u91 Z1592 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2459,Z6024,Z2459,Z2459⟩,⟨Z3525,(R Z6969 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),Z4818,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,Z5586,Z1823,Z1823⟩,⟨(R Z2691 u56 56),Z6382,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3762,(R Z7169 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4142 u84 84),(R (R Z7588 u28 28) u83 83),(R u65 Z26 65)⟩,⟨Z1103,(R Z5150 u84 84),Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z5727,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),Z6719,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4412 u56 56) u120 120),Z7841,(R u7 Z309 7)⟩,⟨(R (R u91 (R Z1389 u83 83) 91) u123 123),(R (R Z5300 u56 56) u120 120),(R (R u91 (R Z1389 u83 83) 91) u123 123),(R (R u91 (R Z1389 u83 83) 91) u123 123)⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨Z3326,(R Z6846 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),Z4688,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1654,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z6095,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7021,Z3593,Z3593⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨(R u98 Z1856 98),(R Z5613 u117 117),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2741,(R (R Z6434 u83 83) u108 108),Z2741,Z2741⟩,⟨Z3808,(R (R Z7244 u75 75) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4190 u90 90),(R Z7626 u83 83),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1128,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5748 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6745,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4484,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1471 u30 30),(R Z5339 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5865 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z4727 u56 56) u120 120),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u98 Z1741 98),Z5535,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2599,(R (R Z6184 u75 75) u83 83),Z2599,Z2599⟩,⟨Z3647,(R Z7058 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z897,Z4881,Z897,Z897⟩,⟨Z1919,Z5641,Z1919,Z1919⟩,⟨Z2839,Z6500,Z2839,Z2839⟩,⟨Z3864,(R Z7326 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z162,(R Z4264 u90 90),(R Z7692 u28 28),Z162⟩,⟨(R u71 Z1171 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),Z5773,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3205 126),(R Z6775 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5365 u90 90),Z1553,Z1553⟩,⟨(R Z2427 u43 43),Z5968,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,(R (R Z6913 u75 75) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4781 u56 56) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u98 Z1762 98),(R (R Z5563 u56 56) u120 120),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2660 u123 123),(R Z6256 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3715,(R Z7114 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z976,(R (R Z5057 u84 84) u90 90),Z976,Z976⟩,⟨(R u98 Z1968 98),(R Z5668 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2933 57),(R Z6560 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z3903 u84 84),(R Z7393 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4038 u56 56) u120 120),(R Z7561 u108 108),(R u1 Z13 1)⟩,⟨(R Z1074 u117 117),(R Z5114 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5706 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6682,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4371,(R Z7762 u28 28),Z247⟩,⟨(R u57 Z1244 57),Z5285,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u43 43),Z5822,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3294 126),Z6818,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z456,Z4647,Z456,Z456⟩,⟨Z1603,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1603,Z1603⟩,⟨(R Z2475 u64 64),Z6031,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R Z6978 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z4827,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z5592,Z1827,Z1827⟩,⟨Z2706,(R Z6404 u83 83),Z2706,Z2706⟩,⟨Z3778,(R Z7181 u75 75),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u84 84),(R (R (R Z7593 u28 28) u83 83) u108 108),(R u65 Z30 65)⟩,⟨Z1113,(R Z5166 u84 84),Z1113,Z1113⟩,⟨Z2071,Z5732,Z2071,Z2071⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6727 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4431,Z7848,(R u7 Z315 7)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),Z5306,(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123)⟩,⟨Z2346,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2346,Z2346⟩,⟨Z3351,(R Z6865 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z546,(R (R Z4699 u56 56) u120 120),Z546,Z546⟩,⟨(R Z1658 u80 80),Z5511,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),(R Z6118 u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z7031 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4856 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),Z5625,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2777 62),(R Z6448 u83 83),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,(R Z7258 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R Z7633 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5197 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5761,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3182 62),(R (R Z6751 u75 75) u83 83),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4502 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,(R Z5344 u90 90),Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4760 u84 84),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1749 98),(R (R Z5539 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2613,(R Z6208 u75 75),Z2613,Z2613⟩,⟨Z3663,(R Z7064 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R Z913 u84 84),(R Z4885 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5648 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2847 u56 56),Z6512,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3874,Z7337,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z182,(R Z4283 u90 90),Z7698,Z182⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5777,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3209 126),(R Z6796 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4578 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1578 u27 27),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2432 107),(R Z5980 u83 83),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3495,Z6923,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4786 u90 90),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1787 u43 43),Z5570,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2666,(R Z6277 u108 108),Z2666,Z2666⟩,⟨Z3733,(R (R Z7133 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z983,(R Z5065 u84 84),Z983,Z983⟩,⟨(R u7 Z1981 7),Z5680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3980 u84 84),(R (R Z7497 u83 83) u108 108),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4044,(R Z7571 u83 83),(R u1 Z17 1)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨Z2024,Z5711,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6708,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4392,(R Z7819 u108 108),(R Z294 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5289 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2310,(R (R Z5829 u56 56) u120 120),Z2310,Z2310⟩,⟨(R Z3315 u120 120),Z6832,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z481,(R (R Z4664 u56 56) u120 120),Z481,Z481⟩,⟨Z1633,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1633,Z1633⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6052 u83 83),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3563,Z6990,Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4834 u117 117),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1837,Z5600,Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6412 u28 28) u83 83),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,(R Z7204 u75 75),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u84 84),(R Z7612 u83 83),(R u65 Z34 65)⟩,⟨Z1118,(R Z5171 u84 84),Z1118,Z1118⟩,⟨(R Z2079 u120 120),Z5737,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6734,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4448,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1439,(R (R Z5310 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u62 Z2354 62),Z5852,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,(R Z6874 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z551 16),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5518 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2581 u34 34),Z6127,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3613,(R Z7037 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),Z4862,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,Z5631,Z1877,Z1877⟩,⟨(R u62 Z2790 62),Z6470,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R (R Z7283 u75 75) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4242 u56 56) u120 120),Z7668,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z6759 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4524,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1496,(R Z5351 u90 90),Z1496,Z1496⟩,⟨Z2401,Z5910,Z2401,Z2401⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z605 14),(R Z4767 u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u98 Z1754 98),Z5544,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2626,(R Z6224 u75 75),Z2626,Z2626⟩,⟨Z3690,Z7084,Z3690,Z3690⟩⟩,⟨⟨Z924,(R (R Z4891 u56 56) u120 120),Z924,Z924⟩,⟨(R u98 Z1951 98),Z5653,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2868,(R Z6520 u108 108),Z2868,Z2868⟩,⟨Z3878,(R Z7349 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4287 u90 90),Z7725,(R Z190 u84 84)⟩,⟨(R Z1206 u56 56),Z5257,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5782,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R Z3232 u64 64),Z6804,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4587,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1583,(R Z5375 u90 90),Z1583,Z1583⟩,⟨Z2437,(R Z5992 u28 28),Z2437,Z2437⟩,⟨Z3503,(R Z6946 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4793 u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u107 Z1793 107),Z5576,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,(R Z6352 u83 83),Z2674,Z2674⟩,⟨Z3741,(R Z7154 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z1032,(R Z5071 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5689 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3988 u90 90),(R Z7508 u108 108),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4128 u84 84) u90 90),(R Z7581 u83 83),(R u65 Z21 65)⟩,⟨(R Z1097 u30 30),(R Z5140 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2048,Z5715,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6714 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4407 u117 117),Z7825,(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,(R (R Z5835 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3320,(R Z6841 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z490 u90 90),(R Z4680 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1641,(R Z5411 u90 90),Z1641,Z1641⟩,⟨(R (R Z2506 u80 80) u108 108),Z6080,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3569,Z7002,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4839,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u98 Z1848 98),Z5606,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2726,(R Z6426 u83 83),Z2726,Z2726⟩,⟨Z3801,(R (R (R Z7217 u28 28) u75 75) u83 83),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7621 u83 83),(R u1 Z41 1)⟩,⟨Z1124,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨Z2083,(R Z5743 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6739,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z5330 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R Z5859 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,(R Z6880 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z4722 u56 56) u120 120),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1700 65),Z5525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u34 34),Z6168,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3620,(R (R Z7049 u75 75) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z877,Z4867,Z877,Z877⟩,⟨Z1894,(R (R Z5635 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6486,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R Z7316 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R Z7682 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u126 Z3201 126),Z6765,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4542 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1530 126),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2417,Z5956,Z2417,Z2417⟩,⟨Z3451,Z6900,Z3451,Z3451⟩⟩,⟨⟨Z625,Z4772,Z625,Z625⟩,⟨(R u98 Z1758 98),Z5559,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2640,(R Z6244 u83 83),Z2640,Z2640⟩,⟨Z3707,(R (R Z7097 u28 28) u83 83),Z3707,Z3707⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z4898 u56 56) u117 117) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1959,(R (R Z5660 u56 56) u120 120),Z1959,Z1959⟩,⟨(R (R Z2874 u117 117) u120 120),Z6532,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3882,(R Z7366 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4296 u90 90),(R Z7749 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5265 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,(R (R Z5786 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3247,(R (R Z6808 u28 28) u83 83),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R Z5380 u90 90),Z1588,Z1588⟩,⟨(R u107 Z2444 107),(R Z6014 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,(R (R Z6961 u28 28) u83 83),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4798 u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u107 Z1805 107),(R Z5582 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2681,Z6360,Z2681,Z2681⟩,⟨Z3756,(R Z7163 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1046,(R (R Z5081 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5693,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6646,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4004,Z7520,Z4004,Z4004⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R Z7548 u108 108),(R u1 Z6 1)⟩,⟨Z1070,(R (R Z5111 u84 84) u117 117),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z5701,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6668,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u90 90),(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5274 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2261,(R Z5819 u117 117),Z2261,Z2261⟩,⟨(R Z3263 u123 123),(R Z6815 u83 83),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4639 u56 56) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1594,(R Z5395 u90 90),Z1594,Z1594⟩,⟨(R u16 Z2461 16),Z6028,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3528,(R Z6970 u83 83),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R Z4822 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,Z5588,Z1824,Z1824⟩,⟨Z2694,Z6392,Z2694,Z2694⟩,⟨Z3763,Z7172,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4144 u84 84),(R (R Z7590 u28 28) u83 83),(R u65 Z27 65)⟩,⟨Z1105,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1105,Z1105⟩,⟨Z2058,(R Z5728 u117 117),Z2058,Z2058⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z310 7),Z4414,Z7842,(R u7 Z310 7)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5301,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2342,Z5842,Z2342,Z2342⟩,⟨Z3328,(R Z6847 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4692,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1655 u80 80),(R Z5417 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2535 121),Z6100,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7023 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),Z4848,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1857 98),(R (R Z5614 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2744,(R (R Z6436 u83 83) u108 108),Z2744,Z2744⟩,⟨Z3809,(R (R Z7250 u28 28) u75 75),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R (R Z7627 u83 83) u108 108),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5189 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5749 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6747,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),(R Z5340 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5866 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z6888 u83 83),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z4728 u56 56) u120 120),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1743 98),Z5536,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u98 Z2602 98),(R Z6188 u75 75),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3649,Z7059,Z3649,Z3649⟩⟩,⟨⟨Z909,Z4882,Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R Z5644 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2840,Z6506,Z2840,Z2840⟩,⟨Z3866,(R (R Z7328 u83 83) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z163,(R Z4274 u90 90),(R (R Z7693 u28 28) u108 108),Z163⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2180 98),Z5774,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3206 126),(R Z6793 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4567,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,(R Z5366 u90 90),Z1557,Z1557⟩,⟨(R u107 Z2428 107),Z5974,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩,⟨⟨(R Z650 u78 78),Z4782,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u98 Z1763 98),Z5564,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2661 u83 83) u123 123),Z6266,(R (R Z2661 u83 83) u123 123),(R (R Z2661 u83 83) u123 123)⟩,⟨Z3725,Z7116,Z3725,Z3725⟩⟩,⟨⟨Z977,(R Z5059 u84 84),Z977,Z977⟩,⟨(R u98 Z1969 98),(R (R Z5669 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2938 57),(R Z6562 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3963 u56 56) u120 120),(R Z7394 u108 108),(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4039 u56 56) u120 120),(R Z7562 u108 108),(R u1 Z14 1)⟩,⟨(R Z1075 u117 117),(R Z5115 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z5707,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6688,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4376,(R (R Z7764 u28 28) u108 108),(R u14 Z267 14)⟩,⟨(R u57 Z1253 57),Z5286,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R Z5824 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6819 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4651,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1606,(R Z5401 u90 90),Z1606,Z1606⟩,⟨Z2482,Z6032,Z2482,Z2482⟩,⟨Z3545,Z6980,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),Z4828,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R (R Z5595 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6406 u83 83),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7182 u75 75),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),(R (R Z7594 u28 28) u83 83),(R u65 Z31 65)⟩,⟨Z1114,(R Z5167 u84 84),Z1114,Z1114⟩,⟨Z2074,(R Z5734 u117 117),Z2074,Z2074⟩,⟨(R (R Z3094 u28 28) u64 64),Z6729,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4439,(R Z7849 u108 108),(R u7 Z316 7)⟩,⟨(R u91 Z1426 91),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2347,(R Z5849 u117 117),Z2347,Z2347⟩,⟨Z3352,Z6867,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4700 u56 56) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1659,Z5513,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6120 u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7032 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6452,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3825,(R Z7273 u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4234,Z7636,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1139 7),(R Z5198 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5762,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6753 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4504 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,(R Z5345 u90 90),Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R Z5871 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4762 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u98 Z1750 98),Z5540,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2619,(R Z6212 u75 75),Z2619,Z2619⟩,⟨Z3665,Z7066,Z3665,Z3665⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4886 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5650 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6514,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3875,(R Z7339 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z185,(R Z4284 u90 90),Z7712,Z185⟩,⟨Z1194,(R Z5254 u117 117),Z1194,Z1194⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z5778,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3210 126),Z6797,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4579 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1579 u27 27),(R Z5371 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2433 107),Z5984,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z657 14),(R Z4789 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,Z5571,Z1788,Z1788⟩,⟨Z2668,Z6284,Z2668,Z2668⟩,⟨Z3735,(R Z7135 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z986,(R Z5066 u84 84),Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5683 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6584,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3982,(R Z7499 u83 83),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4121 u84 84),(R Z7572 u83 83),(R u1 Z18 1)⟩,⟨Z1082,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6710,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4399,Z7821,(R Z295 u78 78)⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2316,Z2316⟩,⟨Z3317,(R Z6835 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4666,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1634,(R Z5406 u90 90),Z1634,Z1634⟩,⟨(R (R Z2503 u80 80) u108 108),Z6056,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3564,(R Z6996 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z4835 u56 56) u120 120),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1838,Z5601,Z1838,Z1838⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6416 u83 83),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3789,(R (R Z7211 u75 75) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4176 u84 84) u117 117),(R Z7613 u83 83),(R u1 Z36 1)⟩,⟨Z1119,(R Z5172 u84 84),Z1119,Z1119⟩,⟨(R Z2080 u120 120),(R (R Z5740 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6735 u83 83),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z4452,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5311 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z5854 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5519,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2582,(R Z6154 u108 108),Z2582,Z2582⟩,⟨Z3615,(R Z7039 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R Z859 u83 83),Z4863,(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1879,Z5632,Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z6472,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R (R Z7288 u75 75) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4243 u56 56) u120 120),Z7672,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u126 Z3198 126),(R (R Z6760 u75 75) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1497,(R Z5353 u90 90),Z1497,Z1497⟩,⟨Z2404,Z5930,Z2404,Z2404⟩,⟨Z3443,(R Z6897 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z606 14),(R Z4768 u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u98 Z1755 98),(R Z5547 u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2631,(R Z6226 u75 75),Z2631,Z2631⟩,⟨Z3691,Z7090,Z3691,Z3691⟩⟩,⟨⟨(R Z938 u27 27),Z4893,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1952,Z5656,Z1952,Z1952⟩,⟨Z2869,Z6524,Z2869,Z2869⟩,⟨Z3879,(R Z7355 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4288 u90 90),(R Z7727 u108 108),(R Z191 u84 84)⟩,⟨(R Z1207 u56 56),Z5258,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2253,Z2253⟩,⟨(R Z3233 u64 64),Z6805,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1584 91),(R Z5376 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u107 Z2438 107),Z6004,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3505,(R Z6949 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4794 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u107 Z1796 107),(R Z5577 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2675,Z6356,Z2675,Z2675⟩,⟨Z3752,Z7155,Z3752,Z3752⟩⟩,⟨⟨Z1038,(R Z5072 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6632,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3995,Z7510,Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R (R Z7584 u83 83) u108 108),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R Z5141 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,Z5716,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6715,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4408 u117 117),Z7826,(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),(R (R Z5295 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,(R (R Z5836 u56 56) u120 120),Z2325,Z2325⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1643,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1643,Z1643⟩,⟨Z2507,Z6084,Z2507,Z2507⟩,⟨Z3570,Z7017,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4841,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1850,Z5609,Z1850,Z1850⟩,⟨Z2729,(R Z6428 u83 83),Z2729,Z2729⟩,⟨Z3803,(R (R (R Z7223 u75 75) u83 83) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R Z7622 u83 83),(R u65 Z62 65)⟩,⟨Z1125,(R Z5181 u84 84),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6741,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,(R Z5332 u90 90),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z5860 u56 56) u120 120),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3382,Z6883,Z3382,Z3382⟩⟩,⟨⟨Z561,(R (R Z4723 u56 56) u120 120),Z561,Z561⟩,⟨(R u65 Z1701 65),(R (R Z5529 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u98 Z2589 98),(R Z6172 u75 75),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3642,Z7054,Z3642,Z3642⟩⟩,⟨⟨Z879,Z4877,Z879,Z879⟩,⟨Z1895,Z5636,Z1895,Z1895⟩,⟨Z2825,Z6488,Z2825,Z2825⟩,⟨Z3861,(R Z7320 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4252,(R Z7683 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u34 34),(R Z5770 u117 117),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3202 126),(R Z6766 u83 83),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4543 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u126 Z1535 126),(R Z5361 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2423 u43 43),Z5958,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,(R Z6903 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z644,Z4774,Z644,Z644⟩,⟨(R u98 Z1759 98),Z5560,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2642,Z6246,Z2642,Z2642⟩,⟨Z3708,(R Z7102 u83 83),Z3708,Z3708⟩⟩,⟨⟨Z971,(R Z4900 u117 117),Z971,Z971⟩,⟨(R u98 Z1961 98),Z5664,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6544 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3885,Z7377,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5266,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2257,(R (R Z5787 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3257,(R Z6809 u83 83),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R Z4635 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1589,(R Z5381 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2446 107),(R Z6016 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,(R Z6964 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4813,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u107 Z1808 107),(R Z5583 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2682,Z6368,Z2682,Z2682⟩,⟨Z3757,Z7165,Z3757,Z3757⟩⟩,⟨⟨Z1047,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6652,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4010,(R Z7526 u28 28),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4023,(R Z7557 u108 108),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R Z7760 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨Z2262,(R (R Z5820 u56 56) u120 120),Z2262,Z2262⟩,⟨(R u126 Z3291 126),(R Z6816 u83 83),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4640 u56 56) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u91 Z1597 91),(R Z5397 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2463 16),Z6029,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3530,(R Z6972 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4823 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z5590,Z1825,Z1825⟩,⟨Z2695,Z6394,Z2695,Z2695⟩,⟨Z3775,(R Z7176 u75 75),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4146 u84 84),(R (R Z7591 u28 28) u83 83),(R u65 Z28 65)⟩,⟨Z1107,(R Z5155 u84 84),Z1107,Z1107⟩,⟨Z2061,(R (R Z5729 u56 56) u120 120),Z2061,Z2061⟩,⟨Z3079,(R Z6721 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z312 7),Z4416,(R Z7843 u108 108),(R u7 Z312 7)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u83 83) 91) u123 123),Z5302,(R (R u91 (R (R Z1391 u75 75) u83 83) 91) u123 123),(R (R u91 (R (R Z1391 u75 75) u83 83) 91) u123 123)⟩,⟨Z2344,(R (R Z5844 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3337,(R Z6852 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4696 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1656 u80 80),Z5509,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2541 121),Z6108,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R Z7027 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z4849,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1860 98),Z5615,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2745,(R Z6440 u83 83),Z2745,Z2745⟩,⟨Z3821,(R (R Z7252 u28 28) u75 75),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R (R Z7628 u83 83) u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6748 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4488,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1475,(R Z5341 u90 90),Z1475,Z1475⟩,⟨(R u126 Z2380 126),(R (R Z5867 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4751 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1744 98),Z5537,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2605 98),(R Z6192 u75 75),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4883,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5646,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2842,Z6508,Z2842,Z2842⟩,⟨Z3868,Z7332,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R Z4275 u90 90),(R Z7695 u28 28),Z164⟩,⟨(R Z1177 u83 83),Z5247,(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨(R Z2185 u108 108),(R Z5775 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3207 126),Z6794,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1563,(R Z5367 u90 90),Z1563,Z1563⟩,⟨Z2429,Z5976,Z2429,Z2429⟩,⟨Z3472,(R Z6919 u83 83),Z3472,Z3472⟩⟩,⟨⟨Z651,Z4783,Z651,Z651⟩,⟨(R u98 Z1764 98),Z5565,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2663 u83 83) u123 123),Z6268,(R (R Z2663 u83 83) u123 123),(R (R Z2663 u83 83) u123 123)⟩,⟨Z3729,(R Z7124 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z980,(R Z5062 u84 84),Z980,Z980⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨(R u57 Z2939 57),(R Z6568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3978 u84 84),(R Z7490 u83 83),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4040 u56 56) u120 120),Z7566,(R u1 Z15 1)⟩,⟨Z1076,(R Z5116 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5709,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6694 u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z270,Z4383,(R Z7768 u28 28),Z270⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5287,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2299,(R (R Z5825 u56 56) u120 120),Z2299,Z2299⟩,⟨(R u126 Z3303 126),Z6822,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4662 u56 56) u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u16 Z1614 16),(R Z5402 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2488,Z6046,Z2488,Z2488⟩,⟨Z3547,Z6985,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4831,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,Z5596,Z1835,Z1835⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6408 u83 83),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,(R (R Z7184 u75 75) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u84 84),(R (R Z7595 u28 28) u83 83),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5168 u84 84) u117 117),Z1115,Z1115⟩,⟨(R Z2077 u120 120),(R (R Z5735 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6731 u75 75),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1427 91),(R Z5308 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R (R Z5850 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R u1 Z1672 1),Z5514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),Z6124,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R Z7033 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),Z4860,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R (R Z5629 u56 56) u120 120),Z1874,Z1874⟩,⟨(R u62 Z2781 62),Z6460,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R (R Z7274 u75 75) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4236,(R Z7639 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1141 7),(R Z5201 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5763,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6754 u28 28) u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z334,Z4516,Z334,Z334⟩,⟨Z1490,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨(R u126 Z2391 126),(R (R Z5872 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4764 u84 84) u117 117),Z599,Z599⟩,⟨(R u98 Z1752 98),Z5541,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2620,(R Z6216 u75 75),Z2620,Z2620⟩,⟨Z3668,Z7067,Z3668,Z3668⟩⟩,⟨⟨(R Z915 u90 90),Z4887,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R (R Z5651 u56 56) u120 120),Z1928,Z1928⟩,⟨(R Z2849 u56 56),Z6516,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3876,Z7346,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4285 u90 90),Z7713,(R Z188 u84 84)⟩,⟨Z1203,(R (R Z5255 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z5779 u117 117),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3211,Z6799,Z3211,Z3211⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4580 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5372 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2434 107),Z5986,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4791 u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1790 u43 43),(R Z5573 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2669,Z6292,Z2669,Z2669⟩,⟨Z3737,(R Z7141 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z989,(R (R Z5069 u84 84) u117 117),Z989,Z989⟩,⟨(R u7 Z1986 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),(R Z6588 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3984,(R Z7500 u83 83),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u84 84),(R Z7577 u83 83),(R u65 Z19 65)⟩,⟨Z1088,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨Z2035,(R Z5713 u117 117),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6712,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4400,Z7822,(R Z297 u78 78)⟩,⟨(R u121 Z1280 121),Z5291,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,(R Z5833 u117 117),Z2318,Z2318⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u78 78),Z4668,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1637,(R Z5407 u90 90),Z1637,Z1637⟩,⟨(R Z2504 u80 80),Z6074,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,(R (R Z6997 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4836,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u98 Z1845 98),Z5602,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2722,(R Z6422 u83 83),Z2722,Z2722⟩,⟨Z3799,(R Z7213 u75 75),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7614 u83 83) u108 108),(R u1 Z37 1)⟩,⟨Z1121,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1121,Z1121⟩,⟨(R Z2081 u120 120),Z5741,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6737,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4459 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5856,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3372,(R Z6878 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z555,(R (R (R Z4712 u56 56) u117 117) u120 120),Z555,Z555⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5520,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2584 u34 34),Z6162,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3616,(R (R Z7040 u75 75) u83 83),Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R Z4865 u56 56) u120 120),Z864,Z864⟩,⟨Z1885,Z5633,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6476,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7292 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4244 u56 56) u120 120),(R Z7674 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5207 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5767,Z2140,Z2140⟩,⟨(R u126 Z3199 126),(R Z6761 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4536,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1498,(R Z5356 u90 90),Z1498,Z1498⟩,⟨Z2411,Z5947,Z2411,Z2411⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z609 14),Z4770,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u98 Z1756 98),(R (R Z5548 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2632,(R Z6228 u75 75),Z2632,Z2632⟩,⟨Z3694,(R Z7091 u108 108),Z3694,Z3694⟩⟩,⟨⟨Z940,(R (R Z4895 u56 56) u120 120),Z940,Z940⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R (R Z2872 u117 117) u120 120),Z6526,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3880,(R Z7357 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4291 u90 90),(R Z7729 u108 108),(R Z192 u84 84)⟩,⟨Z1210,Z5260,Z1210,Z1210⟩,⟨Z2254,(R Z5784 u117 117),Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z6806 u83 83),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1585 91),(R Z5377 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2439 107),Z6008,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3506,(R Z6955 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R (R Z4796 u56 56) u90 90) u120 120),Z705,Z705⟩,⟨Z1797,(R (R Z5578 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2676,Z6358,Z2676,Z2676⟩,⟨Z3753,(R Z7159 u108 108),Z3753,Z3753⟩⟩,⟨⟨Z1041,(R (R Z5074 u84 84) u90 90),Z1041,Z1041⟩,⟨(R u7 Z1993 7),Z5691,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4000,(R Z7512 u28 28),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u84 84),(R Z7585 u83 83),(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),Z5725,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),Z6717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4410 u56 56) u120 120),(R Z7828 u108 108),(R u7 Z306 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5296,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2328,(R Z5839 u117 117),Z2328,Z2328⟩,⟨Z3322,(R Z6843 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4683 u56 56) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1650,(R (R Z5414 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7018 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z777 16),Z4842,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1851,Z5610,Z1851,Z1851⟩,⟨Z2735,(R Z6430 u83 83),Z2735,Z2735⟩,⟨Z3805,(R Z7227 u75 75),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),(R (R Z7623 u83 83) u108 108),(R u65 Z63 65)⟩,⟨Z1126,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨(R u57 Z2091 57),Z5746,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6743,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4472,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),(R Z5333 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),(R (R Z5861 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R Z6884 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z4724 u56 56) u120 120),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1704 65),Z5532,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u98 Z2596 98),(R Z6178 u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3644,(R Z7055 u83 83),Z3644,Z3644⟩⟩,⟨⟨Z882,(R Z4879 u117 117),Z882,Z882⟩,⟨Z1897,Z5637,Z1897,Z1897⟩,⟨Z2836,Z6492,Z2836,Z2836⟩,⟨Z3862,(R (R Z7322 u28 28) u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4259 u90 90),(R Z7690 u28 28),Z141⟩,⟨(R u71 Z1165 71),Z5234,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u34 34),(R (R Z5771 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u126 Z3203 126),Z6767,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4544 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u126 Z1541 126),(R Z5362 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z5960,Z2425,Z2425⟩,⟨Z3456,(R Z6905 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R Z646 u78 78),Z4776,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u98 Z1760 98),Z5561,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2645,Z6248,Z2645,Z2645⟩,⟨Z3710,(R (R Z7103 u83 83) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z973,(R (R Z4901 u56 56) u120 120),Z973,Z973⟩,⟨(R u98 Z1962 98),Z5665,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2876 u120 120),(R Z6548 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3886,Z7378,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7752 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5267,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2258,Z5788,Z2258,Z2258⟩,⟨(R Z3258 u123 123),(R Z6811 u83 83),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1590 91),(R Z5390 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2451,Z6020,Z2451,Z2451⟩,⟨Z3522,(R Z6965 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4814,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1814,(R (R Z5584 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2686,Z6376,Z2686,Z2686⟩,⟨Z3759,(R Z7167 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z1049,(R (R Z5086 u84 84) u90 90),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5696,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6656,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4012,(R (R Z7527 u28 28) u108 108),Z4012,Z4012⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32986 ok32986)
