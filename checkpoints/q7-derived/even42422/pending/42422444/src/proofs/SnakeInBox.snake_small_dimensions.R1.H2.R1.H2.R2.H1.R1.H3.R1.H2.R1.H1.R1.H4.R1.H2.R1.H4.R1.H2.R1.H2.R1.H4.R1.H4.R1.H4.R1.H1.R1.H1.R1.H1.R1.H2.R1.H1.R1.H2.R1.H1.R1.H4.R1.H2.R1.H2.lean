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
private def s29354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116555346771979) (lf 90117) (lf 90117)) (node (lf 11068532859376786292772) (lf 7822284280641524072506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085524113) (lf 1130493676355878932) (lf 123709085524113) (lf 123709085524113)) (node (lf 1711434936395595868) (lf 792723700276658212) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 112711552868493) (lf 7822284261949826400280) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564857) (lf 9150566950839874437184) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 138000118513706) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 117108257235077) (lf 1117004865827602472) (lf 117108257235077) (lf 117108257235077)) (node (lf 6644392003) (lf 9371954907919625748556) (lf 6644392003) (lf 6644392003)) (node (lf 15638241507) (lf 828743704423596040) (lf 15638241507) (lf 15638241507)) (lf 3440987)) (node (node (lf 532497) (lf 9371981911925203976236) (lf 532497) (lf 532497)) (node (lf 1663051) (lf 15301689444) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 8560145011103226118156) (lf 69826438291503) (lf 69826438291503)) (lf 102263909990440))) (node (node (node (lf 1335443) (lf 1026943867054456843) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 9150503897146556252218) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 137999715434518) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 8560199070791429079082) (lf 2089087) (lf 2089087))) (node (node (lf 1187979) (lf 112160387203096) (lf 1187979) (lf 1187979)) (node (lf 105015911211163) (lf 7822338331533634011208) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 5972893719) (lf 17046683688) (lf 5972893719) (lf 5972893719)) (node (lf 15369674953) (lf 9150566961834990714964) (lf 15369674953) (lf 15369674953)) (node (lf 16040911075) (lf 1071957875511640072) (lf 16040911075) (lf 16040911075)) (lf 3457383)) (node (node (lf 12013887651) (lf 981890277923356724) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 138002266234954) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007699) (lf 8781343814799604269076) (lf 1007699) (lf 1007699)) (lf 119852807651339))) (node (node (node (lf 1220741) (lf 17046790270) (lf 1220741) (lf 1220741)) (node (lf 1564847) (lf 9371954898024021098554) (lf 1564847) (lf 1564847)) (node (lf 14899888326) (lf 1130500273828397082) (lf 14899888326) (lf 14899888326)) (node (lf 17249018081) (lf 108863999901766) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070832476190) (lf 1008916274808094792) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 1103509464806129726) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 6107389979) (lf 7527172396562072010796) (lf 6107389979) (lf 6107389979)) (node (lf 12027736542807803314182) (lf 1117009263874359380) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659657) (lf 6493920523659648335884) (lf 128108608659657) (lf 128108608659657)) (lf 3424633)) (node (node (lf 15503581347) (lf 112157300195380) (lf 15503581347) (lf 15503581347)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 1126034062429536434) (lf 765696601867108374) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 981886982677020730))) (node (node (node (lf 900803498022609028) (lf 954846689523826712) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105564995944592) (lf 7822338327135587500096) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357961290) (lf 1130507971080994852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 8560226107782356140102) (lf 3293449) (lf 3293449))) (node (node (lf 3422773267) (lf 102258474123304) (lf 3422773267) (lf 3422773267)) (node (lf 4362592305) (lf 8265096220299510841420) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1103509466014089296) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 1144034160576118874) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288167125515646877738) (lf 7674539165976971395084) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255)) (node (node (lf 90068884532267570048622602) (lf 1035951066443415604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 8560054946807259938842) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1144019866924613643)))) (node (node (node (node (lf 548875) (lf 1144030862041055243) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 105565599039546) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 138001058529300) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 936849888569327652) (lf 2056381) (lf 2056381))) (node (node (lf 918828891648401546) (lf 105563317338136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711688377) (lf 1008911876761583680) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1130534359763107882) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 954846693886673028) (lf 1008926169741606952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1859779) (lf 1035940071595622476) (lf 1859779) (lf 1859779)) (node (lf 15638241445) (lf 74772696449032) (lf 15638241445) (lf 15638241445)) (lf 3277151)) (node (node (lf 10625756967207314849808) (lf 136350985551916) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 58829040083011) (lf 15435907174) (lf 58829040083011) (lf 58829040083011)) (node (lf 139654017630414) (lf 1044912086343942156) (lf 139654017630414) (lf 139654017630414)) (lf 327691))) (node (node (node (lf 1089541) (lf 125353654567012) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 16845832214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 936849889374634032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302667) (lf 8412670144302153367576) (lf 1302667) (lf 1302667)) (node (lf 9224227824150619963546) (lf 112163608428616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 1130534360165761072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)) (node (node (lf 5972893705) (lf 1008900880973856812) (lf 5972893705) (lf 5972893705)) (node (lf 14295867525) (lf 123159530176596) (lf 14295867525) (lf 14295867525)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 55528357437477) (lf 1116998268757737524) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140427) (lf 1130480481410842632) (lf 51132727140427) (lf 51132727140427)) (node (lf 679987) (lf 828759098391920660) (lf 679987) (lf 679987)) (lf 123154631229492))) (node (node (node (lf 581639) (lf 1026904284635398168) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 126456320278586) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 1130514567479771162) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 114361558040656) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (node (lf 12953575583) (lf 8486529204579442917448) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (lf 3244351)) (node (node (lf 837756402512576650) (lf 900814490588217388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 9372062998708729348180) (lf 13893181639) (lf 13893181639)) (node (lf 128108541542600) (lf 7453151215494289850380) (lf 128108541542600) (lf 128108541542600)) (lf 3539321)) (node (node (lf 26940786647049) (lf 981901273039798324) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1130517864806744072) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 1044928579017981974) (lf 958517) (lf 958517)) (lf 102261695397899))) (node (node (node (lf 1138699) (lf 83569997676568) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 918839884214009920) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825607806998102042) (lf 1130514568150859812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 1044946171204403274) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 1008908577555300392) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171377) (lf 9150539935839179931724) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 127551604064344) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 778271) (lf 8412697176895033917484) (lf 778271) (lf 778271)) (node (lf 57730333745161) (lf 125359358771296) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742797) (lf 8560027917512914272268) (lf 7315742797) (lf 7315742797)) (lf 83572212269080)) (node (node (lf 6862972516324592599178) (lf 1035953265466703924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1103490769752735756) (lf 16040845519) (lf 16040845519)) (node (lf 136905574121656) (lf 1044936278955327514) (lf 136905574121656) (lf 136905574121656)) (lf 109960491778120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947770391609434) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 8265042167208377647162) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 1130517865612050452) (lf 1745107) (lf 1745107)) (node (lf 2105533) (lf 1044925280483475492) (lf 2105533) (lf 2105533))) (node (node (lf 385041) (lf 8043681219631762702360) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 125357211287616) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 1130507971886301232) (lf 761933) (lf 761933)) (lf 3244321)) (node (node (lf 10256524826167014998022) (lf 1026943867054456872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 8781388844198808289288) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 6644129827) (lf 954865381221548084) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 16643981418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712428351662) (lf 81369766215700) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94567328989228))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 8412697184591615311930) (lf 7449600047) (lf 7449600047)) (node (lf 14295916693) (lf 138002668584982) (lf 14295916693) (lf 14295916693)) (node (lf 140203773386943) (lf 8560181059691454447664) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695903) (lf 9371900836136794882072) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 954873079279550536) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 138003608961118) (lf 123710025195727) (lf 123710025195727)) (lf 3391797)) (node (node (lf 12349284500) (lf 1144008871808237612) (lf 12349284500) (lf 12349284500)) (node (lf 954875284611940484) (lf 1026937270387376212) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 66527500755017) (lf 8560226073697495678984) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 125905692565637) (lf 1026930672914726964) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027432139) (lf 1130488177992351752) (lf 14027432139) (lf 14027432139)) (node (lf 2007251) (lf 1044936278552674324) (lf 2007251) (lf 2007251)) (lf 425995))) (node (node (node (lf 79791760533807327459983364) (lf 7379472332187444281368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 136351925076026) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287234073) (lf 1130525562596212762) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 127555697705048) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 136349643374616) (lf 11879456905) (lf 11879456905)) (node (lf 12819325103) (lf 126457259802696) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 1130534361642156102) (lf 6510288977) (lf 6510288977)) (lf 3408193)) (node (node (lf 8043618172539877081226) (lf 7822338316140471222316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503843527) (lf 123159932829786) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084363) (lf 8559955859918876213260) (lf 61030211084363) (lf 61030211084363)) (lf 3391869)) (node (node (lf 1333122667527872548) (lf 14227767348) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 6375989319) (lf 1130531058946473992) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1044943972181000214) (lf 8523817079) (lf 8523817079)) (lf 1116994971498381370))) (node (node (node (lf 614411) (lf 7084387477402337886232) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 8486457142587358347328) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1103509463061299236) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 1220629) (lf 1008911876090232872) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 981896876067078220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 4228112407) (lf 1008900881645305900) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 9371981940512506298464) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 8560054939110678544396) (lf 7315497005) (lf 7315497005)) (lf 954846693215076376)) (node (node (lf 837765199679471754) (lf 15435874356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 1130517865075179532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 909811793030365210) (lf 1007707) (lf 1007707)) (lf 981896878281670732)))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 8265060181606887161914) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794259) (lf 1130531059751780372) (lf 1794259) (lf 1794259)) (node (lf 1941725) (lf 8560081977201117233194) (lf 1941725) (lf 1941725))) (node (node (lf 647179) (lf 9371846792941266337816) (lf 647179) (lf 647179)) (node (lf 11585104751532957909018) (lf 1116998268758081600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 1253401) (lf 1117018059967332392) (lf 1253401) (lf 1253401)) (node (lf 15369609411) (lf 8265123246295321624660) (lf 15369609411) (lf 15369609411)) (node (lf 131407277777095) (lf 8781442887394336833544) (lf 131407277777095) (lf 131407277777095)) (lf 3424613)) (node (node (lf 15235063971) (lf 1144016568389681204) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 137998105485324) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 7010456383720266088468) (lf 974947) (lf 974947)) (lf 102258474123275))) (node (node (node (lf 10000375941) (lf 136348770959466) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 9371927876426256826426) (lf 16040468655) (lf 16040468655)) (node (lf 14899888326) (lf 138004279394326) (lf 14899888326) (lf 14899888326)) (node (lf 1148555359906676926) (lf 8781695110963702595632) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1140957193) (lf 9150566928849641881624) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956091) (lf 8265123239698251857992) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321375) (lf 1130514569895690302) (lf 15101321375) (lf 15101321375)) (lf 3522869)) (node (node (lf 1269787) (lf 9150422824656682041388) (lf 1269787) (lf 1269787)) (node (lf 1026937276964864132) (lf 1035944469642133588) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66527500738601) (lf 666609712141336588) (lf 66527500738601) (lf 66527500738601)) (lf 3424627)) (node (node (lf 125355399856260) (lf 954875276826345524) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906513101) (lf 1103478674856214536) (lf 15906513101) (lf 15906513101)) (node (lf 2056371) (lf 936830092259754004) (lf 2056371) (lf 2056371)) (lf 864793387331960843))) (node (node (node (lf 84122371432581) (lf 94568200896536) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995961004) (lf 8043681241621995257920) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 936853182003937342) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 1008900880973791272) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 136352864600136) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 1103509465611436106) (lf 140752589668572) (lf 140752589668572)) (lf 3211591)) (node (node (lf 172045) (lf 9150503889449974857772) (lf 172045) (lf 172045)) (node (lf 57729796874311) (lf 125358956118106) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 6051225687487578062860) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 58827831894059) (lf 119853881704500) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 1130484879725854732) (lf 14027448519) (lf 14027448519)) (node (lf 66528440295513) (lf 828755800259641370) (lf 66528440295513) (lf 66528440295513)) (lf 1008911878976176192))) (node (node (node (lf 1663115) (lf 837753100688637976) (lf 1663115) (lf 1663115)) (node (lf 11363716796102272647188) (lf 9371900858127027437632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 1130512369530224682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211543)) (node (node (lf 46732801155093) (lf 954875276826345512) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 630578720528236552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178841)) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 139653010145376) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999)) (lf 10200743947)) (node (node (lf 24741897609229) (lf 16643981364) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1103512759985618956) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 7674611236765148987428) (lf 2056379) (lf 2056379)) (lf 13690830859))))) (node (node (node (node (node (lf 155653) (lf 116557561544788) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 8043645209526441345082) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322191048) (lf 1130496974890811412) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 8560081973902582349860) (lf 2105595) (lf 2105595))) (node (node (lf 774698310208405636) (lf 8265006119719660945432) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564851) (lf 9371927879724791709760) (lf 1564851) (lf 1564851)) (node (lf 6241869901) (lf 1130525563669954602) (lf 6241869901) (lf 6241869901)) (lf 3195163)) (node (node (lf 83572884127876) (lf 1144026463994478632) (lf 83572884127876) (lf 83572884127876)) (node (lf 1630403) (lf 125358016593996) (lf 1630403) (lf 1630403)) (node (lf 15906676963) (lf 666607517547266056) (lf 15906676963) (lf 15906676963)) (lf 3473755)) (node (node (lf 794641) (lf 11543593004) (lf 794641) (lf 794641)) (node (lf 50033081294923) (lf 1144039658134257764) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538181550126) (lf 8560181039900245147660) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 125351036780555))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 8043735281518988918842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 138000118136854) (lf 1744981) (lf 1744981)) (node (lf 69826975227999) (lf 1044928579018358826) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1302673) (lf 9150503878454858579992) (lf 1302673) (lf 1302673)) (node (lf 102816351084699) (lf 8265060189303468556360) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1103509463866605616) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 48929945346057) (lf 900814488306352172) (lf 48929945346057) (lf 48929945346057)) (node (lf 14295834757) (lf 9371927890719907987540) (lf 14295834757) (lf 14295834757)) (node (lf 15504007367) (lf 7305766411889671651336) (lf 15504007367) (lf 15504007367)) (lf 3359083)) (node (node (lf 15235113123) (lf 1008911876090232884) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 138003608412254) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007667) (lf 6493992585651732906004) (lf 1007667) (lf 1007667)) (lf 119856096297012))) (node (node (node (lf 1351813) (lf 774702701744554008) (lf 1351813) (lf 1351813)) (node (lf 1958063) (lf 1026922976736215098) (lf 1958063) (lf 1958063)) (node (lf 53332287332425) (lf 138001058578458) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 1044943977549987910) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 9150593950447406153752) (lf 5435957257) (lf 5435957257)) (node (lf 12953575611) (lf 123158724870216) (lf 12953575611) (lf 12953575611)) (node (lf 17114587343) (lf 1130531062570352702) (lf 17114587343) (lf 17114587343)) (lf 3506491)) (node (node (lf 50031738740763) (lf 7822320301741961707564) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106405347334) (lf 1144030862041235540) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 828743704692031500) (lf 136904835915977) (lf 136904835915977)) (lf 3449251)) (node (node (lf 1892515) (lf 13690830900) (lf 1892515) (lf 1892515)) (node (lf 5436465227) (lf 1130512367248523272) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 84668301131798) (lf 991349) (lf 991349)) (lf 1008908577555300359))) (node (node (node (lf 109960827576452) (lf 981868287690702872) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 8043699256020504772672) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1103490771363348516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 1044943972181147718) (lf 3326217) (lf 3326217))) (node (node (lf 5570256915) (lf 123151745187880) (lf 5570256915) (lf 5570256915)) (node (lf 175926223028272) (lf 8412670172889455689804) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1130531063778312272) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 253979) (lf 9150539918246993887276) (lf 253979) (lf 253979)) (node (lf 57730333810761) (lf 136354072559706) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176132714901618730) (lf 693631314334793740) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506559)) (node (node (lf 90068884532267569981440010) (lf 15033172020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1103478675124649996) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 792718202718519322) (lf 141303956185273) (lf 141303956185273)) (lf 918844284475113544)))) (node (node (node (node (lf 286739) (lf 1008926169741606923) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 9150449853951027707962) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229187940496) (lf 1130507970007253012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 101166076330020) (lf 2105589) (lf 2105589))) (node (node (lf 918828891447050372) (lf 9150449835259330035736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622809) (lf 123158187999296) (lf 16711622809) (lf 16711622809)) (node (lf 794717) (lf 134702523875376) (lf 794717) (lf 794717)) (lf 3490077)) (node (node (lf 116558232961156) (lf 1026940568519524392) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 126457528238156) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 693629115311538184) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1144040757645885542) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654017630382) (lf 1071933684510818316) (lf 139654017630382) (lf 139654017630382)) (lf 1138728))) (node (node (node (lf 872488965) (lf 15301640203) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 9150539925943575281722) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623764) (lf 138001460477974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529118) (lf 101166881636400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433739) (lf 954846691000483864) (lf 1433739) (lf 1433739)) (node (lf 9224218816401005428890) (lf 8043735289215570313288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424664121374) (lf 138001998348358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244337)) (node (node (lf 101715094446217) (lf 94565113954348) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369609349) (lf 9150593983432754987092) (lf 15369609349) (lf 15369609349)) (node (lf 66527500755045) (lf 891787498916200456) (lf 66527500755045) (lf 66527500755045)) (lf 3506539)) (node (node (lf 55528894308389) (lf 1144019866924613684) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162635) (lf 1103463281693196296) (lf 59928820162635) (lf 59928820162635)) (node (lf 111830139851395718072385586) (lf 792714904183635988) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125351036878859))) (node (node (node (lf 1122313) (lf 10200875032) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 12483117114) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972287513) (lf 1130517866014703642) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 9371981900930087698456) (lf 9731940489) (lf 9731940489)) (node (lf 17114341567) (lf 125357748158536) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 1130525565549002822) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)) (node (node (lf 981871590588432522) (lf 109962706092076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127007486189767) (lf 8412724223781565628506) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 7674512144379207122956) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075)) (node (node (lf 57727649128485) (lf 1008922871206674484) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 137997836812296) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1044931877552914454) (lf 2040053) (lf 2040053)) (lf 102263910383674))) (node (node (node (lf 106507) (lf 10200973336) (lf 106507) (lf 106507)) (node (lf 1532083) (lf 9150503900445091135552) (lf 1532083) (lf 1532083)) (node (lf 122610379350171) (lf 1103496268921569316) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 1044949469739286608) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 12482723880) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 9371900864724097204300) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 138004279394392) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 2080595991) (lf 981879283881033772) (lf 2080595991) (lf 2080595991)) (node (lf 14027399367) (lf 9150612004428334268512) (lf 14027399367) (lf 14027399367)) (node (lf 7315742765) (lf 828755799320117260) (lf 7315742765) (lf 7315742765)) (lf 837753097467133963)) (node (node (lf 783720904639398026) (lf 15301640244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1130512367516958732) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 855768597501820954) (lf 2056315) (lf 2056315)) (lf 13422911560)))) (node (node (node (node (lf 1138821) (lf 119853881704459) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 109963645616186) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 134700107235348) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 8781695104366632828964) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 8265042148516679974936) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 9150611986836148224064) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1103490772168654896) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 1252013892092182534) (lf 15033172008) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14295834819) (lf 1144026463994724428) (lf 14295834819) (lf 14295834819)) (node (lf 65428391780423) (lf 828755799051681800) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 1351843) (lf 981886979388424244) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 17046683754) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712428351662) (lf 1044916484389912596) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11543085067))) (node (node (node (lf 10000343173) (lf 15436177510) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 981886980462428218) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 16845045782) (lf 14832803989) (lf 14832803989)) (node (lf 1153061709118554334) (lf 8560226095687728234544) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1695919) (lf 8412697165899917639704) (lf 1695919) (lf 1695919)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 134705745166440) (lf 140202833862875) (lf 140202833862875)) (lf 3424565)) (node (node (lf 101165338624136) (lf 7084387488397454164012) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026932878649868420) (lf 125358553464916) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 66527500754985) (lf 1044909887320686600) (lf 66527500754985) (lf 66527500754985)) (lf 3309935)) (node (node (lf 94569074278532) (lf 13422362676) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 1103472077786349576) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 8560145015501272629268) (lf 2007219) (lf 2007219)) (lf 1138740))) (node (node (node (lf 79791760605864921497911300) (lf 7822194189957278826520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 139650460008506) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1130531060154433562) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 139648178307096) (lf 14026940553) (lf 14026940553)) (node (lf 12819325087) (lf 9371981927318366765128) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1130517869235929162) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)) (node (node (lf 221205) (lf 8043699245025388494892) (lf 221205) (lf 221205)) (node (lf 1035941177416278210) (lf 9150593986731289870426) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030211084331) (lf 8781316788803793485836) (lf 61030211084331) (lf 61030211084331)) (lf 3416479)) (node (node (lf 1333122667527872520) (lf 1117009263874179124) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7449731143) (lf 1103512759717183496) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1044949469739221014) (lf 8121147495) (lf 8121147495)) (lf 954868679756480523))) (node (node (node (lf 1155211) (lf 7379535382582227583000) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 954868681233039424) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 5704425491) (lf 12885426216) (lf 5704425491) (lf 5704425491)) (node (lf 1153027620231151792) (lf 119860458373196) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1035953273856082082) (lf 1103512766159634536) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424597)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 15033253984) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676941) (lf 828759097855049740) (lf 15906676941) (lf 15906676941)) (lf 981868287690473483)) (node (node (lf 1417261) (lf 1144040757645852724) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1130525561656688652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007675) (lf 1044919782925336602) (lf 1007675) (lf 1007675)) (lf 1008918476045942860)))) (node (node (node (node (lf 1204363) (lf 14630871130) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 8412634134196832010298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 101166478983210) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 7822338305145354944536) (lf 647199) (lf 647199)) (node (lf 11585104751532957843482) (lf 136352327729216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 1103496269726875696) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 1677910037) (lf 15435874344) (lf 1677910037) (lf 1677910037)) (node (lf 15369674947) (lf 8412697198885266473044) (lf 15369674947) (lf 15369674947)) (node (lf 16040927463) (lf 936849886690279432) (lf 16040927463) (lf 16040927463)) (lf 3457381)) (node (node (lf 1400995) (lf 900825483422728244) (lf 1400995) (lf 1400995)) (node (lf 120410282221763) (lf 137999716098084) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931)) (lf 105557411659787))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 1433771) (lf 1008908578226700346) (lf 1433771) (lf 1433771)) (node (lf 1818834) (lf 138004682096662) (lf 1818834) (lf 1818834)) (node (lf 17249067257) (lf 104465953390654) (lf 17249067257) (lf 17249067257))) (node (node (lf 139277) (lf 9371927857734559154200) (lf 139277) (lf 139277)) (node (lf 69823216705583) (lf 981894677043822664) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 1130517868430622782) (lf 140202833862815) (lf 140202833862815)) (lf 3359035)) (node (node (lf 3959676955) (lf 8412580083304722071596) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 5682263784414951669772) (lf 57731139051561) (lf 57731139051561)) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 981896874993221684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027432077) (lf 1130500272620437512) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 8560226080294565445652) (lf 1859795) (lf 1859795)) (lf 900822189384204346))) (node (node (node (lf 110511187370117) (lf 9150359763266782461976) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318457409680) (lf 8265042170506912530496) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133398212635) (lf 792723702625468452) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 1044939574134636606) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 94565113888808) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 139651399532616) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1130531063375659082) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975)) (node (node (lf 761877) (lf 9371864818334892130348) (lf 761877) (lf 761877)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 6272586616372495335436) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 58827831861283) (lf 14630469684) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 137998104707084) (lf 14966989007) (lf 14966989007)) (node (lf 13872496543863466164312) (lf 7305676349792728727578) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026926277485690944))) (node (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 1387172460461588500) (lf 8265123235300205346880) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956382669815962) (lf 1103492970789290026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927)) (node (node (lf 5704425477) (lf 981896874993221672) (lf 5704425477) (lf 5704425477)) (node (lf 5033746499) (lf 1008918473831350348) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219359170596) (lf 666607513118081032) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342681)) (node (node (lf 122058542669978) (lf 9150611975841031946284) (lf 122058542669978) (lf 122058542669978)) (node (lf 15638012041) (lf 9372063005305799114848) (lf 15638012041) (lf 15638012041)) (node (lf 69826438324327) (lf 101164465717260) (lf 69826438324327) (lf 69826438324327)) (lf 10201686040)) (node (node (lf 26941055082509) (lf 17046683700) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 1130534357749841932) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007725) (lf 765702102512386084) (lf 1007725) (lf 1007725)) (lf 13691347020))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 8265006138411358617658) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 941365585509941392) (lf 1103478675661520916) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 8781442902787499622436) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 8412580072309605793816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12752191666) (lf 8412724209487914467392) (lf 12752191666) (lf 12752191666)) (node (lf 761947) (lf 1103509463463952426) (lf 761947) (lf 761947)) (lf 3244315)) (node (node (lf 954846693886673028) (lf 1008922871206674472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 9150611993433217990732) (lf 1663171) (lf 1663171)) (node (lf 15369789605) (lf 693629111150755848) (lf 15369789605) (lf 15369789605)) (lf 3490139)) (node (node (lf 794689) (lf 1116987273641803820) (lf 794689) (lf 794689)) (node (lf 58829174317131) (lf 136354743648356) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203773452495) (lf 909804096448970764) (lf 140203773452495) (lf 140203773452495)) (lf 9329000488))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8265096210403906191418) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 134701985955862) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975227967) (lf 891813893100847152) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433745) (lf 8043735262827291246616) (lf 1433745) (lf 1433745)) (node (lf 9224227824150620029098) (lf 8412634141893413404744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 1130531061630828592) (lf 69825364451407) (lf 69825364451407)) (lf 3522861)) (node (node (lf 1677893641) (lf 918828887084269612) (lf 1677893641) (lf 1677893641)) (node (lf 15369576581) (lf 8412724220483030745172) (lf 15369576581) (lf 15369576581)) (node (lf 16040911047) (lf 7674701293364533772296) (lf 16040911047) (lf 16040911047)) (lf 3391851)) (node (node (lf 1351717) (lf 105560230330420) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 134705744666728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 828752501322055700) (lf 811091) (lf 811091)) (lf 123151745187847))) (node (node (node (lf 73735) (lf 83566373699608) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 936859785516154954) (lf 17248821441) (lf 17248821441))) (node (node (lf 401425) (lf 9371954879332323426328) (lf 401425) (lf 401425)) (node (lf 140200686117051) (lf 9150593976835685220424) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 1130534361105285182) (lf 17114587295) (lf 17114587295)) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 8043681230626878980140) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106338197510) (lf 136353669906516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 7010429357724455305228) (lf 136904835899593) (lf 136904835899593)) (lf 3473785)) (node (node (lf 1892527) (lf 1117004865827602484) (lf 1892527) (lf 1892527)) (node (lf 5436465223) (lf 1103492968507588616) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1044919782924828694) (lf 958565) (lf 958565)) (lf 1026922976333217803))) (node (node (node (lf 109961364447364) (lf 1008889885857579032) (lf 109961364447364) (lf 109961364447364)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 1130512369127571492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 8781695123058330501190) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 426024) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 954875278302806092) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 1130534362313244752) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 253975) (lf 9371900847131911159852) (lf 253975) (lf 253975)) (node (lf 48933703852041) (lf 139652607492186) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 828752500785184780) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 102816082665643) (lf 1117015860944044084) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1130500272888872972) (lf 14966972615) (lf 14966972615)) (node (lf 140754200461544) (lf 936849887898239002) (lf 140754200461544) (lf 140754200461544)) (lf 981894679258415176)))) (node (node (node (node (lf 548883) (lf 1008926172627337306) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 9371810782835944980538) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 1130512368053829652) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1044936279626416164) (lf 2105581) (lf 2105581))) (node (node (lf 139275) (lf 9371810764144247308312) (lf 139275) (lf 139275)) (node (lf 136902151184537) (lf 9150593972437638709312) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241820749) (lf 138001058758704) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 116558434312324) (lf 119853881704488) (lf 116558434312324) (lf 116558434312324)) (node (lf 14161600707) (lf 9371981929517390020684) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 828752500516749320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408225)) (node (node (lf 2885984291) (lf 9372062976718496792620) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 136354877866086) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 693635708220522516) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959400))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 9371900854828492554298) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 138001997414422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529086) (lf 1044936280431722544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695883) (lf 116558433779736) (lf 1695883) (lf 1695883)) (node (lf 9224227823600260169882) (lf 8265096218100487585864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577569822) (lf 138002266783818) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309873)) (node (node (lf 101165338624136) (lf 11543150636) (lf 101165338624136) (lf 101165338624136)) (node (lf 15369674885) (lf 9371954912317672259668) (lf 15369674885) (lf 15369674885)) (node (lf 57731273498697) (lf 8560181037701221892104) (lf 57731273498697) (lf 57731273498697)) (lf 3539307)) (node (node (lf 55528894341157) (lf 954873077803057204) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1130484879457419272) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 8560081965106489327636) (lf 2056437) (lf 2056437)) (lf 126453166161972))) (node (node (node (lf 40134926082057) (lf 774702702281457688) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215841098488869093392) (lf 1116994970223198266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865689) (lf 84670247796762) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 1044949475108126800) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 10201415704) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117039) (lf 9150611991234194735176) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510338137) (lf 1103509465343000646) (lf 6510338137) (lf 6510338137)) (lf 3309887)) (node (node (lf 981886983952621706) (lf 9150485875051465343020) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15503794375) (lf 8486511200076538052698) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 666609716570521612) (lf 136355080093896) (lf 136355080093896)) (lf 3219847)) (node (node (lf 57727112224777) (lf 1026937269984591924) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 127555697704982) (lf 2007269) (lf 2007269)) (lf 12482723851))) (node (node (node (lf 221195) (lf 1116976278525083672) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 8043735284817523802176) (lf 1466531) (lf 1466531)) (node (lf 121510733439131) (lf 1130517866685792292) (lf 121510733439131) (lf 121510733439131)) (lf 3211535)) (node (node (lf 14161240211) (lf 1116994970222805032) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118384) (lf 8265123241897275113548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 138004682096728) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 15638012103) (lf 9371972933313251541088) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645)) (lf 837753102903230488)) (node (node (lf 837765199746654346) (lf 1117018059967332404) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53331750395977) (lf 1103492968776024076) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 8560145018799807512602) (lf 1040507) (lf 1040507)) (lf 954875280517398604)))) (node (node (node (node (lf 1204357) (lf 119856096428122) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 7822338323837052616762) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 828759099868315690) (lf 2007261) (lf 2007261))) (node (node (lf 253963) (lf 109961363914776) (lf 253963) (lf 253963)) (node (lf 32439015923739) (lf 126456722931776) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1130512369932877872) (lf 14832853205) (lf 14832853205)) (lf 3408169)) (node (node (lf 1252017190694215686) (lf 1035953265466703912) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 15369576643) (lf 136353133035596) (lf 15369576643) (lf 15369576643)) (node (lf 108203214782563847118798918) (lf 828759097586614280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 11476967587) (lf 1008908577555300404) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1144050653250650218) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974965) (lf 6272586620770541846548) (lf 974965) (lf 974965)) (lf 11543863340))) (node (node (node (lf 11074084997) (lf 868363) (lf 11074084997) (lf 11074084997)) (node (lf 1450159) (lf 119859250413626) (lf 1450159) (lf 1450159)) (node (lf 1098999269653364884) (lf 138003608223766) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061709118554302) (lf 1044931877553242160) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 927837191354318986) (lf 981868288764755992) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105565801365676) (lf 9150539933640156676168) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321423) (lf 138004682702958) (lf 15101321423) (lf 15101321423)) (lf 3473717)) (node (node (lf 12349284488) (lf 837764095804915756) (lf 12349284488) (lf 12349284488)) (node (lf 1026937276696379524) (lf 9150611997831264501844) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 57731273269289) (lf 1071931485487562760) (lf 57731273269289) (lf 57731273269289)) (lf 3482023)) (node (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 1130493675550572552) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 8560181044298291658772) (lf 2056419) (lf 2056419)) (lf 136348770959412))) (node (node (node (lf 79791760605869319544422404) (lf 8264916047727113371672) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751766673) (lf 9372062984415078187066) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 1130534358689366042) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 891817185730150462) (lf 3514795) (lf 3514795))) (node (node (lf 14027202705) (lf 864785690750451752) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 13422641224) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564942032) (lf 138002265997386) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 221197) (lf 8265060173910305767468) (lf 221197) (lf 221197)) (node (lf 1646665) (lf 9371954915616207143002) (lf 1646665) (lf 1646665)) (node (lf 59930565173291) (lf 76971719704588) (lf 59930565173291) (lf 59930565173291)) (lf 3441021)) (node (node (lf 1400875) (lf 1144030862041055284) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 127550328864790) (lf 8523800679) (lf 8523800679)) (lf 981890277923356683))) (node (node (node (lf 1269899) (lf 7822257240352062128152) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703204) (lf 116561118134336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675162) (lf 138001058709546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326223)) (node (node (lf 3556974613) (lf 109958276907048) (lf 3556974613) (lf 3556974613)) (node (lf 1153027620231119024) (lf 9150566957436944203852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147913) (lf 1144037459111002208) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 792710506137124876) (lf 15906676909) (lf 15906676909)) (lf 1008889888743620632)) (node (node (lf 26941055131685) (lf 868404) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1103509461450686476) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089211) (lf 1071941381092212762) (lf 2089211) (lf 2089211)) (lf 1035940073810214988)))) (node (node (node (node (lf 1335435) (lf 1144034160575987723) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 918836585679126586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728659) (lf 137999044263958) (lf 1728659) (lf 1728659)) (node (lf 1810621) (lf 1044936280029069354) (lf 1810621) (lf 1810621))) (node (node (lf 647215) (lf 8265060162915189489688) (lf 647215) (lf 647215)) (node (lf 11585104749883086422042) (lf 139650862661696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 1130517867491098672) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 48929945346069) (lf 868392) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295867593) (lf 981901274113589332) (lf 14295867593) (lf 14295867593)) (node (lf 15638257863) (lf 101164197281800) (lf 15638257863) (lf 15638257863)) (lf 3506533)) (node (node (lf 1466531) (lf 918839882200645684) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 138001460928574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899)) (lf 116553870114827))) (node (node (node (lf 1155205) (lf 16644137080) (lf 1155205) (lf 1155205)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (node (lf 1720518) (lf 1130493676758532122) (lf 1720518) (lf 1720518)) (node (lf 17249067233) (lf 1044939579503476798) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473613) (lf 8412724187497681911832) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935505438) (lf 119860189937736) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 138001460691006) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 3959644179) (lf 105564659515436) (lf 3959644179) (lf 3959644179)) (node (lf 12027628456416746422278) (lf 9371981933915436531796) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500509225) (lf 6051198665889813790732) (lf 66527500509225) (lf 66527500509225)) (lf 3375481)) (node (node (lf 125355869642884) (lf 1008918473160097844) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738445) (lf 138001058430984) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 1044916484390453268) (lf 1859763) (lf 1859763)) (lf 954865381221548043))) (node (node (node (lf 110511187435657) (lf 837753097467363352) (lf 110511187435657) (lf 110511187435657)) (node (lf 864788446912544912) (lf 109964048269376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 1130500274499485732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 8560199086184591867974) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 11543085096) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588751483038) (lf 9372062992111659581512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140752589668560) (lf 1130534361910591562) (lf 140752589668560) (lf 140752589668560)) (lf 3260743)) (node (node (lf 761869) (lf 8265096202707324796972) (lf 761869) (lf 761869)) (node (lf 57730333745223) (lf 14630600794) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261609034) (lf 7010456379322219577356) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359103)) (node (node (lf 90067113590792198824411146) (lf 1117012562409111604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1130488178260787212) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 7453250302382673575962) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12885426187))) (node (node (node (lf 5167751181) (lf 9371783742546483036184) (lf 5167751181) (lf 5167751181)) (node (lf 12819308723) (lf 8412697187890150195264) (lf 12819308723) (lf 12819308723)) (node (lf 1810525) (lf 1130514568553513002) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 5704687637) (lf 1008918473160097832) (lf 5704687637) (lf 5704687637)) (node (lf 5570617411) (lf 123158993305676) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426148) (lf 5682263782215928414216) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359067)) (node (node (lf 532505) (lf 9371972904725949218860) (lf 532505) (lf 532505)) (node (lf 128107132035209) (lf 126459138850916) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 1044936278015803404) (lf 69826438324303) (lf 69826438324303)) (lf 1116976279800709144)) (node (node (lf 59926403915789) (lf 1144050653250650164) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 137998641578004) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007709) (lf 8560054952304818077732) (lf 1007709) (lf 1007709)) (lf 981901276328181844))))) (node (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 864793390150582330) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 792714906532446228) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 891813892295540772) (lf 2056413) (lf 2056413))) (node (node (lf 7527046280383705464964) (lf 864774698452910104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526425) (lf 8486511185782886891584) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1130531061228175402) (lf 6510321749) (lf 6510321749)) (lf 3375389)) (node (node (lf 116558434312338) (lf 14227767336) (lf 116558434312338) (lf 116558434312338)) (node (lf 1728707) (lf 9371972922318135263308) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 101164196741128) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 6510092313) (lf 1144008871808679980) (lf 6510092313) (lf 6510092313)) (node (lf 50032947060803) (lf 139653278580836) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773452463) (lf 936825694213242892) (lf 140203773452463) (lf 140203773452463)) (lf 327687))) (node (node (node (lf 873787397950750852) (lf 1117015862219309152) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719403) (lf 954865382698156090) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230546) (lf 138000520839190) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975096895) (lf 909828291610361904) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695889) (lf 8265096191712208519192) (lf 1695889) (lf 1695889)) (node (lf 9224227824150620029082) (lf 918844282260521032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1103512762401538096) (lf 69825364451359) (lf 69825364451359)) (lf 3178801)) (node (node (lf 5972893717) (lf 954857684640104492) (lf 5972893717) (lf 5972893717)) (node (lf 15369674957) (lf 1008922871877861460) (lf 15369674957) (lf 15369674957)) (node (lf 1071984270166999238) (lf 855758701897170952) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3441003)) (node (node (lf 29140078370853) (lf 12885426228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8560027921910960783380) (lf 811059) (lf 811059)) (lf 123151745187851))) (node (node (node (lf 188423) (lf 981868287690604568) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 9371972912422530613306) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1130512368456482842) (lf 53332287332377) (lf 53332287332377)) (node (lf 1157564758855778496) (lf 1044946176573243466) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 663569) (lf 125354526933016) (lf 663569) (lf 663569)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 1130514570432561222) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162431)) (node (node (lf 120409073868947) (lf 8265042159511796252716) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490512067) (lf 139652204838996) (lf 13490512067) (lf 13490512067)) (node (lf 136355080093924) (lf 7305577262904345001996) (lf 136355080093924) (lf 136355080093924)) (lf 3506553)) (node (node (lf 15436464290) (lf 1144026463994478644) (lf 15436464290) (lf 15436464290)) (node (lf 6376005711) (lf 1130514566271811592) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 1044925280483049494) (lf 958549) (lf 958549)) (lf 1035930178205564986))) (node (node (node (lf 109961364504713) (lf 1026904284635496472) (lf 109961364504713) (lf 109961364504713)) (node (lf 3557187619) (lf 8412634137495366893632) (lf 3557187619) (lf 3557187619)) (node (lf 104576584816600607743361050) (lf 1103492970386636836) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 8560226109981379395658) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 136347495333928) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 134705744511064) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 516127) (lf 8265123224305089069100) (lf 516127) (lf 516127)) (node (lf 57729796874249) (lf 1026943867457142880) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 738667310608580620) (lf 7315742821) (lf 7315742821)) (lf 774702708119928856)) (node (node (lf 102815948431523) (lf 1144037459110920244) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1130507969470382092) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 101165405241370) (lf 140754200461496) (lf 140754200461496)) (lf 1008916277022687304)))) (node (node (node (node (lf 548899) (lf 1026940568519524363) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 7822320309438543102010) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1130514567077117972) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 1071957877390688292) (lf 2105565) (lf 2105565))) (node (node (lf 253969) (lf 7822320290746845429784) (lf 253969) (lf 253969)) (node (lf 136352328261784) (lf 9371954901322555981888) (lf 136352328261784) (lf 136352328261784)) (node (lf 761941) (lf 1103486374122078256) (lf 761941) (lf 761941)) (lf 3178785)) (node (node (lf 10256524826167014998022) (lf 14630469672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 13691076684) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 3422904355) (lf 918836583665713204) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 139653412798566) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654017433774) (lf 101165002047508) (lf 139654017433774) (lf 139654017433774)) (lf 900814492802809900))) (node (node (node (lf 2483134469) (lf 126453166194790) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 8265123232001670463546) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262711230484) (lf 138002265882646) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14093884496544902398014) (lf 1071957878195994672) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 9150539907251877609496) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 8412670170690432434248) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 138002669437008) (lf 15101321435) (lf 15101321435)) (lf 3375413)) (node (node (lf 10268868744) (lf 1116987273641361452) (lf 10268868744) (lf 10268868744)) (node (lf 1026937276964864194) (lf 8486529211176512684116) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 57731273498665) (lf 936823495189987336) (lf 57731273498665) (lf 57731273498665)) (lf 3244399)) (node (node (lf 125905692565667) (lf 1008916274136809524) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710733) (lf 137997836271624) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007267) (lf 101165002588180) (lf 2007267) (lf 2007267)) (lf 425991))) (node (node (node (lf 79790579942186610048679940) (lf 7084324427007554584600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681342992) (lf 1144016568390074426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 137999044771866) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1071971072872398928) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 1143997876692402200) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117023) (lf 9371972920119112007752) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338129) (lf 1130531063107223622) (lf 6510338129) (lf 6510338129)) (lf 3350935)) (node (node (lf 981886983751221386) (lf 9371846803936382615596) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15503777987) (lf 1008926170412744794) (lf 15503777987) (lf 15503777987)) (node (lf 136355080077512) (lf 8191020978444014092300) (lf 136355080077512) (lf 136355080077512)) (lf 3375485)) (node (node (lf 57727649128457) (lf 1035944469373550644) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1044939574134423574) (lf 2007253) (lf 2007253)) (lf 12483387450))) (node (node (node (lf 352267) (lf 1143997876691959832) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 8265096213702441074752) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 1130525563267301412) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 945853788618653843) (lf 1144016568389681192) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9445602264933595545776) (lf 8412697194487219961932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 1130531064717836382) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 13490512009) (lf 126458870415456) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 765688908372852748) (lf 7315693613) (lf 7315693613)) (lf 900803497686532120)) (node (node (lf 837764100167843978) (lf 1144039658134208564) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553310987325458780586000) (lf 1130514566540247052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007723) (lf 8560181047596826542106) (lf 1007723) (lf 1007723)) (lf 981896874993221643)))) (node (node (node (node (lf 1335429) (lf 14630469639) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 8043699252721969889338) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1103509461987557396) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 792726998811541546) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 9150485864056349065240) (lf 385035) (lf 385035)) (node (lf 11585104751532957909034) (lf 12885770304) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853197) (lf 1103492971191943216) (lf 14832853197) (lf 14832853197)) (lf 3457321)) (node (node (lf 1252017190627065862) (lf 15301640232) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 14295867587) (lf 139651667968076) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643271) (lf 792708307113869320) (lf 128108608643271) (lf 128108608643271)) (lf 3391845)) (node (node (lf 12013838499) (lf 12482723892) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 139654620758136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 828747003763834900) (lf 1007735) (lf 1007735)) (lf 1116987274916986924))) (node (node (node (lf 1122437) (lf 1138794) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 9150566947541339553850) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 134705744510998) (lf 14967005383) (lf 14967005383)) (node (lf 1153061709118423230) (lf 1071953475720118320) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1130512370872401982) (lf 17114603743) (lf 17114603743)) (lf 3506485)) (node (node (lf 101165338624136) (lf 102266124582956) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026937276964814980) (lf 9371972926716181774420) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 66527500738633) (lf 8781695088973470040072) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)) (node (node (lf 1026915284114751620) (lf 1144024264971190324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832771277) (lf 1130496974085505032) (lf 14832771277) (lf 14832771277)) (node (lf 2056403) (lf 909808494495481876) (lf 2056403) (lf 2056403)) (lf 139646432870411))) (node (node (node (lf 79791760605869320014209030) (lf 8412490000317058220056) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 864788446912544912) (lf 7822320312737077985344) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792317210304249880) (lf 1130496975964553252) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 8560181067388035842110) (lf 3383707) (lf 3383707))) (node (node (lf 936845489248239752) (lf 918828887084204072) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 140200551866543) (lf 1144024264971468872) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709958095056) (lf 1130525565817438282) (lf 123709958095056) (lf 123709958095056)) (lf 3162439)) (node (node (lf 1812111373) (lf 112161729380396) (lf 1812111373) (lf 1812111373)) (node (lf 48933703852103) (lf 1026940568922259546) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 1044912086343401484) (lf 59930564976683) (lf 59930564976683)) (lf 3473789)) (node (node (lf 58827831877675) (lf 1008926169741606964) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1103463281961631756) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 738675007189975066) (lf 2039929) (lf 2039929)) (lf 1008911876090232843))) (node (node (node (lf 1400971) (lf 8043618169236979400728) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703188) (lf 9150539929242110165056) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162391)) (node (node (lf 5704458261) (lf 13422362664) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620096901296) (lf 9371927886321861476428) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13134604257418583777378) (lf 5682227753418909384712) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3539285)) (node (node (lf 14966579355) (lf 9371954890327439704108) (lf 14966579355) (lf 14966579355)) (node (lf 15638077641) (lf 136354475212896) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 8560081960708442816524) (lf 15906480301) (lf 15906480301)) (lf 83569997447179)) (node (node (lf 26941055131661) (lf 139646433312820) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 1044912087619141644) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056411) (lf 828755800930730020) (lf 2056411) (lf 2056411)) (lf 112159515033676)))) (node (node (node (node (lf 1597579) (lf 1144034161448697946) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 112162668904506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 134701180551190) (lf 14698569923) (lf 14698569923)) (node (lf 9445858999802391134396) (lf 8560181056392919564330) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 81605370723245044590002182) (lf 918817893981454360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911276715) (lf 9372062987713613070400) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008927827197329612) (lf 138000521166896) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391789)) (node (node (lf 1677910025) (lf 16643981352) (lf 1677910025) (lf 1677910025)) (node (lf 15369609417) (lf 119860995244116) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526599) (lf 1044936277747367944) (lf 131407143526599) (lf 131407143526599)) (lf 3539301)) (node (node (lf 1859747) (lf 954868679756480564) (lf 1859747) (lf 1859747)) (node (lf 927853687049044106) (lf 138001997799494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 693635712381304852) (lf 1007715) (lf 1007715)) (lf 116557561364532))) (node (node (node (lf 11074183301) (lf 17046683659) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 9150593969139103825978) (lf 16040452267) (lf 16040452267)) (node (lf 1818822) (lf 1130496975293464602) (lf 1818822) (lf 1818822)) (node (lf 17249067201) (lf 936857586492899398) (lf 17249067201) (lf 17249067201))) (node (node (lf 139273) (lf 1008889886529028120) (lf 139273) (lf 139273)) (node (lf 11732696719620923834398) (lf 8412724213885960978504) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114587355) (lf 1130525565012131902) (lf 17114587355) (lf 17114587355)) (lf 3440955)) (node (node (lf 6107127827) (lf 9150449846254446313516) (lf 6107127827) (lf 6107127827)) (node (lf 98531217785703672605851654) (lf 14227947604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 6272559594774731063308) (lf 136904835916005) (lf 136904835916005)) (lf 3408249)) (node (node (lf 1433763) (lf 1026932871938015284) (lf 1433763) (lf 1433763)) (node (lf 8707854109071898132620) (lf 1130507969201946632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 1071938082557329428) (lf 1728691) (lf 1728691)) (lf 981886979388424203))) (node (node (node (lf 83572548509828) (lf 864774695634239512) (lf 83572548509828) (lf 83572548509828)) (node (lf 105564995960976) (lf 9150485886046581620800) (lf 105564995960976) (lf 105564995960976)) (node (lf 50033349713947) (lf 138001058660388) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 936857580050448454) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 1116987273641295912) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 8043735291414593568844) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 1130525566220091472) (lf 140752589652176) (lf 140752589652176)) (lf 3293511)) (node (node (lf 1279072873453092876) (lf 954857686116761644) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 48933166964745) (lf 1117012562409242714) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 7453178237092054122508) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707)) (node (node (lf 90068884478223274941366282) (lf 1026943867054456884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 765696604954247194) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116998270033264704))) (node (node (node (lf 81000834017446539126980612) (lf 7527136356769936703512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515699) (lf 119859653066816) (lf 1515699) (lf 1515699)) (node (lf 6510321755) (lf 1130517867088445482) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 117108257235091) (lf 13690830888) (lf 117108257235091) (lf 117108257235091)) (node (lf 5570650179) (lf 9150593979034708475980) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418583777316) (lf 6493920521460625080328) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3391835)) (node (node (lf 794649) (lf 126455380754476) (lf 794649) (lf 794649)) (node (lf 1044949476249747592) (lf 9371981942711529554020) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438324271) (lf 855760900920426508) (lf 69826438324271) (lf 69826438324271)) (lf 94567328481320)) (node (node (lf 11068262641749675245580) (lf 7527136375461634375738) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556881) (lf 1130488178797658132) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021)) (lf 1026937269984591883))))))
set_option maxRecDepth 524288 in
private def p29354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d402f8f63814e163a7b0c5f50b153d461328f509ebf05940b18c1c9ebb043c06f80db17fd3d6e0ef8f1f813e3c7c34c4f59860a0e927abc5f718fa34ac63c4f5581be3d3232ec73b0cb92f0e2fb8bc71a562f0a7a9c04702213d360238f4c9ea309d476e82988d771d7c35d43b38bee01e469583a117d60ecc6644e898b9209d477285dc8d531a64354824c8ccf1d3433347379e0a09322d5c5ab0c023a2439b46578cae18ba7a7c5c30cae3b9a7a2c74d0d313d0e0398f42991b0f5c6464f3d879e0f4c66346758dc2194e04f86530ce9193e337809e8c93027c335866f0c92193c32c86db1e1f3cf40294f0d8e761b6a646c0730bee3c32604c2fb068924362fb83cf07a632646958c94810f021c7968f0f050231d465a82810482182430185f90bea01bc64682f705ba028c0b0817902ea30a47a2890d0232046c02f803318113cc648e81d711d53bde0278003021d1aa63a686a8991b0a04646424b80f20f5c05a40878502021c1208cb51dee092c0b0817902ea3cc279fcf3f013d3d2e39d867a9e6301cc79c8c01191a3cc401d805f02323d161158c291886011c06f80c5021e3d1479fc67b0e7619ba798cc01185224365de8047045603046218f45023e037c78a424b84823bdc0438193007601cc79c8cb50bf217d416e80b505be3c1c12581f31802071c79f8c8d078216d4798852707b20d2c0318c29008e2432798c1930a3a3cc47a58c289e9b027c337864f0cf6045a7a5c047078216dc4868f4987b61102486c22b121a3d1e04f86730d5b093c328c6510d593cfe614816b18853cf6002833e9e633cc40314c0180da01bc61f490d819203045e4424b832600ec0d94087848201cc79c8cb50c1218142fc85f50436243416e82df05023bdc05a8f0718023cf463a8c29191a310c117816b00da0f040398047049603240608caf177a00c41dd80869e7b323462f81f518e93cee3a5867698030a0479f80311e7924363048605048201cc79c821b196a028c0b0817902ea3d04037822f180224341408f3b1e8700c40414c5d835624b2600cc5d184230f463780c507aa3c6408c811b023e30045da803900bd243665a824100e63ce47a0822f00de05d40bc816101461824302821b0bee3d0c6208c2719420f547818bbb0062021c7a38f19018e32741d98c990ab211744864f19808e3c627a3c11900bd3c0e023802d017e047c027809f1e0619627a1ccb5048201cc79c8f4102f205840fa8281018a08bc0378f430d4e19243358f45985232c402383d5013d3d0e117824c9e830a0463a4f3f8c12181412080731e72086c1408ef701053cf662f8f3b991a07245de4ef78c12180c2fc85f501463bda79cc5f9033607c279bc36b06653cd628783449e6705ac0874f318a8206e2797c74d0d053cb630486050bf2087c1118f2b80ee08f47934f2984463c9e0ca81f09e4b1d2c36b4f23813e19bc790c64f0db60cf278fc74d0cd93be630486030bf217d477c4f1d813e3c6e781868e9837306c0aa807317f53c6606f8f17813e3c56337864f0cf60442789c03b01053c4633b874b0cb13c3e2fc81bd80ee06f2786c3b307413c2e69584409e1300c402f47258ea61c920dec23d03d906d60da801703793c1e2fc85f7029b01d40a6424b84963c1604f86a71e071d2c3354c1b82a6055460d8bfb1e0300e40414eff8bee0f441e68efd99a234ac66e4efb8b6e10ea77cc0a501a23bde17b82dc9deb17443168e750bb53a5601b8e948caf1d7432b874f8e9e18020a8c07502a139de2e88e769de716dc778c35307ca10ea65ac28119693bbe2db843c9ddb02c416e4eeb850e09b41424edd9dba1aea0cfc19d033e1702774c5cb0a8617922efc4290dea177c32ac6550e8d3b9e2e88ee09dcb1cfc358c7530d61179e2e586430512179a771c199004d3b862f6862e9dbf1d7476ec75f0d5d3ace13b86b38c023acc3594edb8b86177a39cc7390b551bce3a186f28dfb1bf43af86868c6b17d431a4ed98e0a1c4c36146ef8dde3b5e3af86fc9dab17e415382a904e207aa769c7430d653b46010802309e53b3e0d1823f03d51c3e11d81ea8817134c3a087430e1d100e20180a708153b3600a802306613b2e0cb81951d9134be068805e9a5701e41ef830b074934a66948d2f06b234aa694cd2d1a620d7469442ab8bf20ac41554ec98bf20aaa363c74b0d8d3b1e2fa863f1d8b0acc30f4d2d86c60d5c6964ec38dba3b06398867c9d7f0f7c75ec3531d77145c2e04eb9815a009a75bc5c509fe3ad630087191d671d0c3aa4199832e06642e04eb193120ac45284eaf8b7610ea1f9c3c307e524fe49f82b114153ab61be80629d57172c2f34ea987b61022753c0d100c53a961bd80629d471d2c3724ea18472164274fc6030c0e137a74ec3db0812028c2634e9b978e11745e64e9180f20c147484e9987b20dac74bc30306a53a56069837900c53a4e069837900c13a461d883d707393a3e30082e30ea21d4c3684e8d890617c41c585691d17118430086fd1d131d7c3a74e87847e07b2742c5c30bba13e4741c73f0e2f1d4c38b4e818c021a8c39a87569cff16dc2d885771cfb126c30f4e7b8be2120c1c584669cf311fc231440187f6100405a4e778bba18b473ac73d1ce71d7c3ae4e7181da052a737c5c30a7a113c2f04415882a105c0134e6d8ad624722edc5c30bb5) (ReplayFast.packedGroup 6 0x31dc33e8c01016202a402285f7005a063400881df05f215647c24f318c06182405885f5015e163c04382f3188619f42fb85f91e8e3cc453f8a09152e075c0a08c3e9e63310c2fc82e104923cc463b4f47988602c42fa80af0b1e021c7d686030c120bcc33e8161008a3d1c1708f7f02aa31127a3cc010bea17e47a38a9d14122a5c2be8f5d19893dfe05882e1198a3ed41e483cf07a63dfa7dac2e10cfa31146218c0102c2011404f866f0e7630ac7d9c67b17ff047c5ff4f3d9e7a33441e58cdc9f6319ac04f4faf85c224ce14989329f5b3ea41148c769f570a4c5174fa783e60932787c55914653c2e2ac8c769dff07cc0ee489f816202bc7b44777913e1ddc65d489f86ca32f23bbc67d188a028c054815302aa302c5f380390776021233ec177016202bc2fa8c431f4e1ddc77f867c8eef17dc2db806f00e23c2c63e467d988605dc0ba8161008a19f463b80bf0eee227c04f4777988602c405785f50b6e08c43bb8c88913f227c787467d9e1e047c05f8f0f02ea058405880af015201142fb85f9029e008401180d9074a043c33e87310ce21b7404f822d045e071c65c8cc50a1e14946048cb69f5308b41138c909f4f310c787817702ea05840228cbf190602fc037822d1f4e027c44fc66f0e7619ec44f4fa782ee02c405785f70bea3e9466b8d2b19960f4c2c78cf09f4b02c405785f507960f3c6658cf11f4714942c94fa1816202a47cfc5f71eb13bfe1ea858f1dfd3e461188c889edb0b841284ccf8a4a3e3463281cd199d3c3e0bb8c351eda05d46158c43184608b405f8161008a01bc04f86710e621b2c337873b0db619ac3a586591f223c3c61d8629057e0b847c98c269e1f02c405780450bea164c2928f8d0a1e30b461c83611e1d3e460bb8c351eda05d46158c43184608b405f8161008a01bc04f86710e621b2c7c88c2705c2073c15f8c390c523e3461d4f9182ee30d47b681751856310c611822d017e0584022806f013e19c439886cb016202bc2fa8f931f213e7626783f49f27058405180af0c520afc7c7c2df04bd3e3605880af0bea146c2c94ef7808a198433f8ef69f130f5477f4f83808a047c08a489f82c202a402285f70bf2047c44f810e9e37027c78d81889ef7028c057825e9ef30b7c0f982569edb17dc1e683d1185e34ac6164f65879a027a793c0771e4d3d7662a829319113d460ca821e8dc31b3c3704f3980e617e410581ec9e2706540d94ea38cda027a628c09f07ea3a8c3354c4380ee21a260ec28105e5305632e866897ff037c0874bb18526077251dc23705b926962e18f8c85c70ae417148ab846607c2434c5f91f3918be08e804b0c5e3dec097462f823a01d42fb85f90c5e049408f8f7917f91dde7b685928c5f0474434817702ea0584058862f05be17dc2fa88cf116a1ddc6158c35094618a445f8f9318751dde2fc811d00ea17dc3bb889f81b2053a3bbc0bf0bee22d43bb85f910f217d44678045023a01d408786770cfa1d2c398868f0ce20624251814f197e008c07282bb074a305404f8cd702b20e0c1e18bf3113e0eec66f48699e0e0472368c7610d7b1d4c35e469d9e961a42317c91d0d3a28ec443862f05c6072445588688c5f17dc45a85f910f217d446786070bd6180c36886d30ea61b5435e87650532167431784a10946136445f469d809630ca08ec6090c061a744d2811d1762310c1408c4505e6307408f8a3a823b269434e811d17fe1824301803300be02947b288cd02fa2a5c04382f2934b247408e8bff0d3a31044d28bb10392073c61e8c53007e064c627c509037126960958c428d3b04745ff86070bee16e42fa86030b6e1a7401980d100c6017c0958285134a0b247c48c51087a0d241b98f8a8d3b2ec434e8f830d3a16e460e8285050e047c4664a3b8bea17e47cf469d8d3a26962fa85f90b6e08dc7c782dc8d3b31142d68c4f0c0e17d430185f901aa312c26f84d114762dd415c8a888b5b08d412f411d9ebe16b462080f1188604741438bdd042630f40668073023226946228235183a3ce412b80471eba30fc60081f30cfa08b40c687310d3926961408c428d3b1a740ef45ad8c0e03c408e8c43050e16b42db8435134a0b841408c44934b269407e8a72842701cc06682131e25194e32986ec915717ac2fa85f9119e21e444382b91ea10476455811c9f3f233c43c82b9110d22ae07886070b5a16dc21a88aa823b21a460e811d189d3e760cd823b03e122ae07a80fd11553e6e26383e508793e662ee8f978c021cfc3a987508d2f1cd434b4f958b6e10e2619cc33024204a45d74c339866047c5e54f938c12181c2fa860305e6136c11c8f749f23163c61d45df8b86103c22684810bbd195632a86f49f1f05e421d4f8d8ba217727c5c4df098d1bfe3a986fe9f1316dc250843a8e831d0c3a046738ce6027a378c7530de13e1e2e4826504ed3e161d28cb89f070b9c6214f8184ca09d27bfc3b319713df665c83cf19893dee03a85f70bf23de6072814e9eef17d41228f7587ba163a3aec75f0eba3b9a7b9cc3f0ab231227b8c2471ee2021a77cc0a31df13a6e74d8bb09ee309142fa858b0b6e14942208f6f8bea0fa42c74f6580663d927b6c52508813d0e0658f429ed709147b4c5f50b1d3d9e0c981b29e03028c0548f0097bb3d9c5ec815317b93d9e0ac815517fd3d462e48f509ecb)) (q (ReplayFast.packedGroup 6 0x1d3434c86e5027e08d47818cdf1f1a333c28781c70316078c2bd82c09f1b01e42fb82f907460e9c1f84869981a2e8c03c886919053dce2fb8d2b19960d6c7488cde974702fc5d14f3984663ce25d1cc0d19ae2e8c7aeccb1197d2e8e61a8c0d19e20f3c036804502da08c404f866d0e9a1a0c34c86e318862e8c6414f4783ee300c7804f19996e0b741738caa9e0701e41eb80d50169331665a8cc4981b17dc6068d2b1f293c06015807e981b30d422e8cdd1f1205bc0368045188631f411780bf18193bfe053825e981b027c337873b0cf63032656c28119593bf606083cb1f0932961e1804505f63292667c045194b0d6c19f4c0d97fe3032634c09f0cde1cec36d833f18cb143c2c54c35848630d233ec67d013d315e37283f0986b17d42c78c218b6e0f9c2204c0f83ee3eba5f5c3dd1ed12f6e122858e913f310c63e477787ba1a162fa823f0b1d19f6337865d00a50fbe5f98c8d19bd04fe05f867d016202bc2fb83ef027e311c6958fa31ee50ece1498144827f227c6108179027e0fbc33e8c431802058405880450bee30d43bb83b31a562f6c7be80df05260514342873b1f650ece6688f3d079205541d94777986a227c05780b107de30840bc8213027e329433e8c431802058405180450bee027c335866d0e961d3432c86830d321b8c6078beb1a56315c06f8145052632e43bb811f072e00140284c57985630bc1c7839697d732dc1498bea986b227c05780b107de30840bc82131886302c7814c219886308444f80af01620fbc1098cb5045e3d02610c89f07de3bf433e817b050232d433e8c4318020584022809f0cda1d34371813f0bee306c6108d2b18ae003406f8397185d30861f78caa9837310c63a4c0f998a306c14981f3028a002c0ee4ba3890a0a4c2f585f50bf2156422e845f071e293c0f081e307262e8c3128fb6981b30d422e8c2e97b730ec1e78c2e8707310c63c8fa31815084e109822d045e32dc7d18cc48427310c63b8c791f463e4209fcbdb113e310c1f78c0b013a04fc0a08ca50cfa30040b080b102a605541c183c9079e0ecc6178c0f17de084c7808c6903e606340ee869b0e7619ec7e0438382aa05042fc8c6117f60f0c1c6838319ca0eec50e4c0b9eae0f3c6444bdb981605e46218ccf17b62ff67c88f8e97b719f46218c0102c2011404f866d0cde1d3439d86990cf604fc0a08ca50cfa310c600816102a605547e08bfd17b6084c6104beb82a605546068beb04263c0477f8c649e0719f46218c0102c2011404f866f0e7619ec7de4ccf87de329433e8c431802058405880af0bea164c7d18c2d18f232dc0aa822d17d6084c6678f0318c9302e1f7867d188630040b0804518163bf40bd8f47196a08bc04f866f0e7619ec78c8bff18693c6662183ef181619f40bd8f47196a08bc77e8c0102c217dc22e8f5d1a563c646174f5d87de19f46218c0102c230b478cc11f1e313d1e33e817b05020fbc05880af1f4632aa77ec0b1015e17dc7b48f8919963e947ae4c618bee3bf2611c5f7196e32fc695845d1971302e7ab845d19050fbe61183ef113e310c2fb85f91e8e302c5198fb502f231dc6628fa10ab232e2605c89f027e302c0bc8f8d18c13e3e63b822f19893e36621867d016202a42fb817b196a08bc641845d1eb231f27a3c13d181605e47da4c6198160a047c68c578cfa310c6008161008a027c337873b0cf63f046144c0b87de3e3444f8ca50cfa310c6008161008a31dc662822f02a6055404f8c0b17ce19b41098f010e9a31840f9864b0d323d1a256c62909590fbe1f78c23913e02c405485f71eb23dca601c3a707410fbe33e8c4318023e340b08045113e3e4404f866d0e9a1a6434180a30152308c1f78bdd18060a4c0a2800b03ba07cc01e80829807054c60143ef984619f46218c011f1a0584022889f1f22027c336874d0d321a0c1f78293028a002c0ee81f31f850fbe7dd867d188630047c68161008a227c7c8809f0cd61d2c3728659194a028c0548c7f06b605545f082130072021462b83a7005a0fbc0bf80509847310c33e8c01113e3e447c68161008a027c0a08ca50ce21cc43658f8e9843308c5ed8c211e023bfe0c68efe9f83011408f81109f1f310c7c88161014602bc7c74fbb8cfa310c6008f8d02c2011444f8f91013e19bc39d867b1f82227c7dd8f73052619f46218c011f1a05840228f91013e19c439886cb194a028c0578c431f223e3e7c782bc9f8b028c057825a9f8719f46218c011f1a0584022889f1f22027c33887310d96329405180af04ae0b7c15e4f7983ba3de415e4f73988619f4317c62f18ab3dcc62a43978ab20e5a7e0c67d188630fc0b08fbf808a3ef65ff8c229f2308b47c84fbb816202a42fb83b107413ee62508fb586763e527c6c89f067619f41e983c51e7a31546728c8d02aa2fea798c4cf18a132c61408cb0994b19f40b080b1015e01142fa8f3118823ed46488179010e309c65085931f1a3e8c08f80df0a1e329464a836107a2044476183429f6b3cc405880af0bea3ed4486858f19513ede0c8818f0ae216aa7d1c5f51f450e3e1168293001a003c0a2838f03c53ed633e8c4318023cc4639822d02c2011404f866f0e7619ec33e8f31188205840228bff184d3e160e783610c9301143244f7f813e19c439886cb05793d567aa8c229ebb34ac66b4f479886) (ReplayFast.packedGroup 6 0x63c65c43b38cde1cec36d866d0e9a1a0c088806d008a063c19e8c65001a0eca255c6710e621c2425081110dae18a426784aa8d970784312430189420aec79841e198860784140867706020ea42568cb48c472ffc61644ad80da011463a822f013e19bc39d867b17fe30a21d4c3e719550c060f0867700da01141ad82ff196a3ee465883e1060208bc04f866f0e761b6c33d83a887570bec1cb43a9867a003417d8117185d0c061408c1a85ff16dc19d83e90881078636581e102da05bc1f28cb683c31b2c62181e117fa044403680450bee17ac2fa85f9013e19b43a686e3095a2e7463b8cb7198a34ac1f28cb9197e0a562ac889f14662d841ca82ff06020a5431183a9075616aa256cc4303c22ff40368045013e19c439887090d9604442fb85f90eda12b46158293146930ae64183e518f11b2e365816d02d630aa365cc4303c22ff4088806d008a027c7dc866d0e9a1b8c3658cbf198a0f8465c82fb113d1b2e62181e117fa01b4022809f0ce21cc4365866d0e9a1a643418fb9014e08d40888c81052605140058f789903310c64183e118cb19bc39d86db1886320463e41e19886044403680450bee17ac2fa85f907d20f8c1f3816f03c232dc5cf8c791996331c149822d146628e404f85570ab6189c336874d0d061a643718145071e327c1c8416f82da05bc65f42bb87d6181c30184cf09b60aea0f0c3e307d20fac621811100da0114303860309b6078404f82bb099e32fc1168c82857717dc2fa85f9145e2d545a781d9057631da0f0c2350bea3194337873b0db619b43a68683194a333c0f08cb899ab163c6624cbd8bee01dc7858814995b17dc79e8e911991327e24880e301c216aa637c6d918671d343714c0d80ee08cc05a43a180f20e825fdc3a90b55227e1cb839118ee0eb479c8be68edb19b43a686990d0605b40368c6117460e3c336874d0dc60f0405380ad022201b46308391074e0eb45fd803d01091b5e1f586030c0e136c08885f70bf233c45d182c1899e3eaa0f0c16d022201b400682fb028a0a4c44f4111817e0b043b6811104823dbc04341118eda310c34781e1022217dc65b8c911a562e847d68f7d0dad1db62fb82c10bea04fc0f084c7009617e460682811d3e03546198135071a05043b64c0d83c21a3c11a8f69031e04447be8c0c98773dac6624c0d84261b5e088806d008a30ac65e80df02d6048c78b469b813e19ac337874b0e76196436d8051000a0cf2347c33b1ddd19de09c8f5e83c7143c0f145138bee0e9603c83a483c70d0c36b874b0dca0fd20f0c11105820f941f481e1196e078c043445b923624742bd892083c704fc2fa80b30bf2044416083e51e32078608882c107d20f6c0f08cbb010e04fc2fa80b30bf2044416083db03c232ec16e82e7195d078608882c107d233141f083c1094201b402285eb0bea17e41ad8677045e07840438cb9173a116c2ac8a4b1726050c04f866b0cde1d2c39d86e50db60fc465283ab0a26195a0f0c11105820f840f08cad197107860a0811105820fa46628677045e0d6c1e080a7016601b402282fb0ab207840e3818b03c63c8434d41e18a1e329436c825b0e9a07cc34c81e08cef04446218f4118ed044605f811088bf0f6c1f28cc8871b08d405a41118bee0b047ac8110831f01e47cf411182da0b0409f80450bee17d40c783c1098e132422f838d198e30bc66a80df0246044433b874b0d1e06240aa82e117de3264039823519dd2e861218fa2871b31bc0c782930bf20e345254b9b85c2281a22fc33b07960f1479e8cd305fb090c5f5418f98de08b40b6806d008a027c336866f0e9a1cec34186990dc619ec17e818f185e037c088812319a90bf617e8c6f045a01b40b68045013e19bc39d867b0582117c5cc87778bea1dda5ccc0451876037c088812319d9189611a8f6888bf0f941f48cd085fb31bc116806d02da011404f866f0e761b6c336874d0dc61a643418293058212842f58c0d031e2e8422f82fd0679117e1af8cd485fb1a64036800f05fa078c24285531d150e4e05381918166096a0c7c293045a05b403685eb0bea17e422f845b071e15641c981e30f96078452783a70ae206340c8818f03e6189403e85ab17322e6c01d808a981b0b042fa8c0d10d23372606cc6f045a01b40b68045013e19bc39d86db0cda1d3434c8683071e327c1218c0c993f31bc116806d02da011404f866f0e761b6c336874d0d321a0c160838f193e3dca606cc0d06793dce02285f51ee60cf41a2835f0a1e164c6764f7387b60fa46724c9f808a327a7acc0791eb13d7603c85f71eb30f847ac4c6f8582294c6378f5d18170f4c6218c0a9ebb31bc118816d00da011404f866f0e7619ec6218fbc9903310c17d8045067a0d7c6404c9f86b60cf2613c045193e309c091811499df181c2fb85f50c060f9426380b501aa137a637c2c114a62e8a606c35f19d92e8e6218c8894a717d4434c3e90eef090c2c743ef87960f1463e877719a50b0661a8c0d174621a47ae83ef00da05b414982c087df02e406183ee858333c41178f730bee34ac66583d30582328463785f50bf2294c2bd8a4a98df011404f866f0e761b6c336874d0d32192419f8f850392003c6778c6f03ba064c284804303e606da160c5f71a563dcc6788ccb07a608bc022809f0cd61d2c337873b0db619c439886cb0cda))) (q (q (ReplayFast.packedGroup 6 0x1f0a2f5c035050e34ba2c9c0771d0d156e01b8e92895b00d403142138bf22edc1498212895717dc2fc8a03140e11742ac8cf088bf0a4c50443f180ee182430285f91e5207b21f7c00b0bf22f545db855905262e6a1d9c00b0c0e17dc2fa86030bf22eec65080cb08ba02d41ee84db193a133c53d8a2f05722d520b5c6090c0a17e410f845f05260ecc0b5845d181e2fca0b5c5f70bf205aa1d9c15517c90ea600585f70bf22edc5dd8e9b052605aa1cbc397193a337c0628f64872f0f0c063809e872b180c30384db0bee31cc6418c7f05c211742678a7a8707002c5ea8e9b179a227c5db8f3902aa2ea20f0c45d113e078217fc37500c50bf606a83d901690b0606a83db01690a560058bbf0676308c14a837300c600cc0188bdc852b32fc30385f70c06136c65d84cf169d078667886070c06136c0f08ce4823b315408e42138ab2292a0f0c5f70bf20b020eec0c71975063e00580c7179104fe22e84cf0951003e022800f013d038e1e083cb174232da005c5f7001634ac777400f808a3c52005c00f1886038c005400f801e1dda088cfa91f5a31ca005c00b0c5d038e09f8f0681c33c9432c40dd87ba1892043c04500e219d4652400b817e002a007c3e91841002e0c7800b01c6021a005c00b031e044430485f70c0617e400780e301ba038414982f302d70b8450140e18016038c07085f71efa331469583d31959038e00583c10eed003e005800f18162e8a06ec90d1951003e005800f01ba3d5c1e68a53190503761e883ef1eba320a007c3c10d09002e0c7800b010e17d4005824501c2038c00782271eea01b461880df02d63d32007c0e100163ddc6218c7e8017038c070818f022201b402285f702c6310c7d6809f0cda1d3434c86e3001603740f081dd1976331465b8d2b197232f42ac8397072a003c1d381df03e607dc5f380cf0111078606e800b01c2058c036804501c6063c6218fad013e19b43a686e30cd61d2c33281110bee078465d8cc5075632e403c8c8d07ae3d1c5f341e1876603720eec29307050376621816301c6063c7d68c4300da3d52005c0e102c601b402280e3031e310c7d6809f0cda1d3434c86830bea090c0f0800b19760f742c98ba10a1e146c65b8f851985002e12180e1022201b42fb85f905261f040a2800b01ba07740f981f703ea2fac6088bf118da1ddc01f80a7010507861218c430bea31fc1ee85931742143c28d8c791f0a321a071c18f01c6021c07182b701c2063c64e857907ba30ea071c18f00da0114648816d01c632a4118809f0cde1cec33d8c9102da309a071c18f01c20bf464e40e18426063c070808701c20784088806d008a17dc2fc8c4317fa038c0b6809f0cde1cec33d8a3505263efa071c5f7198a32dc63b8d2b095503860f080e10eee0a041d440e183c2063c088806d008a17dc2f585f50bf20a5462187771f5a0fa41f183e702de2e7c6638ccb196e31e404f82930cda28cc51c874d0aae156c31386830d321b8c1c781450722038c0708bfa852b063c64a81e387ce2e820f0c18f05fe021c17f829506b6044409f80450bee17d41f8816d02de331426381e10992078a1f8c2ff18862ff4088829506b601b402285f7013e19ac336874b0e9a1b9437184ad198a31dc1d5881b07e2300c65c44ad85fe310c5fe806d008a027c335874b0dca044414a835b027e12b41d9c293076512b62fb85f519122d941fa86290992131c64142ff8eee0a560c781110bee310c17f8087052a05b40b78cc518ee0f84255ccb90ab22d7214ac111031e310c17f808717fa0d6c03680450bee17d404f866f0e761b6c14a83b3052633145b28b5d0af60d0a1d9c111070717dc2fc8a34852b17dc2fa8c7719122d945ae86290af6320c65283e118f907862fb85f516ca2d742bd8b5a831f044409f85f70bea310c11a81e10782084c14a83831ed20ecc66283cf031e035405a881f0afa20521d9cf89022204fc2fb85f909560a4c65687c119dd0a5610983c1046a0cec1e5818f1e06189479e418f831e334a109c3c1078a0f241e18c611742063c66341e18cee078411a8c43022201b409f80450bee1a3c10983b31ed232d4256822f013e19bc39d867b052a035478180b500e620542ac815517dd12b609f8c7f01aa02d4039845f82aa2f821d9c06d008a12b43b6822f013e19bc39d867b052a0f643114295808a2ffc61842138d1e078411a8c43022201b409f804507663da4109809f0cde1cec33d86d70d960a5422f46d79976331406a8f030dae02d214ac5f70bf20a4c44f87c10529117e2fb85f5191231dc63f862901aa207c05a43b388be0ecc256876d1732227c2554b9999760f6465b489f8bee17d42fc82930c5228e23b6c3b319ca0f6466844ad98fe0f6463c43b387ba0f9c6644295816a035467241e18cee0a542fa823505020adc0f08c43095a335214ac1e1046a0444036813f008a17dc1d98213013e19bc39d867b052a1ddc3658cc5197e32dc6958cef0daf32f465c46cb846a310c088813f0bee17e42558b99031e3efc1498a330f8215646778cc6895717dc2fc8ccb190633c469582931e1e335a14ac06d008a078411a83b30426027c336874d0dc6310c08885f70bd617d42fc86cb09562e7463b8cc5196e34ac14a8cb887670784621811100da01141ad862517fa027c336874d0dc60ecc63b8cc50756) (ReplayFast.packedGroup 6 0x11ca26ec46f0ced135e26e860f09ad2f2e0688bc9806e3a925e3c419092612bc2394bc38292053407684728d5307d43544bbf84b602cc2024bbd8a3e17025ddc4f30b810c36187830d0b812ede1848330976b0f641a94bb181aa097a5d7c36d06a50ba6174861e975b18f425b86369753034444fc033113d2e8e7a58114974311fc3264b9f893a187a5cec23702f20b025cdc30906692e66132829694a7034c7564a07893a10d2486c02506651a7634e8f5291ab1b5462b48ab848a164244fc12b00bd06ee0cc81ba843b0f9c74b4219843a186c10c44fd9d6a13f240fc0e90b811f0e18183348d53089c0c686a903bd0c261848777860e17023b6c04f1e221a623afc63b1d551d6e31e84b70c651d6602787578cb23cec7a9475589061b2a3a9c11f0d31195e2f686568ea301c477e40878796021a3a6c30b1d7d1d2e0378bb08e870f1c7ce473b84523db21d5c07107550f361e68c088e7317b47a747358bda39da399c5291a51043e0b2810e8e6305947e04729878a333a391c06b1e011c8601f81b28e3717b477a471986ca34b2029c04500a5013e022804e80ab011402a4051808a014202bc04500ad158e2f785628ac317bc2b0455f8bde157a2aec5ef0ab911a62f8846888cb17c423244618be2118227dc5c509f513f62e284fc80ff01ac03f41df80de077a0a2c06d02890d060248340867f012419f433d80920cf21a2c04906890d0e0248342822f011c08b4113808e044a08ac04702290e46038839084f3172413c42778b9209da13dc5c904f510ae2e3842a885f171c217442d8b8e10b2214c5c7085109d62e482748bbb170c2ee462b8bda18aa14bc5f3052d119e2f8846688c717c423147138be239e214ec5f305390a6e2f9829a853317cc14c45e18b861782213c5c7084d18b62f6862c89ff171427f44f78b8a13da27cc5c509f11c463a187388e1f1d0c38c46cb8ea61b2a34fc7530d3d1a263a9868880231cec00846d58e963ec2369c6d50da51b1636a86c48d731b5435c46a58daa1a92346c6d50d191c2e38987108e0b1c4c38246f58e261bd2345c7130d151c2639a87288df71cd439046ed8e6a1c6a371c75f0e451b3e36786fa8db71b3c37646d78e161cca349c7310d25192e3a6864a8c031d6c30046cd8eb21802365c7510c011a8e3ab86008c9b1d5430040118c9a0042325c64b002105b6149816d045a0af234cc0df008e3cca347c0cb1e111a162e48f808d0701dc767467b80ee1c3a1cec0790739022e039808a8a1b1734286439f80f20e7a1d1c079074507c603b81f083d301dc0f441eb80ee07aa0f6c07703d907be03b81ee8c7317d431c42a78bf20a9a319c5f50c6518de2fa86368bcb172c2f244358b9e10d223ac5f708e911de2fb847688f317dc23c44738bee11ca042c0730109020e0398082811301cc04445e98b9617a2156c5f905590aa62fc82a8854b17e4152467780ea39c20a5c0750295052603a8148829f01d40a7447b8bee11ea0b5c07702d5002e0058bc28ce300d4753466f80162f52336c00b179519ae0058bc88ccb002c5e3462f80162eea313c00b176d18960058bb48c47002c5d745eb80162eb2255c00b17a1117e31e861e87df15cc30f43b38e6a1a8a1d4c57704350e5e0aa81531a910e56263841908f10e3e77b82f58e161b32176c2f50c220bb21c1c0351a5d03762db80dd1e0d027e04f838302ee3bea1c1cf07013d043e06d811b021d0c06068805f046a078a15dc2210427033412f41e3850e097a0b7c023066d05ae2fc88aa823b002c5de40e386e610f206ec1770875027e62180e3189204740f18c4707960bec06e8c43180231140b381e3188e012461f822d1882031404f866f0e761b6c17086030c120bcc121816b03263cd40e3416b9882090c6218c3f0c12181461e821b03ea23547b081cb0a36314a06ec0e31892310c08e81e3188e0bec1e58243188a30fc1168c0101ba04446258c5306b201242fa8167018e31a209fc23504b5044611a85f50a36162a071c16b1972310c63b8c0102de038c66285590bee17e4525814116b9038e2fa82431eea038c0b18c91018a310c08881e3196e012404f86710e621c2465d877707d204fc65f416b8c0618240b782f3188617e40b58c9918fa0b8422f416b82de180c30482f304263a540b541e1832606e20eec3c3079e33920b5c16f0c0618241798213188605ac01b81dd03c2018c1b78eee83c3181c2fb85f50c06028c0538f8a83bb0e540f0829319420b84255416b8bea090c7ba81e3048605bc301860905e6084c0b68c43022230042fa8777015a029c05883e902d60e5431183b300620e5c336866f0e9a1cec34186990db60e3c2c58c4303c6188c0b6850f03ba0d5403141dd83ba0cfc6658cc908ba032418042139886002c5dd83a914a60fba0b7c16f00160aec5df416f82de002c15d8bc682df05bc10982bb81a208d42f54295869a10f2109c00b17aa002c621821282df05bc11a8f6e83bb0f2c1e18cc882df310c600800b0b6e05bc1c18bbf197231dc65f80d108ba07746628559052a10e20eeccbf079a310c06e81e31976077465b82bb099e0124254c09f0ce21cc438484a8870708d461a838301a217ae12f80d1046a310c30486030c0a0bc42f586250442096a312c0d1050e3c22311c6030c0e136c2fc804918f2332c6648293099e)) (q (ReplayFast.packedGroup 6 0x16262c480b30b153ec60cf8235038d314611480c918a13ebe2b684f69e6b174c2718f350bb93eb6240840f084d3ea6240840f1f513eae238814a9f4305947d0469d82ca1a727d4c6f1084d3e960ac81531ac53e8e32084de9f43031464a442b83f601fa175c6f108550ba617582e89f3f16ec2204f9d8d7209ea7cac5dd1dca09da7c8c64509b139ae1af835b06c239aa7c7c75d13493e360908165031139e62408e789f17167413b4e5f9cbe0d941b38e629cbf397c1b48e609f1335340aa8d9e9f0b1b747868ec10c9e001c7a94f8189ca159c27c4f7f89d214327bec5bb08793de6358827a9eef12746244f73823e36427b7c5d10c5519d633a83449edb0ae47734f6b85f60e427b4c6b104e93d960d586849deb3bd42f04cf799ee33f667a815519f933de0ac815319ed13fe2b784fe9ec315d47634f5f8aea187a7abcea504e93d56208843c9e7f106421e4d078236341a6c7c11f024a363a65fce831f0d0af60b382bc97a33c4408a4a4983e207ac40bc26b0d7f0ac415344d59d720d4a1ccc3e706a50e2628e8cb8852f11bc0a841d9892e0e645e8413d8196018a008c5d30b8618f45d6875b096e091400881d91e06076c52487cf1452161416d80b5149604f45098449052e04ec50f42978b36165c246856919a5076e16a8bac83b311f424d849305aa15e450f8a351e7e292a09ec40109a900465d6875b00220b6c7808f4f048a0adc25b859d0b362d7441b814105321afc3798f5d09322cfc213844909ae100456a413b87fe136a008cf011e9e2eb43ad82450af20adc25b85d30b3a166c2cb85990b860b6c7ae849909363d547af8585197e205c40d881915e602d42b480b70c021d3c36686c50dc61bd414b82990aba076c0ec813b027a0e241c2864f002203ec2164cbf893616742cb8cbf1eae187430c82911e7e05043fd8299016a1b1430085671606135c06780d5043e088c0d781f09ebf2d6c79f8b0a9ebb12dc7acc63d09b13d5e4b68f3f12ad3d5658f8f3f15cd3d3e7818f411e0310647804f4787c60c441cf4f41890a123c58f4f3f8b2e16641c585690d461c242ae47038e121c0a63fc2af18fd3cf679e80f501fa22a279ec86701ee273279cc1c7003a02d279ac73f0e2e13da799c5f9055e187a794c4110b813b163228ec49e4300cc0324f1989ca13da743c59b0b3a3a1a78bc2cb1ce13c562e885da9e1f0c54192802682df00540b74f0b807a022a359c5c90d653c2632185e49e0f38746be81f71c5913fe0d484fe8b57138c2e285aa9e071044780c4b708753bf61fe84de9df71bd421347f78ae21fda77ac73f0d623e1a34ec69d03113b3e13b86b90e923b6a3c8c5690f213afe24884850fe13ab60398077043e08642ba8d2c9d4b1bb435a482d8f1614e441646b38d661a1274fc77110353a6e35886849d27139427c4d619ac205546b0807300ee054c69f4c2f890e170c22286cd0c9a1bd461747f78ad61fda73cc40f08511dc603c8075092a39e23b4ce930ed203f43b84e9381ee03d43cf4e8b87161582743c42904ee3a0e35c86f69cf3104c23c4e778056013a738c63f0c6d366612f82189b2b1a8c37684f69ac301cc03b80751ab605646ca4d5d843e02ac050825e9a5f13a42e04d2d802600740dc4d299842157a678c07900ea106425f847a99df17cc65f4ccf905a159c41b4ccb80e601d46658cce99a31ae46684ced84ca3aca672c4a308c5337e03c807519bb106423c46558caa10a266bc15902a6358266ac0ab0142096a61acc350c99334e636842699a31d242ee4ccf9b3205646ae4ccb82a605546a24cc98476066c0e34cc7846a32e2661c411087610f41f28bae997f15ac0eb874f0d760a5a0d0c1a10346170265ec5c103463b2265dc06f044e19ca65cc193038d32de06a8406975f0c0c5d74cb58baa18b20f4c233040e06540f44cb18a6e2b42656c5310a562b2a3aec75d0e7932ae74185dc97bb2f7419e4ca99a9a048c69c4ca187ce18ca5f3cbe70685327e2ac86a8993b3a446a44c9981b6037c69d4c95808e3c5a627c043189d32460218026991b18f43194c8989de1702040c255056615dc040821e990f0f4c288833e990702cc05381c7002e018a639c3df18e532060b28f3f022909862af82b703aa0a9212cc261014a096263fc2c304d60a9263ec9f918f3239429c89ea98ef138c27c410d81ca0522083c10d002a041a63ac5450bc90a36321828d1d5531ce185835286731c3c393432f865e006419c4c6d8dea1b32634c495082610d2632c56717fd3186378871709ee16942134c5785720a6a62ac6a30e121582629c5bb0a1a010c183833098971264624c4110869311e35f8c459da63e1a620c2b7054d30f627680269877128c2324c358de610a2618c5d11db50fbe24b85cd07dd30be3a084290b363b6a616c4ed09d6009a615c41308e530a620c8474984f0ac430f4bfd89022ff2611c0fd02bd308638486a298371aec3434c118c02165c76d4c0f8e9e099435d829c98173e5c2ed4c0984ca0a725ffc07100de2ffa601cf971db5300638087411db52ffe272856097fb103c2334bfb802a06ca5f9c49708f12fc601e808497df00fc0dc4beb839e0bec1b0833f17cf038402943cd808e0f347618116857b08a417082bc97cb17340dc4be184520b847bf4bdd81c201425eac03101092f4625e8bcd8832) (ReplayFast.packedGroup 6 0x15ac4b050e98be217bc58e4fdf922614f45614ac59f5a276a52bc44708962b124f2cb2d089e2ada4daca5714dd26be5a9840f165526b64d689b513ca110c4e949ad935e3f7c22789ac935f26bc22489ca94af113c52b48979186225c22188ae93b317c42f789d8a1cf239429e89b2a1cb14cc4f850e38b863f824e0c57113814386244847f1375437e15382a900ee436a86ec411208d436e1388273004d3b5615480771da93ace2e48eb2a1b30adc31b4b5f8be217bc5af4c118e92304286bc23303d53b5631f82c51daa0aa486ac23f0c691a0e15286830b81434e16a8284a1a3174476750cf8b9a17e413884ed0b812c4e58985690ad6256a589c9870ae22c4a866cb930ad6262a587cb0f0ad215ac4ab426189ce15ec1308cb4a1972d742b5896c96232e442b58988930b26142b4856b12b126164c285711621432629f85e8a18f069c13a50c58ad625ca861c19903654306274909a96c317b42f88b60a17f09ac16a82a6a17b09ac16a82a4a17719ec63f4b0f961e15c44c150b9860a0e8a85bcb810ade260a7fecffd0b2e168c76750b5934a42ce742873f0b4e3da2858c59d1ead42be0788c4898ef3a9463b509b8bf2426a821c1a7208542b60d681ab11b113c627885c0a15706b40d588dea153122c2428b52937b26f424189d6a14f19ec15250a59d920a9c11e81eaa147122c24289d69ffb170c7fe50a18b86300a84fc3ed09a542762b589689817170c60550438ba2410a84dc26b1e514156634830500820cca7fed0550c9a16747fe50999db606947bc509783ce0882586c5d10ba62c3284ac1a71221424e248848b15fd423e245908ea12303c4634508f89222be2846c48b09222c02845c48b092226f2844c491137d310677381391881421e591848315d542162b4856715c52c66242848b16313c6613582ac9957159c6558f189df715bc365471d9df61c7275aceb51e3130be07e8c2e95ef1ae4842462b8902123457b45d58af6175431550858b3a09d2841c0f9203d420607b886ea0ff11144f04c3d8a1a0cac61e507d8bda174482a4cd38b8e334a7d0c0db1f4110e61a68438a0f714dc7eb50798c6615e42ae505f8ba6417a83bc44520a93e767ce8600a0eb1a8c384907389ce15ec2ae49258ad615a44925071855e09ac16182a6a0df3a04101506d888a41ae07e901ea0d3123c245849115c1419e2488ae8a0cb111480fce87203d418e20c8440a0c315a42b38af89dcb3b942ed4da19b4205546a9505f8a56177282ec6b70d721bd430085a10859416e2b68f34a0b30b5431b505781fa3f967f2842ca0ab17246014c898bf209ac644505386160f7c1cf5051806e0dfa827c5670d95413616982a4a09717bc272856720933ad427c4ff18f623fc44154c278bf2309a823c5f50b81245629e8531122941160c2817d1179410e7bc8eda8e37405438d504181fe03ba81fc0e5020540f62e185c513d940ee31d8636a07308cc0f8503781a6018a81ac5cb0c82187a819c41b004d40c607c85dea05f0b5431c502d8c7e18ca815c0fd204d40a62f98ced8b9233b2813cf871dca26920d1c1a3032a1432812c41d004d408e22284491581408622284491585407e76d8fe78e7e1ac43788fe6885316a42144e71858a39c27fcc5ed1ff13e2e365864d0e7e3b4c7c585dc98db31b4216501d85a60a1280dc57b15a140662bd8b6ea02f15ec59d50158af627c27bccf790e7d1cce20e85c08e331ccc38c5013883a1102808c5bb01dd403e20e80ee98031744600500d8ace2a12805c0f70bbd402600c81b8a00f302476e8684a00b1d7476d500389ce15ec2b150018d7209da7ffc0fd16893ff676982769ff7170c2e389d29ff31b2c39f89a49903011c6404ff78bda1b2c39f8f14959b110c2228acc9feb1cfc2ed4ff382fe221262ac5c518a93fc62e48c549fdf066c11d81f09fdb061454d4feb8ace2da262ac5ef0ace31527f4c9f10af627ea7f3c4291fcb16a413b4c0f8be6303a62ac4e518a93f8e2f685d118053f867cb85e09fbf110c22289b493ef17b42f789f69fbb27ac7edc56713e92fae1e58bea9e6b14ac79a4fd9883210ea215c0c904a10f360b983cc810f030c043402f805e10aa7ebc5671e313ca62e78f28996314ac6584c3b88fe30ea3a5c22d0e951d0e06387428e77031439d43ab87960eaa39ac5c30e693ece0bb8fb29f5705dc7d5413f81a204fa621c0cf0109043e023810e85ff034417f472381721c8a61fc06d00de310c61f4fcb8c7e3f2a14bc177052d3f5631d85e48f231904755413d8ae21e42018c031027913760bb84dc9fa718ec31a408b8076022a7e8c305073d3086036806f18112ffe41a87b10b922ffc2f785650f261a8c035806f0766080c0d3878897ff17bc2b28575105630845ff4fcf835a080a7e6c53f0bc93f2e16586349f9314bc0d4856f18ed2f76010801503711a6e34d800100122f727e3c0210bf20ab40cf841902953d9e01a8f669f87106425f84389f8312fc6144fbf8c7a18da7decfbd170215b45874fbd8ad2159c5814e6b893210d272fc485114932b627485268e6732b43994d3381a2097a38cccad1a621c646994cad9cd6397a564cacd195a2b2214bc0ed052d2f560658bd49f77104c23a4fb982ee04327dbc5c106123ed62788026873314641cc467b833619ea7d9c3e108e2131a2c5c0190205)))) (q (q (q (ReplayFast.packedGroup 6 0x443e2c4910f0b1947362e3848f0d95472629591c9123d239e48c88e7035a237a8e5c1a7035227b2295d1cb122e14ac48d51cb8a6614e45be51c9970a14bc5c651c78a762e128dac02d236947160e78056a387067c0e351c1803e0cca8dfc35f06c236f28dec19b0a36071a8ddc459029546e62eb854e9a0b3414685811f1b8546de2748e98a36b072402751b385f60f2c19f51b180560142682c129024234128d7c0a3016210128d6c3d71fa146ae32291a98932137a8d1c0152345469e0bb8148a34b3b7414c4f0580de01b46ad442b84563c1421551a380460cca8d0ce9509bd467e274853f0a19467606885ac918b03541b98062911b2314547817f111923160c2817d11893a8611c8eff1d41466e24984b308e942ce24a8fc0a16342cc2cc90b0a16742cc2ee501f81fa25d6247901e862316ec23a8479062243f242ad19b10aa1114429444792c625d4223885aa337114c226895ca3330b241765197883a10f28cac5c309223fe27f0c5c309223f828c9c0431ee5464632085e49db33b64231518f923a46362b488fe8cfb011433e518b8a3a2eba8c4c077047602d28c3c3cb05f60cf27ddc4951f75461615b895ea30703040295181890e4192868c26521a13b7e76f8f86a2ff099414c517d8d7a0a6232ac6550bb5445e2928aac885708ac2154b198ace445a05ec48f163100be05e802e9853124c614515f8aea457a51cc5ed1471456e2f6915aa07b172481e517b8c823d5a8bccd2b013d3e4e1188f929f8f09c47e34be182ce2f827c2c0471f093bee2e28efaa2ef095412980b4a2eb120c3265173896e135a122c633048a18da8b8c0f51f0d450676691408b0f161c31a516f81fa3e1a811c04106610b3e16782cd01692c9e29e891c9563408c558844f164d45b65c8856916291d763ae8f14a2d7088c110825303e145a601b80649ec702947b1516780ea01e423c4ef19de210f28b2ce1b0e65458e21d90e18b7e0a124ded0e113794586240848d0fe11f9e28684eb06611dd605580268edf1dd422784530edd1dd63ba84550fcd30460bc82dc95473044243848d1545105e209841702a1457e27681af0a19068e0d181f09b1f114c5704c29895e30a2683cd8f1a0e34027b8c4111f6d18be7b8862ea2bb09948ab515b8be617bc5274a398be217cc51c5159a2b228bc2418a18a2b311fc2448a169dc31674770477f80ea01dc76447678ece1dfc026878e9ee701e47b9514582f20a9a700c5f7228937ee6fd8e171aea07e47004dfb9bf607d40fd8d6e9bf7359c0fb8dfaa2af0ae414c51558c5e3dc404f51459c3643fa0f6c23303d9095e05980a704ad442e0ca81ee832f065c8854ff782ea05425fdc02117f53dce182802694233dcc508844914493dce22291449a07170c7fb4125824a3dcc6814d099ea6001c36a41258236049468451538a26027a7fdc5c91ff54546142914f8482071a8a6c2e11bc5452e1f283529f4301c41e78fa0a293386c2e051478ae208128a2c44f141d450e0d38684a10f05e421f4e75814a028c16e4e3b928e11144a14e1b84da39d24a6c94d12ea110c4b149339bce450c70d89331c7539d61378026955b090c0e348939126223c2298aac912711342228892956b174473a4a579c46396c1498df2912f295c44b8ab51655303e7878add883a421a4f2cadd228a279252fc5c9181d26d64da8a5f14ee110c54649b5936a11242228a5a95bb2b745a4844316f545162248445158d450e71d82e11c551a6e024869aa2830104084481f81ce207a843c26f0b8118ae3159086a27f107c1cf513d9296112c42c513ba27611242268850a277250c22a8852a273103c2409106a26f14ac4f850b5835a42d2296c52d171944d629b853911ed44ce2e88b64968717b42f78b42a2630b145d6512f931206b44fc512d896e4162883d1070e9d43563208ee895eb2bd4240848315d12bd6590848d15e90b5e16b90d505490fe61ff83f9016942c685884f89f6b13bc7da512b8b52118a620c40f0e7e1cf437f8e731882118a894c44513a140162e890048377010c0dd512788322fca892c5bd0a4d448e76b90f4a243114c456511f83aa15e42af420183aa0802741ce830859447688386aea14f09ac853511b91fa120c484511980f202d280cd01916f110a622380f90c9a3acc3798428a16f42dc2b5856712f1445e272855ea22b11fc36551138af625fa65ec5f9197a42927abc28b1d553ad62f78eb4908b06a44224e939eae3a4a888c5f10bde2d5a887c3e90c6d1c0e2618349087d1576381855ca21b14a47ea504b8b8a412a7cdcf9b0875442e02181b28d0717e434151098a8a3f5273acedb1cea18b255ac45115693f8e2e18fe2a20f3b5c2315105851617a2881c67b22030a041524ed5858a3b525cac5ed0bde2e5287fc4190b8143f61f0839ea1ef13a487b5079894241e287dc34d06fd420e2269082a1f30a1c14250f7869a149a4e0c46312bf128431b4951889e2aca205c40b1db524ae49585710ad2257a495cae50ad62542492c925138224aa87ac40f0e2543ce00b8025066143c62f885ef169d43be2cd8cd29a5f17346974c11954212245564b618bde2d82601cc110d7209d42d1859d1805339625085d495f7103c672497192e215a42b5895492e32bec2b88970a197432c3654a5794ae225a876c4450892113444950eb967e) (ReplayFast.packedGroup 6 0xbec62888d51a92133c1d390fd1a9d093e8f391fd1a860a046a28167019208ac12781f3078a0124786864f00de19ec69f51fd9a860a041708d44a3cf14441ac83c50d5645867868342a24f0d7c6a650ed988e45fa840c36d07313a7e2f78e9e912f225c449c89321da115422788a69ffb11342298b249f3f10dc0cf498d94f22a3c2228a9e92cb26344bb844512c92096158882490ab29dc07e89a8888f21542234f898fda22c2493ce1b0509214e42980f501ee249a429c85301fa213274fc5f10be628ca499cdfb126536862e681e09b370f14268835707e935b600c8352820b01bc0824d5f9e8a1d2a67ec1650229210601e85cd0b9e21024bac0410215210618291fc906733246638220905b0a3c142400d992a3e14006833c904b0aac0ba82a48ffb05dc235814c8fdb03f484047eb81d605223c5c0d10abb00dc031439781a2019a0fec017004a0cd2030c061105a0e5c3f681fd0aba20dc1c58795100e01e4039801b00261ecc085807d243515763fd831f0fd507f603081fd0fd61fb41cb85f108b2170c05580a100e601dc12f821924220c7c0d2855d0ff620dc2b4864d1da61ecc34287ce83fb1fac0fe85290f160acc14380ad01560d34656858f0c7e0b2c178478b80c21e2c29988328fdb0c843f5c7eb0fda01821cbc01b00260e5c74f810a8fef17cc2f787ca872f206c3b8807300ea02b405587b3106e201c6b0839701fa15646d08cf10b1d0aa603c807700ea0aa4156861d0b7e11e23f9c0fd23cd07f60fe87b28fe3075c03c807300ee01d403e8d6d1ab60e2c0a087ca8f833e947c4439780f201cc03a83970f8205646af47c180f201cc03a83971b351dee07a8ffc83fb018400d80130ef61fc40fe8453104a09760818c4a83fb1f0403087f103fa1dc4242881a83fb01843f88771103617c40fe86af0d721aec3a48c311082482c3e782650ee2206c3bd8141053205fc15b8bad104907f605580a10036004c03b80751f0e09ec13b87cf034a098c2ce9219055609743ca90a1020607f490747f18ef6201c22680f912e91fb629e878a8f8303d43bd47698be217cc3e047678ece1fcc23f87f08ecf120c244880c827b1fdc09e89568abb45843fe84830fd911861c585690aba1182030c83d015600740e38529220a4874054852900c21dc42088fd51f35018689380a10156097c0304105845a3252030c013003604143b48d611f3e0074294806103664824756406180260284030807300ee086467e8767243e483a67ec07300ea33f27cfc34d1f3d487e0fc81f71b45487629491911079486e07e8d48a4330abc3bf521785962eb290ac25f1d59449e2948f089f3f3e7c893521384d61dfa886c07700ea09ac1554f9f9f3e14a48868caca42301cc03b85750562087a907c07300ee34fc69e81f51a81482e03b807505aa3c627cfcf9f224f007405581c69f3f449c9058529221a3e7c293510da21a02b4055858ea24f1dc403c801f002601d48938336a4174434294920b10794836786833ea41702b40549191098d482630885e4a21b443441e447b883211ea61ec57318793de629c81ab1ef226928d3c0ff026540062f7856909221b2a38fcfd719561c7c2ce9000944b122c2478a2497e7008c20f8bf3234e11ca903c48b14dd082e158820b046e3b240ba80b4a40b17fc8f0c53923c1117e2fa845e945f12142458a2e96ab122c5aa52038916121453d50df804e051c86f51ff8442033404251eb897e18ca89bc48b0d9542565e7909519c142b660a8722a12b0d6c6664f69a26e27aa635cf690b4e13ea60fc349087925be02886591e76044a494c3c50685241647189df035224a237cd0ad212a25ba367c5a704e90dce2e685cb0a8d038e8ff80f1025e185430585b101c63a5426f837308af0dbc21e43738b96173c07e89ac81c71be4071890509a247ac2d8843d06e600c417f920286e70dd41b98ce085ff17342e5854e81c747fc08c91eb01c631c460f810f0d021b3c902835506fa115c2688c6a81c747fc08c91eb0b62481c1aa82ff186e043c34086cf08ae13440718ce085ff173401a81b9032a06d417f91eea40f173401a81b9032a06d430b8613006219c410f42ff8c2e184c1ba82ff0062087a902c03102b22f7a37cc6150c16137c26491eb0b9a172c37c80310a9e480e0ac8bf48df347fc08c91eb06aa0df422b86f91e76043c61b51ff824e47fa482c5cd0b9e2c9448281ab1395480601b805ea3ff21ac2e780fd1159038607091869feb15bc7fa51fd876a0cda8f8c37f23e247ee1dd8bf093db17342e589eca3f3138c6ca4eb58972136259ac5671d692b3659a8acd16d547de22491f6955f2afc5668aaea3ef113c59251f58b9a173c3e151f3888a113446051eba3d617342e580fd18f927b607e89eca3e3033c065837ea3df16c421e51ed8b9a172c8e451eb8b9a173c8f58b330b96173c29c8b44a3d7173c483442b819210aa8f4c26503ae0a72151c2a309ba1a0a8f3c48f1d6547967dc84729feb06b48584c6198c23fd2486c0171219478e0208c48a3c306ac85851df8aea14328b2d165004d47762628636a28b05dc8a2426784ce09da820c41304d6051c82050b58ba215bc85a51db89463dba8ecc4930295475e8a98305013d4756208843aa3a701046254bdb87d22f6a8e8c0e501d211d26f0c06f00da37828e7c0b900a5)) (q (ReplayFast.packedGroup 6 0x3b0465483650cbe1a6a363c0c70046045c1a9841d1a7205ec06c8bd917ae05cc1e38f4d00da34ec0759210822f0d5408b8ec10cbe0dbc67a80011a8232a434dc0c5238a462c6a840018042003c00082350d35045e69c8165022d044e69c80d91952044a08bcd3901b2045a000c2351a7205ec06c80230036003c5ec8bd7016a0bf48ce80b71a9633d408f81651ea63254760806d0002197c69d805101d603b41aa83671d7a354234dc2bf1aa614940e3417b8d3605ec6a946bf822e3b0c8c343cd879a34e234dc22500421a6c0f88d3f045a48a234dc01b044a008c00a802117b22f5c86d841d038e14842e046538d7e19ec156434997b22f5c7cf8d4f1a9a066c00b918b1aa634fc117806f018e029c1ef83491a921564329806319e9194e26583c9008a0d94560875b178e2b5c55d83f5094e194a15fc3c907a60f3c6a58d471a9201e417e4207847202d412f83e91e2d012e3108165016e02846a08243001e012c08f80d71a860a046a2922705c2081c15f8d510d92146c32e8cb90d351aae06c8149193109460b8811f0d564864063825100a11aae0b88047018e00040028003005a3d4c69e86811e96331c370850f0e52351c2928d53079208c432746a7817e04a4028458f8a1e0d0a256c50f046a097c12d82b3106615d42a382891a850f5611c858c867b3e1419e430186060f948a58d4d1a72149428e8d531aa20184180921d07920f52180c00f044a08ac18043d582ca011c06384d106c61b941fa4301a33a3502128c3651a9907a60908cfc82c306840f840918762101202bc6591952015a007c1e9001e351c1288090801f003c057920f038e0c042918d411a86354c11583d502c22f645eb828104fe35142e082e10e761a9c36382bf0c5210dc6a74091801e354c69c83011a820314048922880ab14740e3400f87aa003c02a82518b1e34e2007c0a3002e003c128805e801f33d469c811f001d094608c8d3907aa058409882811a8a12b490780551aa60c041188d41018a0b841288ba30d5512b609881191a7233f433f82f5087e09fc14083d5015e05dc256819b149112b60bb8d3b1a8a34fc156829302da061425c88e887ab34e41ea81e999ea32a40f443d5814612b41ea458f82423532256c0a317910f566a883011a82072c69e8035095a017c08c8d4d06de3a546a392211a950d061e98d5283d334e46a1828103d105ee118922880ab02bc0e3851b1aa2445c6a3850f02c235341ae8d39022a1a0476086e10cbe0d041a18005078a01546a58e9519e9003e67a8161032634f401683d5001e35140ba8d39193202fc3ac400f856e05ec6a8800f1a710f5669e81cd02f635421c7c6810dc20d0a0f4c00f1aa233d405f8d45015e2f645eb817b1aa608c40488d470a3a071c6648d3f1f3e01bc6a783d5190105ee05880af0a361632048c16104620f4c7c28c8100de002469f83450a1e3322027c193189d003e67a80bf1a8a02a45ec8bd7001e354c048804f039a34f46a18193198e07a413f850f0a42351c2e0836102f6353c0bb8d3b0ea61a0476086e10cbe32440288421000a1ca419f8d4b07963272027ccf5017e05841c78d3d005a4864027438f801e354c67a80bf1a8a07a46a3836102f6015c6a7865902ee3cec3a98d3a8123003c6a98cf51a8a058405880af1a8208a410386210b1d003e67a80bf1a8a0584048800f1a7605dc6a78629071e081c6a0469ba36a34f21c7ccf5017e003c69d81771a9e35140548bd917ae0e3c0e68d3d1a86064c0bd8cc704fe351c29185c101da32421c7cd451a9e02fc0b08ef705ea3e4a103c0bf05c2073c1c782be83d302bc2928cb882f702fc0b080a3015e0d841e8869b045208b46a08d3f040e096a007c09119ea05ec6a383d3001d05ee09c817b17b22f5c7cf809119ea003c1e483cf1a9635243b6830b00c22f645eb80431d323dcc70d85230e65003e06f806d02c2003a048ccf5012208bc118822b1a7e35146a081751a7234ec08f81e90edb34f401681cd0ed907a616981e8a45701849139229a3ce3512913c229046235046a9922581aa488e1ee838c8603034401b805f060204c2910c0c719fa366c36d868083c703440f1521f84860f9c2c6521d9d2a352a90dc30d06a519ce170867305ea0af40b68d39052234ec08f8c9501b20522126c22703ea093290ccf111f053cc61e38f30a423148c2e04d098dba3b0408a46e58dd21b947a58d08a37b0dd428e8c8306a5467606880b48dab059c11486d49d4734ec148814899230c246484d5f97b22f5c8da804f1a7a00a40c98309004d06761128227045634fc8de8d52819335040e480c90456332412681f51a7d062e0cd81930432352c1e2804903e6031c8ce82b303160b9c6a1418b833634fc037819d031600846a282a5241208b40a48ea31abe34ea8cec19b0326467410c520f832634f446c801706de018a46cc19b034a029c06980d11a8208641b7819b1a7e07d46a68d4b09a200945ec8bd706a63e7c28e84d71aa2072c46c437d86fa019a061c0c300a532ee06483f48e5f0d5c6a646d781921cbc78686d707a601248fe850f199232e469f824119763514904c1711a7147f61ad83d30685479e1408d42a2c3458437451ad876246b2628c4711a5523560b28d3885f305cc69c424f845603241e2804906b2350c1408d4502ce093c64382f90012) (ReplayFast.packedGroup 6 0x10140b683b902e502466a483770121023e0a2800f011e303469f408f8b5a07546a3808f031633d46a581911a92329436c8c33028a01446a8800f09aa0e3463f8d5300ea08bc2ac83ab1a76021c0a187ca83230514007807907190516059814504be064430e861900a23544419819d1a96187430c8001001e070c1bb83b70806476424c9071065e14248b5419d83161b1c67a41458166096c059818b19ea067412f820d1a7e350c17381451a890676059825f02e72f645eb82e91a85030e1ad80c2822f00b4070c0e100a5023e02884ad1aa101460c58cf500c20144287819d04a2331c12b8d3d005a023c6a3851106c2354c02983e30cb205cc6a4408f846a062c67a82bd022d0146030818b19ea00045ec8bd700a2073469e8d43032609fc648405185fa01440308529001e0e341e083511a8e44941138d4b07ae0f6c9158d491a9e062c67a807106c20be40478648844f01840008bd917ae031c1138d3d067b064c64842fd80c2062c67a800f04a208d46638d3d04ae089c6a382fd057a352a12bc18b011e33d2113c18b19ea0d8401683c117cd0146030800f0472014405a419d831633d40e68cc71a7901460078061244a352c0c58cf507c635241f38d47194a1b8433183e91a9e0d9c063819d195201420cec0030799062e0c5850f04ae06741138d40833b487412b818b0a1e10ac6a3833d1aa606746a88061001e0f141ac8243016a0f8c3398d490dd20bec9064257831606746a880d11a82034c6a5842b1a8e0d641e2850f0d36458465d42278856351c19e8d53033a3544030800f244a08e4355825f1a9602d46a482df018e0f141ac83e905f6353c19f8169099e1b743498189023248020c5c42b1a8e0cf46a9819d1aa20184007824319922ab465c88d51a7e005c69e86c9016a017c03183dd02320d540c5833d1aa60f746a583e91a9e133c06383c100de10ac6a3804907ea3cc437582270d2635040c482df04ad1b26037842b1a8e01240ce8d51016e03440698d411a96089c0fa81cb078a1cda215c33d1aa610ac36486db1a7a236455646db8d9210ac0528cb88d930cf42928d5288570cf46a983e7033a3544030800f016a0cf41218d52867b06746a8806100020cf42888d47085606746a8833d0a22351c28786c9014a23640e346c9833a354419e850f0a22351c1b7839980c6320c6b6433da43a353419e8d47033a35441ac80c707a645846cd433d867a029c1cc833d07b2352c1f28d4f099e135c5b743998696157219ec19d1aa20184000833d073235040e5842b9a7a00d40c98303004d0e660ce8d5100c2003c1cc433d833a3544030800f067a35041ccc0d107190cf68f38d4502ce0b8474a8d4b0792352c3c487870855067636d8d53033a351c1ba8303073106765e58d41033a1b246a580c71a723534006c3c502ca04841ab833d0012003236dcbcb1a8206743648d4b018e34e40b2804707921b6c6a38d4d02421b946cd433d82420d5c19e46db9a862f645eb91bd04fe0c32364c03714a51aae1f1823923391a6e2688d4c867b059419e4673878a0fa46a7872f099e32ea32ecd5307c635241f48d4f0e5e0bec0388049018e0f040cd8d3f044e0be479144cb9a8203141f383df1aa635240e38193033634f469f81cb193d0af61488d4f078e031c6638d3d005a0af41f383491aa20d9c0e680530cc61b6c1fa84cb1a990d261a48054857b1d640078f388523003c1f28291046a1d6479c42919a9a0d941f28bd917ae35047cf8d3919521a6c32c8f3b038e090408a81711a8909460078759071905166a182911a8208b40378ca9017e094469c8d4b1902035411a800f07820afc1c681451aa50a4611681d500de235405f80450002003c1238291039e07246a88d3d0ce6064c1e080431ee6462c6a483cb1a8d0a4665488d51a820314000800f23ce351415e82911a8609fc69c8d5f0d561d5a15ecd451a7e01d469d8f1905261e02148cca9018a0004148826b057a1b2432e8d5e8eb3035439dcd4b0d8f350c128c2811a7209446a246a787a608ac0628cc91a7e01bc160cd4d06be0a046a28d39195205c4006404b8d4e034c67a82c11aa20f74052851b0b22012c69c46a79aa20f7400784d58486146c79c4301a35a352217ac30321010b066a883dd17b22f5c06a823906ee10140b68d4301aa2ec4174857704b505b6202849b0811023e6548d390582023c684816c8583031411a8d4082db003c05b80c71a9601840628d412446354c17e80b51a8e0f5c0b682fb1a9105ce792918682db0d846434093828a003c049823905810516000801d0026007c03c80611a9235441e58d470a320dc426a409399ea3504121811f0126026c1e0800f016a479c6a282e100960514264869d031235342c880030d22149428d865d1a8e46fc353414585c233d4121809b0782003c5ec8bd7098e05cc22c8419193234ec7c1819f0cf219fc79782f5028a05b414881f11a7d05ee13f8d4282e72f645eb8fb31a920f2c6a385251f3e071a000c001232d045e1ec8d4a822703ac0769210800334e40bd80d900020f041f283df07b2353c6a48d4b02e601c40638f4c8003005408b83011a96000481b8cf4800300046a080c50046045c1a98d4d1952044c760865f0a3a35441b491c48603045c69c86c71a9e35341808cf50e7600046a0430182420c0239dcd4d0226))) (q (q (ReplayFast.packedGroup 6 0x3045f546e58bee43fa36fc49b1df91b6e1578ed48db3120457d44f184da13c236bc48f20d904ee322813a8dab170c2e489dc807f00fc77146c98082040a363c1c7044a325235fc3031e6d1aae0bf8185110d1aa6244844518c11a9e2e191368d373324152469389d221a4293467d8936117a33ac26b21a519ce2428141220d198e07b86548cc3170c7fc465d8aee309a328c5cd1ebd193e24c84d88c93150c2f446318a7e3c2227cc4df1d2a04ba13cc4f91d4a09e2314c14116c916b65c6857b1721167e07e8a788b1701f42488e810409160e0d381a913d514b60378f5a89f7104c277c4af087509e6132827889ab18ec7ab44cf850a09048e144cb8a0e1522256c5c7186910ae2088c4900820ccc214c30308790fd60cf8aac87d70b0c135828487cf170c7cc43d7858a0cfa1e9c4bf1fb10f462b781ad0e2e1ac436784f8879b114c83e43c794ee3d5c44043c1890e41da1dcc4870b9210a21dac44f18610eae6d381591ad10d9e244909e86c3047c0908cf8869718c45ed43498b9a0cac70043418b0a18ca19fc63f05e10c3e77387610d7a1bfc8958298860305240a7817708e50bf6010802521e630f419a42f98c8a3cca160c64d0b3e13da15fc0e920650af625a84d707b210fa148c3470822173c191836f06da12ac8d3819f004d095e2b68569170509468f28cdc849f00e4621424d80720212001c003049a14dc48a424d8a5a2e120dbc1ab036e09ea125c03500c908ae6648c7e844f09ac80e420d8b3e3a120fbc5f5038310446248f55020203fc1a78e1b1f6d06de75284fa833b184430e8eb4832313bc1a78526828b0514899418b84fe070c14091d702f71ccc64841739c7a38741498de882db165c871414580222d420a1c0230b15032607b80f513a1030e07b80f51391001e0038d771ad207d46b8409b8c1a186c177409395e615b45ac40919136227422288a2811f09942b381ad23d2075c7e7815704f1014624780fd197e10ba027c57100fa1244837404b891e122c59540458be2171c89c4029876a42e2007c0e50295001e0038e1903f2380a003c1fb03ee37f2001cac919622b62000c001000602840c58cf5001e479c6a28229244e1cec6a040018002026c69c8003016e062c67a80071a7a00a46a580d51a82047c5e891b4805300a46a3818b19ea0f1c1e48d4f1aa614941484007800e062c67a8ca9025e212a014cd3903160f141e983d11a96354c0498d4e800f064c00180a5031633d40e380071a82073c6a883890a360d046a340078006029400780d5057e352c6a983c50a4a351a000d1e71a7235140b88003016e062c67a8001008a01bc03880071a7e35240cd91931a7a00a46a580d51a82047c7a98f112369011669c8171000602dc0c58cf5008a193c7a580291a72000c05b818b19ea0114000800f1a9603546a087531d462f82014c18b00060fac0ce80d68007062c67a8051018a000c11282431aa608ec69f804b1a9600a46a383c900de0b046a14029800602cc8c5802900a2012c6a5818b19ea35440e7836711ed00a600182431aa601440258d4b047634fc03782411a8a089405580c5031633d41aa80911a7a013c1aa83c9018a062c67a808f032600040148057804e0c540dc404f831633d402881cf009e3542025c00300a2062c67a804b00ae073c1bb8d5080af08ec69f82411a8a0d54062818b19ea030c02b806f018a062c67a80450da9030e1218d5307a60dac6a34091805a072402986610ca20932025c003047634fc1218d5300a203140c58cf5009635440e780911a7a1aa42ac83008123012c6a880010326464c0c98051031633d40e78003047634fc1218d53015600046a485590086009c1818d4706c223d2025cbd917ae012c6a3851d176a0c3c0bd8776809f062c67a81c9009e34f2025c18b19ea012c00182431aa601443538d42811f482433e404b8006090c11d80b300a207040488d531a7e091c2ac804b189e34f410c81f511b5012e0c58cf50392313c69e400380a203140c58cf5008a003c0018d4b0496352403880c31a8e023c1e582fb039e07240258d3d1a86354c65c82810456143c6a28d3902e219d2061c0031a96003c1ec80b5003e01846a8851d06e22ed2047c0031a96003c0478d4f07b6462405a8d3f00c2012c0a2408f831633d489383cb00e2000c6a58051018a062c67a808f0096354c11582f90c9219f4287802d197234f2047c051031633d40078061016a0f746a9851104560be43a8400380a2091c0c58cf5001e023c6a88061039e0d9c05a80c90996351c1278d5307d20f8c6a78d4905f234e435f918700061b8433180c28193062c67a8d5106ce01440e780c91a8e0d2c47b40c98a1e062c67a836700a2093c6a983e907c6353c6a48ca51e1a1ba43a1408f80a2062c67a800f011e351c1e280c90a1e146c6a9822b028605b40e48d3d1a861b5c14085831a8a34e431481711a9e021c6a483e1223105b6062818b19ea030c0148005005a1ca469e86df0a12064c3288fa7036d050e0c58cf50cb23c948fe40c9811e351c0288247031633d40078cb91a7a00b40e480c30cc2194406481c70cba3ce2047c3490a3a003c1f38f3880a3062c67a8d4100a2354404781431a9608d428e82bc828b354c2ac87848287350400780511aa2023c1ec82350a3a3ce2047c0511aa2051404785ad06ee) (ReplayFast.packedGroup 6 0xac451e41838c3a1064025847509420ac40288739057228f420c861d009611d402886610942170c2f686cb0e7e1ce42e883b5079a0f040258419087a0ae430e8cdd08320ac430b86090616060c6398a0f10e613c457d418385620d3451483210a55012e15982b10a3e014409c8fd909423ee402585c3030617b423886cb0ec2167c4c786d120fa31a4514844514791b460c289148b3f014402585c305660ac428f81830bda04e47ec84a11f7211c436587610b3e24543ae844518d2267a2cfc2b3056201440ec8fd91f72012c0c18139094211c42cf85c30bda1b2c3b08f6f0ba2106421e8c69214226d4222834d14e1167e2f68a0504ca1fcc368447185660ac4245848f0b3e11c4368cc6914dd167e63489ca88e311c4260cf6d0da24572238cc691449060e1588fd91f72147c0c1848b091e31a4596418385623f647dc81d90a3e060c4cc8a4118d228b20c1c04b0b860ac47ec84c1029203642388fb9094204e40ec82b30a3e01442f9874f0d7627f44d58a5f22fe08b43f08a8f0b861b2c3868c69131a167c6c884d31b6e059c0c188d893fb0ac428f89fd030a279a4fec5f300a20ac428f82651fb23ee463487f317a1012e15881d90566147c0258b7b030a2a7a025c2b11fb23ee4250813903b20acc02881f30095263e15c85ed0e9e195c35d859d22ad012e63485ed1ff6012c365864d0e9e1d8476986bb131e28fc0c2893e931f263c15c8ee122ad263e42a8f871351236e4fe8a55169221fe2f9834880ff02ec03f475d89163f8a0ecc2b303b11aae2de84ce8693123c07e8cec83b3184453381d88623123c90341d99eae044e56b809182fe05f454540518c223f6425e811300a23ba41a485e480a3044c7ec84af09420ac428f81d900a2106415986ab01220c445da8295161a21fc3ae8a61088a29923aec5290bba1cf4739875d1eda2c0243fca15088a28623aec98f1eda271a188cbb50eba0c440c28a608ebb29945cd8a18862314a436b875c81231aac0898fd9095e1284158851f03b2014420c861d22ce0acc46d915f17c202445ed82b11fb2185c372861d06223ee420c8113087a0dbc097409190fe02445da844d1b1d21fe5da8b0d1db61cfc3588bd913fe21fc8b8899c97c318246978bdb84de3c3a5eccb9b030a28625cdcbd913ba2c02544ccc90431236e3558fbc8fd7154c0ef46ab8c220acc0ec8fd9095e044c18f88da869310645d7843c82270acc15881d91fb212bc0898419087a18743558cdd0fd616f418586111eae12f48b3839f0692236e7ee88db0ace2cfc5b986d717211fae639841913291aae26086170c121fac0a486e5061a00548a584e91735044e7ec84c108320ac430b86090d561fac0a4843d061a044c8a546ab9fb212bc0ec8419056618743088cdd0d562f6c2f2853f18e610f245fd05308791aae1598fd9095e22fc355856702fe061444248bf951205f445e8567117d2f6e083828f112e379c0a98dae97b3263c4ee89c694e329c42bd8a7297af279c80f8b2c96032c0436b8aea8ebb26744c789c7138a0ae43ae49958c2e1824908451f8832187430b8611097e47ac31b899505b211cc1f1851f08812f460c28b2c951340345444a2d945a1b5c52a487581fa03d443a4bc994522e8e07e899694cf12bc7ec48d987863d3228fc51f0b191b265c98567170d10e65488567152d076621c8f7703b2182430b861d056210e418e88691436106479f86c901ce48420ecc2b10c3a10e418e886903b2236250dc41918922bec7aa825109e231ca46cc3531e7d10e620c82b10c3a2f44634825101e2184446c8313179217945d1805105620acc5da84391436159c50e443980a22f5c159843914ce061457c44399f0e1ae43a480510832159c82f90fd08722c225ebcfdb137d2f465d182b10c3a415420c91a306012f2630e82b117461064634825120aa0db479f4bb594d6061457f4ba3883218748b38617065a0c6c5d18afb09da38025d1c61d05620c9c18d841918d21b2412890fd23a12bee20c916711ab0404624405191aa01441d3831b0c3a10641588c6904a243f47ec4ad7918206144444a499fda2dda277c8eb204e2482028c56913ea0ac42b488d51492292c27780510ad22cfa277c61118ea2b5c2778b29156611447ab88ac89df31d456a8443089613ba56bc61d0c222362277c4191eae13bc4604a4988320ac45248afb15ae28a4528844509de28f257dc41913f2274422284ef13c52b5e5248569074e45b41598b3f088a3f6425084af097e2a2c5bc80fd15933b7c7b64abb9e8e11ca529ce991ef9292652484a90ad2407c59f4a4989520ac45288051168912a62b489f482d305a40c084a893bb0ae48024995883212fc7e08637208e05d43f54915932a268c7b689e691eb46bc0a444db895e136a474c9eb166641ac5c248db952227ac5998b690dae061c5c28f57118d2356308861d11aa236625784d891ab15b45b482b3030a2a42451c5b30b7216fc0b0489d89863282180c30108f1221e075814e820303fc0808026801b031c006486987362fca3c4c48f18451e1e1e58f6a8c9f19143274785899205123c0c525243d1db605c91b08eb300ac8e74757850e466209dc49b02751d4e24a8c2a8ea301ac78240cf819e47ea3a1c5cf1ee11cee159916a8e6f159c749472f8b92300a394c5c720b91bae0cd8fc68dd3)) (q (ReplayFast.packedGroup 6 0x312c21d843d02860db425a8e1b1d790f3611683cd0c223d5c158817d10f50c3630b8609086e0dc41868ebc8c97184430e84de8ab7292c2b48a1e879b0ac43e781f31d620f3430e861109f20f340c184b701e2187430884df00960ac430b86090ab6167e2cf8975083a2b748db843c8b3f474c07f8553985a154a2adc55b148a167c470899313ea121429c85670cc1167e7bc88ea8ab723bc4cc8a4f148e159c8f043cd85660a3c1e644398b7a40421e7c59b1d190f3630e86111d6a0f3c30b8609079a10448e98c4b0286154c70d8f7d132a133a1e6c6110c3a0f3c158804b029a041c1e68d9709be0ac41e6810702aa033c00043cf85620acc30e86170c1206741e7843904de14de09881350066042a21cc28504823d7416e43cf8822474c62580ff0aa63ed4355422d8c120acc158822d0a3e10e42cf86110c2e187402583cf189603c478191d3099207cc29b855b04ee1ae43a4864b0cf21f7c2a9467984ee1ae43a486af1dae2694541814109b21284231859b1f29192e50689a5127d167e1318f288ab7018411686090872474c2a9cf29097a386a21cc51f0c22182430b82b30562012c11683cf189603c426484390a6f156c2cf8553090a1244531831d064e296429b8a7c8b3f1214501455384ca12142a9455b890a2a0221cc4390c2218747be85559d32137a2a9ca810aa305147ca452ba2963df221cc22d0a3e0acc158804b1e06312c2748a3901e2282421c8cec8a3f0acc4d344bd86063d52238c81f007d0f3e62591d30822464421e836d060610ec8a58517103e3d5c081422d845a060a1c6d15f1e1d08b605d804b05620acc25084b9029a0e3453f8107045a28044cf888102820f0607a81211b1908b6504840f090208b21b0c14106c10e3625b82b3153a0acc0258a7f090a11c43088f571ff6012c15884b714721284159838d0b52103c53b899f02820f0423283cf0d96297c3b08f6f0ab229ca1e7c2b30c223d5c53b847109420f1c14e86c50eca3dbc2a88a72878f155c53943c18566267c3088f5714ee12dc2388ffb00960ac451c84a10e0e1c1436287630d9a30247b7855314e50e3623886111eae3fec02582b1096e28e425082b3071a29dc4cf85d104ca050433984630e021c1c38886c518121554539438d88e20acc250822d934e05041164385890a05042078361a23a3e1a149c141061d08b623180fd188a1c0210bc141090a0c3a05dc61d0c2202ec26f4211878e26a45408855062108266f182931c2d077e21e824121c1058e055836082bb0ac45e440bb8562012c0ce814d02c6379c1e082090562012c0ae819d029a085c3a881631bbe035410882b30c3a07cc6e18d631bae063408c8f5d057a28ec0b280bb1bd604543e0822d0cf204ac6408f450cce342c0ef8723071a0e1403c8df087830ac4025815d033a05340b18dc31bc6046426481f31bce12f41e0851f1a1603041e78171022a1ab433f43cf879e379a28fc1190256367c06280db0d3912f611483ce87830ac4025819d029a058c1e083cf850237aa1e0c2b1009606740a6914d02c7184430e84d902aa058c6bd815d02c618441e7813482c713240ae84b9096e05541e0811905620acc0f98163017e033c6aa86990cf23d2c7a28691031212f46ba8209042235bc6b3818d0e9628ec6bf44bd85c20a046bf43c182ba05541e043cf97aa1b7c01843c1879e04ac1e043cf819e33e21e0c13909790e1e766897486c309044934267817239da0aec4c900960ac430e861103e60f042f6851f23a6312c08180f101b203941b08c4d1b86011c26f91d51d22156c06784a11be2342c6b18071023e02fc015873102ba059433c8f4b0cce1a4403f8189075e263c300885d10ee1ae41c382670c950d8628f804b1896474c08180e701b2006c208861d0c2e182430884d909be12e4748855b019e3d5474c881f177a13a435f83f9044a01b40aa81631aaa36146c58cf906c20f3c05f8c948187030c45280fd10c5147e0c184b90c3a184428f84de879b0f3443a885c8a3f0ac4025814d020e12f606787c0885f370c6f88de31bea046c7d043cd81ea03dc4c843c18c3a184426c83c100960ac4159861d0c2207cc25c84b7029a137c1e68265085e22ec0a088bb090a28e4748855b019e37c46858fa50f82358c020810301b2370c39886790cce1c8c1d78eb2885f05f454181410ab634121e6c2b1096e0acc506817d10f90f061598183096e26ac0be886e86fb034c1be4269857217b435e91cd22ae0a6c13487ea862332fc73c41d984ca05047c382b72349060e30e861109b1014602880f701ea274a028c8af01fa21b2025ca6703b20acc158851f00a2060c02588db0a3e0c444f3818513550c461888a4110fe2cb2188ca2d0be630bc0c28a788097060c15982b10096147c446404b8562187402583c119b9060e0c183108783106430e83050c2e182450d831d117d0c4615981d91491060e2f682b300a2170c0c183cd0622193437983c114ea269c07e842e87830acc0c183cd0782111453a43cd83060f34238c2b1056628221e6d0910782060c30e804b19ba0acc1e6844f060a11c4132848b0bda01447594471883211d425e8cdd13360c741cf43cd83060acc86889a687830acc545818383060ed60c289e28307060c245861d0832012c23a84a1076a3db413284c10ec21ac40a98276876b) (ReplayFast.packedGroup 6 0x187430b8611061e0ebc14c89b508aa07dc441429984ca18447c383c10d5e166c76b86bb08c6461414c43af950e174c2eb83af07833b947c343af86aa26d4208843d060622741a9430fa04e2a3a116cf55045a4752171c15d042e09942f980f300a2012c3088f870d5e3b5c35d818505c6409c7ca859b028a12140a08eb3053230242318467056e12842ab863716e90b8e094818500a214f4489429d863a3ef2094c2e3030a0b8c0ae80f300a2012c1599203053a419452e8a7502ba03cc10b805100960acc90182650be63acc30e86170c12312418e830f0fb605fc0948884861f15b42b38a6881cf04c429b8021083a039c14a9150853b014402582b324060b8c0ae821701e6184414e832114b90a768328f870d5e1aec76b82650be63acc536814105390b8e02882b305c60ebc52d82b300a2085c3ec815d01e60c3c54385d304ca0acc7ca853311e10ebe171805102ba085c079804b1f0e1ae43a483af02822ae4406830f169a167c48443af875e01440258b50875f057407982171f0e1abc35d826505320adc8ae8c090d6e1a2c76b82e30be6014430884851d66057c1e3832107820ebc5fe846512be2cb21e3cac70c6e1284232855715810f060ae80f3042e3e1c35786bb04ca0a6415b915d1dae01443088321063e2b84580840f13810b8e0ae821704ca17cc079805100960acc30882e3150a2afc5a5848502823e1c75986af0d6e3b5c35d868b053245740af82b716da18dc250846308ca103c1d78b25063a2be2171c2e30ace01445b942e382ba085c13285f301e6014402582e320523e54242814485c714e475980bd05c6121455c42e3863a446a134c5c31f15085e1588051042e28f2116c3032295085e15982b1030a28220c0cc491eaa0c0c080415d80a2278c0c2851e825310447aa8303033e040207dc4a123a903de2228e7881e7060c028804b078e03cc03087a90f460f043cf40f3830601441e382b301e603ec0bf812881e70ac402580f301ee01442eb8183078e26b4078812f00623e9207bc14f01da008c33c40f381ee01441e3818301e603ec159899f030e218207bc051078e060c07980fb056603dc094c18510bd03ee4e580f710c903ce0c1805100960f1c85182b302ba170c30881f301e604a407d91291396238c21281410302167c4f0830f18f2277c59a89f483031cfc3a286bd0dfe1bec23184a1087e18dc319833b069a0adc2bc89e10532174c29985a70a2904a64eb8445139103ee07d8445133e275415c8129042d03ee4e589a30f4e238c3d289e702820ae410b84a1094e129421f834d13c214cc39a89a50b021cfc0c08f1f04d103ce0c182b300a20f1c0ae804b056203ec4e589a313ae05040798bd7057227746188ab509421cfc3a4857908761af437f86d3083a315c5fe82e3029e08bc1c08247085d03ee1e3804b05661a7407d82b3009605741e38183045a06144d5814118021b62116c9c9133e08b44ea469d83060f1c159869d01e606144cf469d80960f1c15980fb830a2682079c70300a2012c1e390a302ba0ac430880fb01e6050434e852918f2457c18786ad155a18d2356c11906aa0b6416d80b5029a02dc02e8dc312de342a34ec40f0be6438c2f0873f0d7a1bfc2318bfd094218dc15b829b0aae27d233cc887029a02c40bb8441132a0d4a325c01323810f1e078861d1892192a14ed17f053a0adc1e3867908c9192e159864b01fa29d233cc4a1094618dc53c464b80a203c430e8c4901fa18a60c28b288b3f174c29985dc8aab15047bf44c1863e0f3659f856915cd0c3e2a0830e878311140ce430f8c2e18248af84e9181d08b625189dc833b17847d4873e82bb18740788c4902b9060e30e90ae8253272c25189c8824f12e421d40bb8252049c0908cfa80a3187430880bb1eaa155402880bb1eaa10444ca864b04fe056e74a8134817718747ae80ba82af055c6ab40bb817601443088f57079a08b4025819d030612840a9815b061e0e167ff89f8861f0ae4260830f13b50c3616e9162833b27ec05d80fd168d02ee02583cd0306128425b80bb16ca12140a0819d1f0e27ea0cec6af1dae118c2078b468187071c6648235043102ee15982b100a206740c184b70c220f34116861d05720c3405d826f01850c36009801b0156042c16e8cca8177012c11683cd0c2201440c182b30c3a0ac405d80c392ea13e205dc611096e18740ce84df057212d40a686170c12008c20e8add087a03bc18680bb0186148c8a540c39eae0a5406142938ad2270a061c59f239102ee30e861109be05340618e750175030e30889951bda0d4c0aa86df049e360205dc241016901461e6822d0096187430883c100a202ec26c84a1096e05f445d88b1070a21ba05dc183096e1fb47c480f513a90146025822d079a02ec1e0829300a2060c25082b90186054c0ad830e85270f34116804b01760f0430e8611052610de25084d885270ae421b862902fa2184431848f052518a60be886c886f2b240be88af1172123c0a0840f1db245721e0d1d31896040c1378f550822187430884df132a3a6205dc6170c12184405d91d3189610dc00d810281770ac402586110c3a02ec26c84b9029a12dc1e681070cf2234c31483c113f519e602583cd045a05f433c467f93a2112c4d94679915a21ac45b8265028245bc76e9156886f3d5c8c8841123a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45d21c7c4e3036d0e0e2b686a886870abc1eb42e1847a228a152c72904ee168c2d48c6c807f173c40f8431007d08ee27681930a1908967f78218841f1be4482400182aa054c00041e983d244d4565853d122d07a656c91c7123d078e5bb9021165107860258222806b0cd419885731efd003601a81931b42003403180a1014a029c65c81e10a460c0c70d818b01be3be449341e1832600d400680630142368408741579316092454e412185620a92087c43d1efa16dc2df80de820b09244c440e99b0e05646dc40df8eee4592065c5f70195036e31e85868197170404ec4210139031e14a841b2049027620f802680931114483400d801a00d402f80a5009232e2006c37b001a018401a8da10326031c0e3914f220a02cc8e491d70139031e01a804983260dec006806106de01240f08f0f0a4236847778adc8093064c65681b8801b00d40c981b900920034063807500e6364c0ab8dc4818f031c0c9800d006a36847878aad0a4230e456e40c7806a36840c98679038e453c05580b323ae06e404ec505181d015e870843c801b01241b78355013a0034664850f00ae043c34086e1018e05646c1820f1e85031e287892880af36f46da83c5071e07a2006c049001a015c1c181e30261015e7b383551d2a0dbc04e800d197219e428780c702ca012401a81e1062a142c18f80cb00be046409882810d3a036c08786810dc2037c02b83e30bee0e7206fc9291c3e395c72e83c30209032e065805d043e184415985e5051e03666be80c582b236c2006ce9506de02740638165009200d405280b3044a090c120823500be475c252869d0232015c00680db1cd2398c7118e5b07960412006c0c702ca011c268800d1c3e395c732806f05c20f2478e8f8c813b3a541aa836f1cc201246dd810f0d021b848c38e6719c600d402bc1931ee609bc6d081b90a0a0c7c2e084212171012674a804900ae006c01180e901b20274062812b1c99031667180e904de064c01a805f014a031465c40d9806a36840c981190242017c67580a517de1c8465c857508e1027602b80e500920dbc1aa8193006a02746f781551b06032c126831f0371027606c81651ea61a0437080c701ca064c1e2858f1992378436340578326464c024836f1d2a0d5401a823b00be046402b8075015632e4287809d1cc2399c1e58342813b02740348075006a017c08c889f00920dbc06380df1c8502760558cb90a1e01cc03a803500be0464024836f06aa027435f834386861b7476081e90d3237ca35fcd8302aa37ba06fc165078a003464a80df1be5129635f8e30847700d40c984a48093012411d44a58142015a11dcdcb17523732114c0e9018b34bc0dc40498092373c1408dcc80930b841148167018a0dbc74a80351b42064c61c8dd31ba20f140248dcd04762fbc44f8cb904fe13a4050881f067908ee01a80a50476017c6e48119094a01bc78d46bf9c66003471a46798cf20782356c03503711a766d98dbd1b7636d46d682290019078601a81e08cf30dbc65644719efe13a423846338c3618342b282d5217a447c31a403b807606e22c0cb79172e27ec36b8b468a7729740c28ac28a57172424780fd1f390ab60a582ac8a3f40645b943998922122c57e437586ea46f428e8025073202940e344cd814602c420444a78b9e2e7a252cdd509a2374a233c52b1d5d10be2248445128d10962479066878f032407e886a875f035420443118b5a2e5a14ec78718de461a10bc2971f721ff421a421184222c142b8897a842315bc2b6895883ef15bc2b6895682bb06ac7b2852f18ed04a62598fbe817b12847464051863e1532025c05101e6012c05e821102ba04a415881f7147e42a430e8217165609942f990a90539085e5a981410c22108c8b786af1dae1aec10b429d845a312419080f1053a3aca05ec0bd03ef061410840bd80960144308861d056204a40fb80bd042205745a886110c3a07dc51e83110c223d5c0be88a68623103c07e830f9d0645ba108c05105662a2c108804b056629fa108c0f304220acc54d42118c2218741598129042207dc53a421185660574158821114120b8e0a0916f099a448c357421183e60acc158804b01e60574211861105c604647ab8211127d0b8e17186f70d7203f47c3817f10e10b8e07e8e7883ef17947ab8411189210f48ea814306da452a0c1c5c5166904a607981f713f20acc07981f71536014407981f7030606144138129061d060e0c1805101e6012c0fb90a903e63ac43088f870d5e3b5c35d821702822d8a10bd17f22ba061415b8b7b16a626bc4e0418381e607dc07e8183168907de30e82b300a207dc0ae82170c220c4430d804b05c6179429f8141090a3ba41e38f870d5e1adc76b86bb0d1645fc0af82b700f62a2c2f284cd21ea1c4c232840d070229d421e842b05ea10ec1df8fd31d390c4610b815d03ee0acc30e8611075e0c441e3c0f101fa312453a4311862229d42f284110783147421e43af80a20b8e0c282e3061f05f446042e38c223d5a14cc3b5134d07de02582b314fe05f4308804b13b63d5c7748847112207dc7e688b283ef0ac443b82650a7606ac39b88b48253187430b8609038103ce171812902ba085c07981f7089e3bd429e82b311e507de1718129042e0574079805100960acc53d814103ee14f447841f78fb229ec90183550bae) (ReplayFast.packedGroup 6 0x2cea0f7c27f03dd102e490845b15690f660528bf08747071c11a821a83df07bc483427f84fe14cc59d848716dd09fe4898487120d08a673688dc83df244c83688e48323064447b853315a1064629e8531123502060ce808103170184294834d03863c3c3499012810302040ce852909d2477c0d885cd00c2062c208831b064e452470083a310aa027a0c5c081033a14a427491df036215d48af85cd0bae01840c59169112e0644336831922c9062e040819d0a5213a48ef81b122be17340308089821e0d3c1a880271c36062c1408228810321940ce84e900c214a4286860501020c6c794826d103d02061ec819d0a5245a4274850d0ae602042eb889703de32b434990630e323d8c0e2867b04b602246fd8663129d07be0ce84e90a5214342b9830107b2175c44b81ef033a13a42e685290a1a18142b28fe304fe34bc372840d16c2334c5a343018e962a8a0f7c19d09d214a428686050ae60f642e691410bae225c8b4856503de0a0c6838d2f0dca10345b08cd30bae225c453888f1162229444d83ed081507be0ce852909d214342b9834f066200f4829860507b217342eb889721e62b7430d8619214e07bc87081c506a210ec18084c7014605dc12d919912650f660ce83d90a1613323a5c53d0e96241a40fc4e9065a1c8a266c529033a133418383030d261102266c19d07b214a430284e90b9a018456e84cd006a386c3a144cd8082102601b812e87b30674294886c875f010c42841e3889e078a040c19d0bae14a41ec886f1d2a21c429484e923be06c48af83d90b9a01842668403075e10241dd83b7064e0c6470d80270102225c33680de8103029404086470cba0b740c54081814a020414383f1103e04b2437c529033a0f644378871863e101c7b190f687bb32dc60e887087b30f641ee8cac90e332dc17b486f8a52100c2b9886d9efe219602181c30365218e0808e6a90c30394329485f8822049a42ac855087521760bc84c690ab05e47cd4851847606ca114c00d02660474114484792e21114495480d9c363ca23f6c41108691fae2de85388fbf0a1c29c87db8b7a065a3ecc0610a521f3e18c8c3c832f065c286446789d6119a077ce1b004e037c20e80dd01dd14e611d91508317062c14241918662314c29c81908dbb0b6c36e47a78ad20e2c83a44ad81fa12b23d2ced115b91e8e45e844511511a6e135869a8f3f124c30f478789222b8a386c5f30e191dee8a1890a8ecb43848e147639f760f84128475da3c6040a3a8c131026a00cc81b425188261254128474b890e123447e47398146029c26344358b9e170430384348e6f173c2fb84130b811cc68f180268e47173c20a91488def012c11045a9893a16a421a8317020116a619484148077086c01d821e8a73149421e44a38b9e10d48f18f21023a4522205c5d108fe128c20544b5a3a60cca175c159040906762eb91c90dee14e42eb81e9069a06747aa8906833b1bdc29c819d0bae07a438e89210ba212d4425844d05d631f20cec5d703d21bdc29c89130df21c8c48340db81b60672175c0f91db63b3c39f85a905d51ca678b83e91f951c8e36b8c7c8e4317cc77d46f78bae47242eb81e90dee0d34200871d0972231c5c38b590ba2402c7aa8b328e3b0d3425b843e897312bc83144b583d210060308529069a10fc25c84b5038a02d4200805d21f5162e2b8858a86c312141b0419d8c7a067438ac40109bd1b1e16586c68e270ae455a47118bda17bc5c1470d8bde290a37bc5d703d21bdc2eb91c90df30d347aa46f79666123c5b485d7088a23a2341c41b1f6d198e2e8892310a2250c81889448b1f123c2488aa08a771134331430f8902103c18744dd8936137a25dc64505ed0d0e247848515550cfe13581770ca509e616282af1e2e3f2c1518c7e833b12ec26c408f89ba023c1468acb112a26cc2c780f505120b2c7848343067e14a450982b3129606b413c408f833a14ec26e868313662b2c2c785c5094a180435c86a50e9e1aec165828706861b1c50982b31296023c56a46839596163c0ce8ad90d0626ca363c287067d163e26e86c70566163a341c8950ef63c0c34146d3a21e18d232ac7150dc62c622c7c4dd0c7e06742fa8565094e195229dc48b090a2b0c2c78abc89bb137429d46558caa1b4c55244c3898602d236ec4bb0c6d0d0626183408da33fdc8ee815081b70b6406d46839586114c44a42bb8576086a26ecf03033909ce26e814b04e61a0a340c4b31ce10ee60668088833b2acc36e863b033a2b2c56189b30d02129436883b88dc3126c7ae419d833a1b7431d912c8dbb2b6436e81db03391b7656186d713651b4e2b68aa88da3159c56a46c78ade252a23bc4b3233644fc23b419d87a6067235fcbc308ed1aa62bb8ec68d3b334c2cd90a08d3312fc78b4383891a0e0c2cc859b0e3a3eba0cecab30d3206741978acb051a284c34e894b0ade18ec44a89b301f206b42f2852904f309e42728ad48d3b172c15985770cfa2b0c0bf828d11291a660ce863b14ba05f4340cf57112906765598abd142607a456c89b304ca1a04810819c8d03004407e8f948cf3174c1f346558ada2b2a252c5ed094a2b6a2dbc54d0a1912961e984a48b1f12542598f588a4312cc64644a58be22af2238c4bf2075107e2cb85a10ca90f5e2f883e68797173c24c845e878b15148c8439d8be2)) (q (ReplayFast.packedGroup 6 0x1b7470d48bb8ba6174434e48b9a2ba054c7c348b58482090c31a42c18bba1cfc3a08717058122c603b80731ab916962d2842c915f01dc0398220914f1dc43b348a58ad624b2451c0311796088a44fc48513b520961588824913717bc2e1904e904b09c40f38ec9104a003a448c5ef07cd223e2d08894911b13a47944887830a208a442c2212072088a262c48b21c50f1e2f790e281930f1c06488ac898713142614881a08a3fcc542446789d2119a19fc5c920010b4e169833e870711141c1420d8b2e083217ec01d05f921a62a090f68dbb125c43442e1811e2b3a151c63d0db90a7e14f82e082d71824302822302d60882150c2a1054519ce2f986728ec717bc69442c18b8a0b02105c073041508362fd820c85fb005c17e446189061182154c2a921bd1ace2f986b2883f107c4a6442f890a26ea20fce3b085e113c4ae4251808a438c20f90e8821b09441cf80b1021a1d8a43ac87521c510c62e083090862408a43fc76721c521f622484551161078e2eb81e290f3473459945a188921154456453b8b4217bc5a1853b119d21de2428b5490eb01142f985970b4217bc513853b10f121ce02290e2882b17cc2f7841517ee01f450e487183aa0aaa437d0e9088a43c2436c60d0c22086a431c83518ca20aa430cfe913e911e6248847890ab191426f46df8c8a1b7a38ec48515bd0fee1fd871d03dd207e247849113711f7e247849115c91d76247875c8fb343dc1218f748f47123c2458b288f0f44a44f1477796621b5c5b3475d89222b9a3a5c9df088a2732397d06116cd1c4e24787868e072cf422688ca8db717bc5a1844516e91a7659e844516e11a0683f89ce8caf3ff43d1462b92b612244bb45d9891e1244575453d8922122c47e45398ad62e0a299c48f10a9102e249840a89f3124455444d984a231a2266c4cd128215a44a444cd8ad615c4553445b88b61d7463444b18922121457942c59e062482139c2af0c8a0b1436d86811ce218d40bb82728947115422788c088b7051c22d4479890a2bba22dc49908263eec23c84b11fa10b3e21c869c82772eb425b813b059d10e62d08426886f18bc8eb44158be617bc49a440b8b7612cc55d8520874733241d14401a2ee067615982f281e70a4c4fa4049804e30b43bb4045808a012487288e4809310048738045833a03cc190840b01e60114381804903df2eb43ad82d90b190126205804903de14cc266440b81e6100602285f5033a173403084e915ba070c78743af971215a45854191883a3bc2079c191008a17d40ce85cd00c203cc208833d89e20c0618d881e81e703cc7ef83af060103ce022819d0a522eb490b84b705aa03cc21d8f5d0c32314a079c5cd0ae619f407982b48603067419e84e90a520c042ba91df0362314c2148330860310041808b0f2142166c669872f120e069c4b044018bde2c9c252433d80c201140ce85cd0bea13a456e832b06321f6470d833c875f40844a8438d897e2f32168c99713f61c4c4d342bd8aea3b1213fcbc720a612e20c5c8cd0ad62162044d1f322422ca2040c9c313ea0e2c4ed4045810202240224127882a218a044c499033a173403083210822474c0c8832709d20c6c70091492172027c04482810945022603081c30301011604080450a66022459d8b8f0bda064429989f1033a170c5338b5b081e0c7c5858127031612847468b8883170184294843b083a0e32093c97f034e15c42954089808a14f40ce8089024e15d413f853d033a062c559889515b6252c22680f92085049e022819d0a7a049c13fc18b1365049e0ce852909d20114044853d03162acc44a8adb089a03e42e881268113011429e8081033a170c2008ab314ce2af420780890c1a18642b98ad5155210dc746408989d2173403085291efe010c436915f0111011613f88e5120e0114425844d01f2162422d81071b7d049e84c850c808b011409385050339049e1d7819d0b9a011413f819101022394030831f123a049c006812e824f46343728b61034a170c078827b057a1abc35c8e730c0218ac2e88127056e475c56e833c824f116c31640d785e213645ce84de808b0674294827f03220c7c1d788e500c201142ba915f23be03cc29c8f7d1d5e3c3c143836f094223cc097891d231a170c07880e50e960a9c15b840b0bb22484483848f0cad011613f8081075e239402280d70c32183427c40d784fe23941d780450c361814437819d0b9a018407880d70b763abc61684cf094203941438cbd0e9623ca06bc27f11ca0ebc0228605033a173405acadd12e9011643780810322299c0ce8529063e24748c680610a1a1f7c2dd8f7d14a63abc61688f304b2307c093836f094202d421c8139120e011448740b5833a064418f806101e23c2c06b80b50e960b44430486f83220c940ce474b92422b2447543af84fe06440ce806104da2f6a13fc19d04fe142c3a5827f033a018429483af071a0d348cb474b8e96439c80f890690db14a41d7427f833a01842948f7f0c0a09fc19283151c3613a42e6806110cb070c06f4855892223e2428cf7f0c32183426f84d906d61a4a13fc27f0e9723dc224890684ff06742948f7f0ae6159487388ff1242241c246907c810302040c8819d064209fa024c74b0092244a3a5c5330e332dbc2228b3a8cc7141406f44cda03e2cea13fc08103de14cc5b789f10dae) (ReplayFast.packedGroup 6 0x9fc43e86610686163a0f8c645050e266c30e875109bd03a62ba8253044206242a681a2816b0a1c019409b81360cc405a8575056609541298bf1044201dc0c490f301d207c47e58f17040e09ac8a241898aea0acc110807709d20cb418d82ef1fdd03a605a857505660cc4274809b04aa2fc4110855d04a601142e6838721e607c40b5864f07da062417480e88313062424f464f8eba0acc3cf82cd96c2096e871812d879a265407940b58662026c0e1864f0bea3354180809b0662193c1dc8fcb059a13a485d81ed008a096c06880b50a3607e205ac5f50b9a0a1c05a812c8fcf13a42e68f55082206041a78607065a4522327c7e70662026c0e18cd50f1619b418040d58c9e03548d547e7a176456c587804509b500ce098803302690cc611683308fbf0a1c1f543318136175c198857505661f9c41941f9820e388c7088d891b7a07e44294521a2b6245220acfcb0472443a198cb0f01360cc41dc80450bae153420a84db8eba438a198c09b18fe43cc86b430786620c1c6448fee87b345a412ec32d063613a470d8737217245540e1830081371fac27485cd013615d4159821b04463ab45f8803d019e097418d8e1b21ba0e6639b91ab0e724752177c5f903ce1c8a12ed0f306620f641838c8881370bbc3f5825d2176070c2fa809b161e011418087710fee21fa177c25d1e06026a12ec0452176456c12e8b0f073109763f5825d0c8a026c85d82e522d2136c30482ee89b7456c02281c306021dc45878ebf21c50b963a891aa84bb1fac85d915b01362c3c12e867b038618140228f0b0a0e0c0400387710a410976143849909d20c6c196916909b60b9412e44db8c8a173430f879f2172455212ec2870c8a0bcc304880d0036097204dc7eb0fbe136c1658fcb013626a226dd0bb161e01148ad890b008a42ec322915b161e3b3426d838702621f7e3f587df0c7e0b2c7e589a90c360bca4d4c51b1efd1f7e14390bb161e1f7c83488748fbf191485d915b050e2c3c0228ecd09b7136c3ef85d910e9267e2ba82b30436267c4d447eb845a1faa4dac4111f3526be135893e828710440a18c489357312c208814382863bc23f3c54d007a1f9a4d4c54d22be0f624d0c2cb0da51fae2eb89a10a9a1fac4d1c60d0c360bda3f5c7eb0a19268602285d7050e041c2a680c91b79267e63f81e70aea0abc1d1499b850e12ea26dc49309b5255614382ec8fbf174478a873f0de21f7a4a3c897070e0fb6143813281d3100c68383ed01d11fc63f88150831309ac0c490709257173413586e4924b15c44c548f5934a198439f892b124a251c358916e89b730a447a84da90a31504428495392aa122423f895292cf1cfc3788998873b24944ed839d138525564b3839d12a9266656289d0912322444fa499581fa3a1c7f385da9327112433089b6932303f4134498f86f604d21ccc39921c52636068822292df382c68e81c91c55257e2ba822292bb278c22789b284cf42b4133421980622f2c10c445f88fa117c83448f191e21124252443988721b2a15dccc9037e0aea39dc1e711d10936474824d014a07c21ecc73b07b207c2447c8d3089a2d1a2d0c88f0b42113455947d98a821f6487d493f9992440244ccb0f10e91f7e3ef893f12563eb44a9856912d521f643e8ab7089a22624acc4cd089224aa3cfc6450f3d255e2248fac928f251c49b4105820a247a4a8c30912911f8e3f1891c929f30b406545178a2e3df24a6c07700e602840558d98803f007400f84f2920302bc16d86d287f30fe426e4875808a21d246fc90100fa237a488c84902fe2442082c1051535195632a8f80929729ac54c838b150125260cc8bba9287250c88d49478ae2287a2c3c947122d0b3631f82cd0b0d251e2b688fe928b23742b888fe928711fc24488fa92832dac0c28a928247371c0918d0e927f24ac2b8856b1f5a2bc249acb910ace2e1227ec5c509f924ce4b1807d15d1093e12784de925317cc2f78a4c924724340dec30909e505de2c981bd0c6905d60a6817502ee18da15fc2bf0875246e5b4856d15f90fb61f688948fbf170c60585db0d7f1f7c24786bf0e7d148629090e2922b2c3c871490ba0d2438a484c6790cc21c0a46cc59911b124162e291f883d702bc0f5904c90b7216c4c448fd968e405c59f48ef91de2e122c8c0a5014e164247bcaaf23ee2b32478c5ed0be22c8a477c56d162923a68ff821a8fa31e5c0eb87d0918705fc0be8a8c9117230c0c2888a91c722842b688c68f3f17dc3cf48e19cb2349c1ad8e5491b712142458aec91b3171482448c18be217cc51b46db8bda1b6a45fc445166d07de0fb89790ae22c0a42dc56f170900ce0198ea687b7153c1ed47e583f22622202c1650c450f6e0f484aa81ab03541ed8404868711241a187e48fe305dc21f473380fa451a341c7330d06009a3f4d13b12c6112c42d47e58cc221f23f1c567122d0cd6011833487db0fb446047bb917e2b521f6c3ed11411e3e24c8ec48c5f010419a446d8fd21f8c3dd878f0fe21f920c4c46d0b8102fe05f818885df18bc17748cf81aa2efa465c3270805129e2b984a6917f406c56d471d87da2c520f1d02103c62aca1a1ce5f08aa0d0a35fd0010e3910be248842e8a4312442428952896712442428a6288ef0a8c24988bd0966148435f83e3073e11dc0118148917b0b5409446dd84d6))) (q (q (ReplayFast.packedGroup 6 0x17c02285cd0bf209ac1588d2f176e10c4451803d0442088c0f2825f0146081c85f86e50bf209ac33b8d2e840f103409785a10bc21cfc378875d084e0f345a190e281d3033c074832100be096411f8251040e0f64781876e840f033c0748321047e0114274909b161e094c74f820684a7033c12680e884a3033c0748321047e17d412982510386093474f8b0f008a170c18080a10aba3c0c3b3864d07ce3b4c2ce846d025e113c07882770f51094e12882531d3e011458784b121c5081e2f0873f0d621d04781820684a7033c07481c30ee21f9a128c0cf218203a2126c5cd0bee1dc4209833c847f033c02f825901d213a40228f5523aa426c086835109420934258823e849b131c39c80a90aba097211fd15b161e0f9c2cd85c318961e14078826913ea3a344e141ed8bee1dc42099148825b1234224812c831324944ad40e99e16033c02f804501d20c942a081c30cf6096406380070f2903a658784e90b9a03a40c481e3096e1d6c7ae843f0876186428c8c528313062413f81e283132c3c478813f0b3a17442ec8b470fe6264a074c5e10e7e1bc40c4906903da0b3c87186e504d603a2103c5c321c645644de89532286250a0fcc2bb0745068e13582b1127e19d20cec039049905b61908342819f033c1908343019d04b62e1812d0e7e176c2cb90ee825b1bc421c40e98be617bc51340cf81d2175c067804b025a07bc0258575064a3fbc47440cf819e05b436d9069117601140d183e682db067413f804502da068e1e683af008a174c2ee873f0de21ac407985ff20ad04b62ba84670b6d033e074804b0aea01142e680cf08be04b40d141ef85aa1a6a067c12d031241a4067412d8bfe04b20c4c75d04fe06220f6c5c30bc21afc0c440e981d201141e9819d20d22c3c0d1886f20d20f9c2e9868113222cea0d1c3d30311067631e81ef096e227421f418984a2438c4ec80fd21d103a60228189161e03a20c4c045161e09fc0b6cb61027e17442e985d913e6264459e413f8b86177435f83e681d341a407488bb0db60f9a074cb0f019f05b460589f7132a2d0a04dc0b31dd9017e04d80cf00be039e434834d069610fa067c0e700be0b2416582c3019e0bba073c0e700be0b2c16180cf008a07b409f85e10ba2174c586873f17160cfc4f940e780be026c07482e701cd04fe83481f881d303a409f80cf011105de2dd85b50d5504fe143805f05860b1c04d813f0aea0acc10d898f034504fe02f82cb019e03a445d90690586456c022884707cd03a602f82cb019e41a416180450a4215d41598fef0435017e04d8321019e026c02285d701d2062427485410aaa477c785860d0c3642ec0ce844700be0d34394817707ba0dfc09f8006833b155430d860d050e0bc20c4c207019e03a40c486db20d2011412940e9819e41a404d819d01d213a42a0855523be159485d887481d3067406780e90c7e3f2c394906907aa163411f82f318fe0acc44c40e9833a011407483cd203e03ca074c0e90b2e136a103cfcb0c7e090c887419d819e41a404d8045031215042aa8ce90aca438a0c4c09b1dd643e40e3826f01563c3a067c09b0642026c0c482cb10a2062416182cb019e01140ce81eda2b6081c3ae8908833b02d404d418981360c8404d8189242e21420c4c645033a105404d80cf031201142e681ed0aea0acc3cf875d16c2094e1158909040f0f34079844d0192156c81388d283db026c067819d03120114103875d22b62c3c129419da42e19140ce80cf12aa2c3c022875d03d9094e47a86790e0507b6330888e819f026c19081ed0aea026c2aa8045019e0b0c165915b04a6174c1d784da84a71d740fcd15b025a302a067c09b03da15d42aa80cf04a6191436981ed056619142ba85cd0f3e42e404f865108fa011416641ed813601140f682c30596456c587875d1a06302c2cd85d310a22cf425689f283db033c1dc809b008a0624587820703da07e42a0839307aa3f2c8ad84da840f0abc9098c7f20e2435c11980210c8a3f148ec87148313191414382f10c3a21541bc8134819f191404d8045019e0b2c0ce82cb12aa3f2c2e681890a8209cc785859303f106261658fcb0c8a04de12186d2819f191402280cf0aea0acc176822317aa19b4328847d22b6096a074c75d09b6340c29d40cf808a033a02fc8690fb20c947b1805e819f09fc5b08b0f09b502d614380e68137175c04d80b505963f2c06780e91eaa14941a140e9912e0a1c06aceeb21c2445c21e40cfa42e02d6067809b0bae02d412a8bf10aba03544a381890685035606780b504aa175c2ba8bf10566173406a878f0bf203a206ac09b019e02d412a855d0b420a1c06a8387026d07c61968552821b13646348305021902d60f880b5019e3f141778467213507c605a80cf0932191446784de816b026c02285d712b202d41038896816b02d4067c1f10bae0b942ba82b30436088c4cf807709d20cb418d8bf1019e386c1cc42e583e2026c17283310ede0f641a1c41106363bc2198c2e503e2312c8e989ab0206006c1ec42e583e21d5c17290bb05df3d544da905309b10ba64b8844f09990b9614382e483e307c404d85d705d21682176c64505660b0c17942e98aea0acc1118bd51336251a0f8c5d7013642ec2e181f120d22ac444b89ad083e2844143826519de0adc17641f18136256402281f1040f) (ReplayFast.packedGroup 6 0xa340c28a5c89ff14fc8c844f7830e2972144c79109ee0a2452e44f7a2f605f444a44eb8de21ac426dc48f20ad13660d28e9a899f011485a43018b9a17e4180826b176d0fee1fd8a90899b25b4124890e898b15a483944bb836206bc01344b3887a10fc20c87388467088411182331a6512b629f91de807b010c01e8884877f01cc03c83be89532d2c0bf88b288f301142e883e68523120c14844778c8a1182236c1a50d6511862e6843888bf17247ce445b895e124c7c8412588b6117c42740bb8176049222fc24910b1116e124888888a7348c1ab8d24889b02cc77f437d86fa3e8a19ac0150669111e347898d00cd07ae0f5814b214910e62b98e7c885f011439a44278fa220e220fc7fb0ad220da20ac547239212aa1fdc917049225e21f6c2490b15058e192831502c500060008cd71b390f762e683190656140407743cf8b9a16ec2da84eb079d0f6618c80d722be009c0d887ce879f386c267416382c6071a093c31b024d0ee60e18541069a1734828810e875f09bc8074399971a2e5c5b18b1505222e421cac49903010e2e2738460832f3bac1428aad0b7a146c0cb423f81fa08fc3778e78868709341a14387864e017a1b8c41306e10dfe0e0822c86e317dc2e7804321850d9e2a2910486970cb470d417b82f6143219ec5c70b922742198c3190656386a186d1c90a8e380a183c2b1217d056e12c81e90a9e380a019c03302b646aa177c0fd12c50bb68bd80ad015602a403c80751eae1d7c301860f0c220e54909830c85c306ac82542d7849224b20d4c1a918ba23720d4c1a9035a2392169c5cb0ec9097612e884303562132161c26b05620b5c16a86d2856b124458a427f96ee1c7456c41a1834223a2139c49111b509a606a89b484bb06b442240d59f960b2c06a4257a02a27d210ac577042a02f212acc150eb1094e012900884a306d40f6423f82821b6211bc48f13a1054e242848b16a104fe4ed89d113c603dc0a986d8821b02d40f240bd821a02f402f8b02825b1cfc35886bd117102f6086805f017a01140968253027e423c0c880f1046e31a48884237817a04b4129813f00be0114086908f0cc2095411b83e721c6174c22782e10df22df211bc0450b862d9c2f791d507a60f9c25083cf169504fe022810d00be312c27d80f104d104b602280bd021a017c84482c3025a277c4fa85ef008a09747f0844f0df226c2096cf030cc227ba05ec12d008a043402f87130bae170c09f82370eee19842f7823f21c60f9c4c888f70b36174c59783d3069a2c6c05e843e846f01144fa874b078d04fe086805f04a20b0a096c045021a017c38985c304a604b413f9111027e1d3c2cc86e3132208dc1838b30825b01144e6812d046e26c41fd9172846f198459b823713dd083602582b4833b0674442410d821a094c10691e10a7a0bba106c2ed13850436086820d05da017c7de8f0304e60b4a086c20d05da01140f6805f1f7a1984086848505e23fd49028331221a095c47d826b0bf212642e78045082631a482091e301e23edc79a871f1611095e330825709610cc60228661240a235a178c0450ba232ac4fa410d8cc2269439f86bd0d62121419882f11172043450b4331896626744ff9091204d083610690690661083610683311e9e1762198c2ed0662011402f8fbd23c2064407e88f8866301140c189f4841b0bb402283310bfe083440f4331934a1cfc37886b10cc2159c4fa905715c90c1e2cd85c3099218f423b8145071641e474642f1821a10ba176c04509220bb2177c04505810bb62b682c18b860b042cc85971b290b4e78189c6858712a44df40b5858627aa019c0b50ea200cc42a861d097509a623c8190846f03f40c8c2690b2e168c7ca40d780460642009c5f71a56027c2fa83e510ba180c30384df0c1217e411b8c1105ce035c0308013118a12ac1b887910a3a1532164c48118810a462f787a684f30a447aa425b84f241c2105c0cd0415095e24a845a83db01140f6805f0b86096c15982d30b0e095c29e82ed059e0b2435183e70dda166427b42ed8d8e2442169c05f05a63ef48f081ed04b6095c15989e305cb1b1c0bf886a85a707b412d82b300be485c84782cf05a60b942cb90e316d21b1c22988c685cb1c341f342d392361b1c0bf88e2859f1ca478b82cb056618fc88682d3059b45dc17942c98be623aa161c56d13850a862e790dc84b7017c12d825703ee0a848f082bb9fea2372150d08b11ca07dc49681a903c9096e0f6805f04ae096c48b805f03ee423c4f58a450d6609de0d3897884bb22442e989e884b73c5c7e582af18fe41c436382a10b9e195c0838f3d1825095e90b81ed808a07b212ad08d160e1c445b68257098a0f9c22785d304b60b8211fc71113222cda0f6c255047e07b412e91e1124109ce8f0890284bb15b458b425b8df22dfa12ac23f00be2e1a129c05f1f79094639782510dae4212128c6d7166108fe0f6805f1f7a08fc8ca91e111fd08fe58184910ba217b47de83e6841b4784299866083db27ec02f85d718fa27d44d2873f0b8640044e141e5841a23641f340e98e7e1c5c27f40cf889e0d9a02fc05f019e03a40f285cd09d20cb418d81ed0aea253485c8e1b0aaa477c446804b013e228c103c281023907960f280cf01d215d42aa85cd009643cc442803d060e23a20f2c0cf09d203a42ba855523be)) (q (ReplayFast.packedGroup 6 0x79c18c832b055104a6135804513ea17dc15b871b1a5e0cac0e1809c81f727d424b80cf0b9a00fc11b80fb114a04a44f1816913f61aa418641698252278c06787b3030a269c19586dd02d20adc0bf90f910d505a602289f50bee033c38d84191a5d04a64fa803f132e08dc07d88a5092e033c2b985f708b217343d787b109923b144d3838b13f60b444ee857d0afe05a207dc9f50bde21ca067c9eb18f2075c14480fb13e2417c4f580cf13c631e40eb828901f627c427185d3007e274439f87450e2e1bec7d789c309363d744fd85ed0dbe299c4d389db09023bec496804b02520cec12b851483af00fc4e884490bc21cfc38b907b13e903ee1a680cf13c603ec25c89da81f7175c06789e318f20d3407d80db0096269c094c03f13a210fc21e84a1096e16fc4fd89a51f1e0b24086c2b9132d03ee25c89db01f600ce143803281f7485c4fd85d1007e274443580c90bbd033e022803f13a2111424389f51fba0f1a01fc1d7138600fc4f18489017a069402280cf021a27aa067c0cf06420a22067c03f13c6075c4e18045089e17843a3870b01f6033a01fc03f13d63c0c17889fa816b0114655403f816a075c3d9805f09d2312c18d8509007e17dc02280812172336a05ac9f103ae270c05a905b13d60c841a140b593e2174c094849903ae170c3d989db016a017c190831b13661154298886b0bba23543a081af073902d60eb89c3090617c42eb89f10ba602d411783e682530aec4ed8379049a04a44fd8c310e7a39cc39f872503ae0aec4ed89c313e20e4c3a98ce513e90e4e1c084c513e904a602282bb13b6104c0eb840b233604a445e85e102720adc39b89970e7e098c8be437983ae02d415d89db13863c044fd84911fc50aee78189fb03ae270c24180f31fc5075e19389eb093a173c02289f51fba0aec4fd8379134e1aa412d8fcb125a265c2bc81d70352195215dc2bb13c613ec44f80450cc10aee24582bb1fc50e2e0c286e113c50de60c28f0313c50d8e31e863f05310c360c289a68577132418e895c849700e481f422f9ed227e2102c49b20690796125844682b706bc0acc1b1009103a642b8867034e212206dc1b504b2036c1fd8979122e27ac0d3830d02b6316c4bc81a7216e1be42958b3281b708140ac81a901b624b485b90b081b70564102822f035206d412c856f0576269c3d982d703ca0c340ad847d01d226944fd80db0df21e8a15dc159040a3fd215ac49b017908be15d88e4840b01140acc98904b204140da84f902b608bc63e8c5b10b640f40ac82b5091e0c745a241598c021a9435c820502b209ea117c4f9170a262408289f9123e0f4434a81d082c743145b94007863e017c103891f02c6155430283250b9a13a4103831f00be001c18a91490b7e219210fcda51b520724680416382c60c7c02f805d040e08bc10f832115e908be2e685f708320d8c1bc85891f6208ba1bcc4190bee12fc1bc825906b240b21bcc3f5045d0d8e2bc831123d612fc30686390a1a13b48a7421f82c60c7c02f820706c615e4188821f040e0c7c02f8363062215e40b1805d06f218d414082cb020a345471681cd1bfd0de62bc8207063e017c188875b0c7e29221b1c05d06c608bc3c082430b1a0fa421f4363863e017c103816304b20e4c1ea8fcb06420cf41cc422f845e0d8c69b81c91c250d8e0e781cb1a210d6631f82430596443a117ce391a320734702421f9f9609620b1d15f0096477c2ba84e907450176103800d063e017c02e800780ee01cc00385750ded001e030807300ee3354003879680bb003418f805f040e0dbc1928321062a058c02e843f1efa143430686192342087c45a84c2843f3fec3d18f7d0b9a1a4c700839882c7058c192836f06f2003410385cd24020294053828f0772043c2c6821f1f96183430c91a10965058e00681630a1a0dbc7be416386f20ee4006835900b6140c18a836f063e017402f82070b9a2e340b18e01087a10fc0df840d0942130c188822e86b31a3c006831f00be081c192920101a20d6433d8363134604146ff8e150fca35ca1b1c50d1efe0f3a1acc04b12bd08be5c88b1507162d8a087c01b0042043a10fc50d064a48040508c2c840f17943219191220a044a0a5c2071f563f640a5420781da314421d404d809a0a220eecc19182e187a0c7c0451f1d06368af854521e504460d781b1129d011e425817f1225002e1958575008e0c6418f800b077600c433584ab05120d8c336400b8c12002c031878b014a0fc410f400b8bee16d42fa84ab02220e0469583b1074a002c33583e306b2149c3dd866e8223081c04f40478bf23fbc30485f70aea07cc2848221075200a41dd8bcb013e189c3328625031e101415b8111031a077466286230ab208bc023852c854b171c152453b8dea1692033c59100cd114e470845306ca0d7c729453982aa35f2177c2ef125d14860da8c7109f3239c27c91cb215624ba27cc919239625ea27bc53912f913d660d87888093173402444a583aa158a144c9b309ee0a2456c84f5017a069427c85c3094a1484299c60115ee0f9a290c4f5155215a456a44f585122b6427a8ab3091e03f436b8ac3093613dc7ae8adb134a1cfc35886f11fc913de144804515b113d627a8327159513d614484f5011e2b6456d80450ba232ac56a42898bce0a24561852109ee2252290c2891586) (ReplayFast.packedGroup 6 0x29411a8f19010a089406d4035a32e10741378023002a0cd406b91f5006a0a9c697438d834a0b121bdcd2f22a10b161378023002a008400d8101232e0afc1f2918b22a20d3401a42938b9a0cc4331417b863e44240bd8cf1241620f420f805d058a1da4030805f034a0f9c2e9829286b30e344f14325a1d6420c0c542458e5218fc200417b8bea173418a83251c3605ec1228325062a386c2fa85cd07be037a122c245000e06fc1b684c3087d09162fa837b06b20c8419283151c360f8c3d1824486f70c9418a8e1b0b9a13a44324245a2120c5418f80a7073e02941908ffb0bea173465c86d3048a33248e1805f000e184485e840d16be45b41bd82850d9a180414786f50d7204bc078842d13a63e1c515435987a2001c2a0835887c70fc416a85f50b9a0f8c19283151c36037c70082b722120c847fd87a3063e3a7c1fa804b0aea06bc10d805f03aa45b43a786bb13f22e6452843f585aa1734192831507c6380474f831f21720fc416582b722120c847fd87a307a2017c4c2810505023a3c4a58e2687e30b542fa85cd07c62b7419283151c020b2c15b910907e212ec12c43f1848e0c847fd87a3063e017c460916d1d1e2a6a1f1c50507bf1404003435986b23f2a1ebc2430b190f4619283151c3617d42e6817b8a161424282819302f501762e6834d0a820c7c0878315064a070c02e8eb91e1e43ec050840685ef307417b43cf919214bc46342a7854e0f1e00991548753106433b40858106021402583a886cb0d9414443b986be0a220aac15523450e9622782888747227490d439d8c0213f435c86ce871b1a1451e41558042006c2d4833480eb01cc6c4807502aa37ca171c59d03ad091625f838d08f6183c48091eb20b209140a4858d113a404a0dbc48f01fa06ac13d81b70a761ada11fc2e3047d0d8e29f8362873317dc14091788727159c23c438b8566002c25342278e2e06ac6354047808e063e1c988dd11ca063c489848b044e03c448f9181120e01140c88ff5071625121c9c381044e03c4472818f12260acc0bf884b051a247c36387df008a13ba1c5c327122d089e1c58c69044e247c022838b1eee243c2f8818f11ca244c24580bd231e069419d422787260e2c0c785e711e605f4425828b044e31a43af89b487270e4c023891e8727063c1c9853d11d60e2c47289130732113c1448321017a161c2364399831e14f447280450be6438c2f085870e7e136402f43939eee0e2e4728047123e063c48986d7120d011e1c0828d008d0e060c78913030a23ca023c18f008d043e00a810e85db0a2c176437f8b9e1e3a18bc4e909590c2e04089f8858b229c3d142a786160f7c289874c82ef16bc0bb421986f60862114c3550fd1063e5338229120e063c162422991ca063c490863d121e07640ed88ea83b303f4207814106c24614876418f921e0764479818f11d6050415c88e521da03c407e8c4b120d063e1bf891f06321cfc35886f111ca063c25091d509b6241a0c7c90f090a09ac1bf891f06320114330818f056e08a416482a7062e241a114c04b04510dfe8bd884b06fe07664728393070207644838f0308b62484487848507150766247845b121e0e4c1c080fd03b20e2c49041d9a2622eb40ec88ea87271f8c1cc8393045e08a21ccc49b231d0e4e48e8229001646321c5c5c90d961cfc18c85e7123d0e062f685f112423c04487437f82fa23ca1bcc32701b50d8e2fc84e90b9a15d48af82bb04d61a0a1a1c60f0c060dfa19dc5c30a650c6602289a4862f217c0078c4a861b15a474542c38c760b0a178c5cd1ec1055e0ab892085cb2e5c15c8a9a85a328bc87142078a8a081a15ec49b0cb90a9607e82a48577010c28642998a7237a2149c8110f5a1fd43e384830d6509766898e15039237da12bce2f1c1e07246904169892203ee2b8864c81d3097407440f7862e1cc2067c48f1329020602289f5010203dc4cb803f13a203ec4ed8481081e033c1b1814102d2177439f86bd0dfe2ff423185570942436414d4169914a020400889e30532012c17240cf810200fc4e880fb13b612042f890e307ce00443c34081807e274407d89db090217c44fd808113ea229423c408193f600fc4e880cf010215e412b82bd089221a4144408193f601144d2873d1ce603ec4ed91db13c6012c15d89fb01f610bc15b809f02d2020414942bd81f600fc4b38c3082d303dc06785cd02d210e432282d085770e04149c9fb0ba203dc4cb80fb13b600fc4e8814117fa1c043a081d7808a177207bc0f713e904fe18f805e81ef0a4c157803f03ae1e1c4f1804513a203ec4ed85e10e7e1bc437f80f7027e032436389fa85270a640ebc045007e03ec06781d70aea0ac415d89fb134a1cfc37882bd052605a44cc42bd81f6276c01f89d10902033c0eb857505620aec4fd80450ba20f5a15dc04501f6276c2f880cf0b9a00fc4e880110cfa177414982a9a39a1cfa0ebc045007e274407d89db090217c445281d6845f173415e40fb845e27d42f780fb01e6011401f89d1138612343c390e2845f27d42f780fb01e6011401f89d1138612340ebc66107ce00444fd4169819e00fc4e8844902530c7c14440fb807e03ec5338786809317dc135907118fe051c0f3832b009103ee01f80cf01f608dc4fa85ef008a125c2e687b321c6229432e836313f60ac413581290242)))) (q (q (q (ReplayFast.packedGroup 6 0x50a080c0c700da01c40358101103a00644048bfd0e0e1a340af4101820204ac41141438f121ec2095c83b0c82031c038806f02561cb439586c50e0a050c0ce81a1090a3fc20d0c0c71076172c06a806d00e201bc3ea880f18ae31543df847d092219743f7419d818e20642ba883b0c8204ac39587050e5a1b142e580d500da01c45fe88050932309c0d1417997fa20120a1c06d00e2204c5fe8019100104ae4318835107601c4037900309fe20c2091cc3b103104060c2817881bb0ed43cd40c781ba20fc063883b1e02040451e82d508e1040641d863b018e035408087b9030e050a080c48b17fe20ec31d85cb0562309c85f846b20b1031e06e80c70246040463480f10255040678089e321220402091c0c700da01ac0918f0113c60674594412381ba01b4035880902461b0c345815f8f121eda091c0dd0245031e06e818508b20354036806b018e122c3cd8c210d861a2c3c4815f21221f4a0cec4f5184105ae249903481bb20d406e80d502d606740d041a380da01bc3e68c570fb90686036806f0f32315c3cd419d82d6037461087cc82d70374038806f0d821c24632900310621ec43e6882b107601b40378575233e069480340dd82f205ac41a82b1030a1fe441d819901ba01c403788230922124c62a8651105506663208822830315a43fc417981aa1f720b5c0d50fba20ec24b80dd056215dc81a888681f303e459441439eae1daa097c06d00de0a046ec412b82021eda091cc210f6d037606e8c3e82072ff437e87888203311c61040d58bce20ea063c7d50fc23c043eb40a58bae036a050c5d7008a3fd41854073850e035201ec453051100e61318eb30615007e7a88222803709ec1854003800603bc00d84110b9e254200cc00301de006c7aa91d507ca0064116834f003e180c2fa85f70026454c42e8f2d096a0eec26e401f8822173c0cc8d2d17ba324200cd1d51eaa0f9400180ef003610442e7831d052a0d1c4a486030bea16d42fb86070026454c0818434800703bc052841100720a548e480a50006007c05e8f550606104401c8295007a173c00d80ef00322e341b7836b06da23bc02584ab04f23ca414380a10c1a46a48498905128100f65ca81a3125100e600f80031eaa03bc48691a30c960c0c0808409004d007e208831d0aee281c194812280330074039801f02d61702001c0030032031c0018019063a03bc00d804b0822173c30c8607092a3ca401e88250df206f200cc31d01de006c02584110b9e312418987ed0c32181c1918007115e1d0c0504003800603bc052801b0822173c8b483db0255000e07780a50a9600642088a0701de029400180390096181422384aa807303bc00d85cf12463ca200cc0ef003215dc30c842a803303bc00d804b0822173c0918017003200e4442816b213613cc9088f548257484421e4123809622bc077801b082210f421d830307ca452c19981230c0617d42fb801322a6086c11e885d02f20fe2091c4110b9e00d47db411d8082030a01ec03d033903be190801b01de119c79440ef8c0e0c842da800b0bee17d4301801b08221fb418d90b9013e03bc21e83510876004c081c85d049e3cb207bc11d1df2018a077c41101ed029620880a506360c8407786031f9a03de779843c81df029400d841101d334bc0b640a58bce10442e780a501d23d5c1768603033e0602074c0a51892031e8f180c3806a040a052c01b009610442e786190c1e181c24e85e51e520c2428b80a189e6252401ec0170341006e01e826d04de0284039801a814300f4137826d009602946258103072a0284055803324290296208803d04da09bc05280c704d609b413780c30c961dc405580a90142012c20889b5052a3ab412f863f1341031e137826d04d616e4025857503e20c8444280a900c21dc428480751162179c063828704d1031e3b7877d02fe209a061c04b093a15dc07b83271a5a221201ec26d04d6012c8f18619007902962148026803712f40134015835225e2003c01b000e107401a8295002a172c0978142802b107414a8015006a0ebc06e87a480370dbc8cb4015806a029400a80210036008c2e683df01dd029601a8023002a006c01085cd0185001e20e8295000e0b1c01081c6800f00d420e8295232e0db41b7826f002a008487c81c71992029411a80bb008e001c5ee83cf010a2a2407483aa800f00d40118015003600842e68007018714140774035883a008401a80c7232e0a541b7836d025646440dc8645020e0c741908433049e2f740f680c309f24724708812311a106e6063919706da04ac8c8841d052a00d40a1c26f0042453c416412b818e465c1b7841d052a00d408385cf0642044c2f384150f490396461888a818f00d401180150036008403280c70c5e468c8cb82bf07ca0394009851322a903962e79197093a050c20e826f2421031e2e68035002a0194137801b0042041c1939197057e119c82983c7086100d601180150036008408082a7018e3b3419a80e5037204ac01a82be83731074137802118be0dea072c01500360084149800b17f5031e063919706de03942e6850515ba0e6408e40e5804200540dc80c7a32e0db4882801b0042005406380e5058a0a1c0038224854f008400d80230202039400a81a5071a04ac1458287232e0afc01a80c706da001c0d280150042089614081c71992) (ReplayFast.packedGroup 6 0x16e1a6805d0096016c2e68575027e043c18a88b10975017602285e103ae174c4d285d7018a01740628045134a031c5338b6509022d1a063c0c5008a2694866808103ae165c2e1864d1da6031402281d70b3a26942eb898b218e063a062c1d70022016c02285e10bae078c0bd80da818700440eb405d93ca1a744b2805d014222fc061405b818e0a1c06280450bc2075c2e989a50bae01cc4f2869d069a0a5421f91970832106c870885d03863ae402d89750265031e062804501121782062c033008a269490b888f0bc1030e5b680a112ed02662e781ba80473b4c3a08022812f0cec2cb85a31d1100260048c80812b14247044093a3a6030a046c775038d022e31d85f50b960e8a02cc37d0c3a0792007cb65001e2d8c144805913b643545ad910916b2243c0ed8a3502ba1b8404940598bce2d4453f863b1d56061c14588b6801f016400740718dae2c7a02cd21716a205fc03988b6801f01c404589db146a0a2402c8785001e02545ac808d13b5025602f81a5012d003e3c2809300be06941908045001d016651a89db012a024c02f81a500b2025e34286b90e92075a04acaf316a2122435981a500be2d64046d1e10701022e038812913b628d403f8265008a006458f86d701fa1542038c07102522d6402281db16ba159c0a982c080ff011403f407180e20a24052805f034a0b54135896d15e629fc2b8817b0f0a0a8c0eb873f0d3e2fec2668201055901fe4ed896d1fea2d62038c28900e2076c0228b5916a22bcc1c18019163d01c60ed817a80df2d3c36b8b1c80db003c1938068801f177439f86b10d0a003c5114069808a177439f86b10d0a28cc19f8a1680b31e140bd400f81fa1b5c13d814519a100160188d7d0aba028c05b80d301a23934716806d00de016403880691ca213446be8299001e052c22c8e4707860eb400286e707e5001661986670722001403f407180620362037c0311afa3c84062406d9c8615740698e4d1ca201ae1ab828880d307cc0fd8f071e26383202ac01f0d59014602885468093112c1444029938a01f4497402385c609d2004c009018e011441a8c650e4e1c3c7eb4009906a002406380230e4e1d0418c883e8047031c02482df0012008c418806d00e220ac41f83190e7e1af437f81a30bf209ac697841910322ff44468804804701c40379003107d0026036806f00121cfc35e8023056e0b5414d87cc8047008c41880090e7e1c9435e804900aa037401485790c6a18f44434055804620c4004873f0e4a1a7c3448049106a1ec40ce812b09ce1e4c31982b10796221a014c07100de057a011c0090e7e008c41586bd00520154034826b0ca501a62fa826b1a5e103437f806d00e201a4250846f08d22062034cfbf110e012202ac0c700920b7c2eb8101051e3fbc036806b00de0152014c5cd0d7a17d4036806b00de0b5416c8101005234bc0b0827d00ab35ac6ec824b0d1e341a014c2d905b60b540148419020500a6063804905be175c036806f070e105c793828f1bb1008e004873f0bea008c135802900aa12fc7e18781205d015637f806d00e205e440c40298b9e3d5420892108047008c06380090e7e1af4035806f024600a40778387064e442c0458d6e805317342fa84e915ba00a403481030f4612fc7e186e517fe0d3c70d82bb0a3218e416d829f029204ba014cf010051008e004873f07a6008c014cf5d0932076c0814023818e008c01483a5104100a606383d30bea01a42e684e915ba0154077834321360e1c88586d1005101560f180c6801317d4063804503ae17842e9883101aa0f4c004826b0046015444681e280ab031c14488211cde1e0a011c0c702f61be441084450ffd0026063804905be075c2e988310bae02340048099012a025c036806f1fde070c0c08055004637646ed828f068a370408c8f848047008c305814280ab031c022807100de34ac02a8e208303031c0eb85d3038a20c20a1c10f0fe100a6036807100d601bc6ad80291bb9008e063804503ae174c41883410bea01c403786d101d6465c011841d1a560d3463d8ebd1c4103560638f01175a0a8c7ae81db029a0ad4795812e8093012406385d710561ec406a81ab031d035606380491056011406a88348093050c02480c70632075c008883e8287011c02480c7104639bc2cf828900ba20c2024c7dd0e7e1c94024886282471eac61087c482071bfc35e806d00e2040c0918c210285048e37f86bd0f7a3084081404983321cfc39286ff0d621a7c34487b1106a06743c98049034a01b4038806b00de1e2413a88050b4e1584193818080930abc2fc80c700d201b4038805f08ee0b3c411883f0092048a0cec0c70bae01ac037856b0406069c0c741998f9a1cfc35e8c210102031a0afc4e70ac5050e5fe87be820701b4038879d17fa1e82080c86b184221ea06ec9f518421f2206acf8106723192063c0d50fba0374063879281bb03743d881a7008d03763d880dd01eb092402340dd907601ac03781ff0d423b4c13d818501ea06647ab8778818f00640a180d501ba050c06380d50202040c59481850fa5040e081880b0faa061c3b9410190761354080410380da01c40358102828704047a781011e0620ec080806d00e204ac3438ed70d76050c5fe84650f3a1284610903b05aa1ef20a1c101018e1e8461081db0f7d04ae402806d00d6)) (q (ReplayFast.packedGroup 6 0x1e4468886b008e04540088f4b0e8a1a4434b81d103a606ac05f86d7115101e630a86170c16184c08f811b179e2ea40ee405d8b96003c2e685b100b9018600785cd0b9616c4659805d852a07a2004c235001e17342e58bb104be34cc05b80c705120bfc0f48ce1212a32cc292828f050233cc08c8cc1186e0f241188008801f17342e585470b9a172c8e480ab19660b9c030860b001e477403c400f815601840568cb305ce01743059177001e01e2056c5cd0b961482055c05d0b9a172c8e48f7b19660a3c08c8c370156059408a8ec10cbe02b411c92251a66084c0798bcf17ea0d543b640ad8c160a0431a40ab8b9617348e4806100f3172c2c4831119e501de5c0857b170d01862e780cf008a162467985cf019e23f42e580110e7e13ac185405d8c2a17342d986170b96173c03b8079015602b40308cdf0efe2e946428cd90b1a333c6798559105e20e440189f50f96205441485d304ca0172079c289043a4252068c48f05490176207805c819f004439f86b10de2034406784db13e9033e04480cf00221cfc3d1889a819f011404480f301a20204067817b20410346044800501a103ce0408b33011201143d186d701fa2d9c7f5819081cf1b5c51e40dda2de28f204bc6cb0bf617bc04b89f480b7016c49b40d99d3e432a044c0110e7e1ac478085c303b63a7c37080bd034a01d47a786ca80eb03cc342855a80bb12042d54005a42e0012028c5d700be01448ef400580ea001402e82f10d3203bc24f407580ea017415986c680eb0b2c31f91dd000a05ec02e838b008a0acc2ba8893048a22bc284807480bb001434c808900ba3a7c1658fcb242e05ec2b9832701b20a1c0cb40d98f4601142eb889321c60c9418540d582c61114875408f8892033a044d2170d3201745878e9f04e6170c7cb801080bb00142e6825a801f18dc1f48634800b004439f86b100ba1ca47e583d50c7e0b2c90b80dd0d3218840028355001e17c42e182f30566022485b91148113083c1ac405d859618fc8ee863f0c6a161402e82b3059a3ab46968215115d0176044861d0c3642dc34c8621000a0d5400785f10b86094402e83bf00220c741fe80d880bb094485b863f0c6a161434c8621000a0d5400785f10b8604ec18e87a30d961cfc02e4089a16e18fc31a8585011e094406e86990c4200141aa800f0be204ec18e80810d320044363873f011203243588f8701a903663d18f96811f18fc66a82f2800b485c7e587810c7e1a648dc80dd02ea023c00887470e163c5c25082cb008a3fbc06c82871c8600140b98d1f147a28bc1ad835f09a5037616790ba81b3023c25181751fde011452b8a3d02fe21ea06ac04505a1034e175845e812f011404b40cb8be22e82061c09d0e7e00443b0826b056217e42ba8307102e0aac15b81d50196030c23e87a3206a1092065c81704d6027439f80110bf215d469780cb0a7e2d12065c0e718a5030e1e688fd168e18b465a85950b321d8c59c409d856215d4061809d01960c1c40b82b7168617e4068816b079a23f47fd80d30d9610bc2ec40d18c5229d2065c0cb03aa027406182b10bf215d4068805f01aa138406c8b4301a605ac3d18b2901ba27d42e483cd226d03765a183cd0e4a1b2c2af85c9139e15ec4ea40d981a2017c06182c301a50356495809c81a302740a380cb03ce09ac88685f902b1032e04e826b221a17e4155814702b60484158857504360884226820a813b02740d8805f0195027604e80cba1d20ac42fc857501a60f34068903508fa032a069cae916823fec80040d18f46032e19e86ca813b0274282805e813b09ac88685f90b9a027402f81af01bd027606187250dfe0ac4135910d0bf215d42e685c1019617240698ae9168217bc0688b2108420274088873a81a709ac88685f90b9a063406f40d18ad21d52065c5cd0bf2170420689d31372273c4fa818d09ce032c4e48e7b061a04e443840c3a21a0294061836313a5030e05285c9018606c418b8ae920022d02061c5f904d6070c274910d0b9a1a0a052c1c309d209ac88685f90b9a034406f40a1961e025a02dc56b149500fe24d800b045d008e008873f008a170c36586610be22d92008c04503ae174c4d280110032016c7818023130227cc7fa816d16fd008e008805b1e06006402289a51316008c008805b1e0601144d2803f1fea2e1a011c01100b63c0c02289a5064e0e1c12681a516ca004402d8f03003201144d28485004624c40c480968047004402d8f03007e075c2cb8045134a170c01180fb162d016e02289a500b62de40508011008a178422786f90511028602d8011003201142f081d70ba626944c08b710142113c5bf832115a5016e052805b002200642e7825b147a075c2e1859b0d32051478b84a102c619ca052c05b0022006402285e1089e0a240bd831d04a1016e008803f008a1784008805b070e06940bd832700320f4c13982e9012d016e0088019014900460618011008a1784069805b03c5034e02285e101861e8c04080d3088a2da402285e1088a175c0c782e116e5034e04087a3166601142eb818f018b0b8459f4011818a075c00881d70ba6011438c85e08187030c062c1d70ba601144d28b8f008a17844d280c5168e112414440d183620cac02f40c7869a47ba062c081018a016c02289a50bae063c36491e0818b016c02289a5170d) (ReplayFast.packedGroup 6 0x4439f8045044e011a08ac4730055043e0678b86820709bc8a8410181fa43b2076c0c301c3006459940c382020ac413580ef01c20d540818b2901862cec27380ed168a011400880cf0ba61cfc3a2873d168e23f439286fb1ce61cd4130851523b60adc2b4829d094a0482076c0ef02062ca42f38a7506ce0452061d10d04d617e469781c3014a0c7c5a28f0f0c6203b4061410381de0f145a280a501de2cec158826b168a0044067873f0e7a2d1c3928e7309820982070c10101de15d415885f9067a040c0708b3b021e2d1402280cf168e23f4088c735056e1a6a087c0e3040a05ac5a38ae7052200aa070c575221a0ac42fc80a5168a08140704103820203bc08185ef221a043c1b18b2914ea03ec0888115830e22b2088c26b05164542087cb290f460ac42fc8b45008a004405280cf03c6438c39e8b4711fa191c1e68e7323b60fbc015410381de4434158826b0bce2d1400880a5000a1cfc39e8b3b0a9a2d1c3928e7304c20f641e640fb8aea0ac407d4101970203bc59f40fb835e079c63f81f880f315dc24d807881e7299c01540e39faa12dc3ad82f5087d03862ba84e90a7e457c15d830081bf3c04015400980120d0a06cc0090381031e004879e8183002418440bf80123aea05cc0090cf902de00486a8816b002406f40ad80120be2055c0092291024e00491c2810f002456e407f801213c203dc0090dd501e60048ec480e300240cf406f8012187a036c0090b8101a687586ca80c30a2422480cf168d014e24b802a806f0c6c1a5402d88a20a22015c03716c600ac8bd802c805700ac45b403793b6004401b80530e7d00de4ed8037064e0184016802b017a06c40d7881b024e22da030c327017a0694008873f0e821ac413a85a30b8625b40b48af280bb006406d402b805605f453f405389d62c7a020c093189500de00c807e805b00ac53f818516a100ae0158b5100ba276c01685e716c6004439f86d5008200dc7a080d88083017402089db005a179c5b1800516ca174405a805312d1017602e864513b600b42f38b63000a2d942fc82af08c2018202ec9db005a179c5b180110e7e1ac40028b650ba202f40d2827500d2098c1578c7f032a2fec0f54041808200b42f38b63000a2d942f680110e821b544b5816915e101064ed802d0bce2d8c008873f0d6200145b2805d0081014e008873f0d62133c029406192da133c5ac405d8012126c2b9896d031e0be48a18a3480a71dec518404192d6133c5ab403b80120af2016c0190056179c5b18b5113b63d0458f8033210622da015c5e716c6020426485e716c600140158153004500ae26485e716c600145b280110e7e17fc015802d003200dc01d8a3312d61c845ab403b8bfe17b41c9909c806f179c5b1800516ca1744022806d005f06941c3402d8bce01c45b1402b8bce2d8c0028b650bda09ac15787df07d626bc8818019014a01bc1c984a8801f39fc7354009801e00242d88456801f00242e685cf0b6200dc3e1843c801300242e686170b96184c0078547239233245e78ca3005600b4638821b03922372016c0090b9a185c3098193007500ae2e681f3036a00246518c7103ea321200fc30b008e06a413b400fa3de003c00f851d179e011c0e4802b18e1003e00f850f001e00246518c9b1772147428d8c93194e00bc5f18c8b0502323c612823102e2021c016402f801200ac2e686170c16172c309807b04460bdc06d401f8056002400f8bb90b9631640e6818e805b210464b401f805a073c00f402d808e072c5d9802b8086368200fc5cb031d003e00780410a52014c1b591f0801f003c030805d003e0104029836b00f20d5400483a707ee0eec055802b192631640e68116805702ac0e7802d18c62f7c01580e0805b00b4060865b0cce00bc5f486e90a1e14442c68bf880c301740298355003e002403083a707620eec6338c97015a2fb2030c04100a60dac29491f1001f17342e7816f00ba007c00486170b96184c1118975017a018462c8be3180a24cc014800f05dd018600f80bd0c26002430b82230b9a172c03084f917bd018602081cf003e02f42e588de80bb007c02e8bc510820ec403040798a5216bc121852723d90176020805306d614a48f8805d003e01865d9800917722e9c0fd86130c2e088c2e685cf02de172c4ba80bd05de2eaa02ec05306d62f0417d80bf003e2ecc0048bb906aa01041d383bb174e00bc3348f0d190e46cc5e9850f07ad014e03c804180ba02e405b805d003e0104030837700a503060e4918280a70d540048ca318e233340e480c1005a014c32c8f25236646b466c406186d60172020c05d06d602dc02e8355003e002430a86170c16184c0638ca318e233340e480c1005a038c07081dd19b2010403040c78a1e0dca05fc5b11e9102de2e585cd179e151c063805d803e17342e5854f179e31c4673805d016d02e61bb8ce6816f0a2400485cd0c2e172c2e7861306be324c19783bb03920e9c1118be903f6099c08c822880bb185430b860b0c26017402080e303b902b60e48255005d02ae00480c101722f8a01dc03b036901e62e685cb03d101862e685cf060a0ec419b405d8b9a173c1b587c2803f010c00485cd0c2e173c30981b504a62f9419b83bb003d003e0d689ec8013003c2d883c100120b7c12385cd0b96173c03082e7050e01746608c3702ce))) (q (q (ReplayFast.packedGroup 6 0x2424e80191e16006400f8009093a00640678003027e17c424c847d0c3a00a40af8050805340f42f8802900aa09ac8388ec903aa013c04440558be228f402e805f1aca05fc090828700aa0fb404e4029819e05046ac86b30051002662480db023a04bc7ab8f55220a0db400440db81b6006407080ed005e049c082800281b33d54181892701ee036206dc019189204743ef80da81bf17b42f880df00c10596022830b007e03420b0c04d008d01f60b08e4480bb017403e805e829b0f840a641639af238a40fd8e08820b139408284fc82c3392c22e8de482bf17141ce41538642232a09cc153008d00ae09c802a82bb04ec08a415b86b60a220acc35d0511054e29a828882a30da4144414f88860a220a6c4590741052e22c814c829311640a8414788b2053a015c475005505161cd802a828712bc015413f892a00aa09dc419005504ce2fb802a81f7070c07d412f851a0bb2096ccdd098d04ae1208092825313a400840d981b208b2093c127090a00aa093c12909f6049a094c48f0089049e2458068824700c40f040b9897e00aa047c5770171022604781850111000e0018b848053000c01441218006234208fc00305c9039600180e4822f000c1c2411180062e32087c003084d0416001912e8207000c7ff40ef800609fa076c0031251039e001898481c3000c42d40dd8006041206ac0031491033e00182108197000c2d640c780062e52061c003162102f60018934815b000c75840a580061ed2050c003107902760018a0a812f000c54d408f800629aa044c00315fd0206001878c80ef000c3cb406980062dda030c003172d017e0018a2080bb000c49c405b8006294202ac00311d90146001892e808b000c5a2403f800645b2017c0031721008e0018988803701dc5be40118bf209ac036400f806219c402a400592fe092454a4003800a006c028800f00060e1c0d2802f011e456c07780110e7e1ac402285c306e20d64015847f007e0204330868500b5000e028800f01de0144001805d001d000e0018005003621dc034805f1626008a02fc06100a1000e028805f0bf2000c04b405f800a2d84008873f0d62014400d800f008a0e1c0d2835901120c9c02f4097a17600ba034c05101de003a028c02f001e0144034808f814a42ea034c02f0456014600d80110e7e1ac40408051012e111406e405180221cfc00d87a3000a456c2e18069001e1b2c1e6857501021ac451488070d0a3e1c0d280f1019201447bf81c307b90146017800f011e014204bd01f0101023e143817680eb0084081403fa19a1b2a017c03f00221cfc35885d7000a006c007830b013a023c504802f012e29d202fc05f034a01d204ec005001e175c18580110e7e1af43588097013a22e40178b46813b0014007801b007e023c0654097800a003c00d803f011e175c18584230b02033c073408f8bae0c2c08b82b1014a03b42118581008a1b5c28f8110807f175c00d803f0616023c06a901f21d5023e01f8061161d00fe022803f0036198404787a3014209ca047c01b0f460186193800e807f006c008873f0d62001400780470b8643340ab803f017a1b2c19387a2807f4334008873f0b86017c0d2809700be0694315803f162d006e04e800f064e001400d800f011e433404e80470b8602b4030873f0d621b2c05ec5a30bde261c86389f680c301142f0831f00c102b6056873f002102b62fe90cd239a2d1a047c09d001e03bc00285d70036011418f82890616023c5a3409d800a004439f801b162e2e4c19f89fa807f004439f869f0e65006e02285ed0ba2006c533803f161e12c41f3403f801e0c7c00d8289001e299c0158045134a1cfc378832712ae01148758f410cc1006e02289a50e7e1ac40078575013a00fc02f81a5017a17e4056837f08fa006c02283cd0cc102f6007809d007e017c0d285750566031c02289a50e7e1ac42f6807500be069404084b10675027604e8045134a1cfc37886b1010202f42ff80c3019e2e8c7f240cf808a40aa061c00f010201144d2873f0d7a1ac4061800f0ab60c9c51440bd801e020404e8045134a1cfc35e86b1017a030c065c0ef1451030e01788b914e902f62f680450552269204ec00f022e030c040809d001e01140478128813b01144d2873f0d62017c0d280bd05120c8404e801b8bae006c07e830a817b011408b8081011e030a050c00f01de01761b88386801f02f402e800f000a028205ec00f008a017485b866080bb122c242802b00ba045c27d8b68814300443a081170e22170c27b864c80bb011408b805d0142123c330810e8143045c599405da16e003e0078019022e043a007c045134a1cfc0078019022e2cc427589f4801f001408b8711008a175c02e800f01420a24185808f01d9028608b8045134a1cfc00c80ed10f23ef41fe826b056203cc16484a109ad003e08b8a4500ba012c08b8045134a1cfc35885d70b860c2c050900122de3e1c3228b03166603c400740a1822e175c185812d152102264d286a70e7d017602e85d701121b5c1854089822e038202ec11716d1001606780890bae001402e4089819e006406580cf070e069405e83710056022402289e3090a0282065c327019d02f6067801900221d0406785c3017a00ac06590b7064e2c3a05ec0cf000a175c1b883790179046e859802a805f00bc34241178102) (ReplayFast.packedGroup 6 0xd4c05880090042026c86780fb075200bc041806302120002009c0190012005c03190f30ae608ec0c9819b00be06fc03b8011010e137400d801921e615cc11d805f00ca011c00b80210012018c0c9819b037e01dc008808902120a0401e8025002619b4020843f052e02ec057820910f5004e21e813b002600b40a788ac80272de451e801f057201c2008c5890046002c0298047002621b412b896f04ba23f400881f5029e25ca032c009002e018c032806f804601ba032d0f30ae608ec02f8087011226bc30e84df005100660198009003a06fc14084c30129004600583651a2900260048017003200441ba8023006612ca00cc0270012005c008c08900c9002600380090386152400b8021001200442848019010e042c09a80470192087a00cc0a30032014c140807a80df04d4014401180120064066800703fa1424283805b0562425a004c009000e43ca004c043004202f400b8019003a30b43e78611001204ec00840198032001c0c982fc803300940e180a30042007400b80070a9230b405385f5010200cc0558089021204ec0a48019099643cc052806f077a000200cc1c3014e17d404080990806006405283b700dd029e0e180a7004a02641a984b2803f007c05f4099800e026424d90f28133001c87983ff013102fe51e89e3061e2ca205ec00703f900662b985488007038c00140058032001205cc3c50005022e04580028137006404d405980b2000a05bc01907f502d600c844c815f006409240ada192000a054c2d30005029600c820c8123006404840a1803234ca04ec0191d4102667d18002812f43540014095a076000a047cfd5000502367e9800281130a2c00140878bc6000a040c63b000501fe00c8a7480fb006416e407980322a4203bc01904bd01ce00c888880e30064441406980322a5a030c0191529017e29f800280bb150c001405b8032096202ac5450005014e755800280a3006449d404f803224f2022c0191539010e2f28002808301c4046403f840e000a01dc18710d500e68c88002806f00644d340278bd2000a005c0030bd2002c023401b809600d2005c003004e382400585450ebe19242c48e4f003606ac4304035803207e2013c003001615146968bdd04a6010c0c9802680671d7c001400b8006006400590c91d56183430880330062003c11980030032002c86480331d561834308800f1c1200c43c88e4904b2083c0b1814f000e2582007c00f036900ce001800b0bd2392468d83b90a3a38fa005c0031c9232bc0198c73006a346c0a88e4d1d2e02c41f28eab0c1e057403e91bb083a03ac0054035806615740538e968067392471f83b91a3600c40018e4902b20ee468d875f1af2157400c8e4d179638a42c885491c9e025428481fb199208640ab9113130500ae01587a3090a03ca015c02b1666006453a802f02fa22b2017c003040e0a2c86480d70a6d00ae0158b2913a2011c00191910a520312015c019030a29d2014c0190225008e3c88002803f03e44f140198bce000a005c0c1017e3bc2001c007003e002c0018061059e0062001c6210016000c00c400b8616016c02285f300160d2200fc30b003e07cc04b81270016040c814805b015a000c01a808f0045007e1858103024e002c8148032801700fc05e830b003e0114081800b081e00a402d814106c2040406a84a1056e3efc08f40298186007c04b803900470614034400b8186012c005801f00a604ec328802300b6000c09481ee804704ec0228037023e191c08081430055007e061830b008a007c014863f059e076402d401f80c2002c03c806906160114050802f0046016c195916f047e1abc029813b1ce6007c08880cb0baa32d425082b7022a051470d817f21f2048200fc331003d00e6001863d007500de05c813b087500d600381648067006402d402980a602da011c5e7059e000a00fc13b1a5d000e00f80bd018e000c2e281270c9a3b4c379830b000e040c7f28044803f0c2c003804501a200fc07d82b1242609ac2fc832b063e119c05a4019a1760c2c09380190046011c06e81a704f61ad41d980d501be030c0694019800e045a009ce0b06ca3432004c02104e23b2c0ca904d237500063e08cf706ca0002003c0070012004c29f8cc28027001c00480190822179430686030fb603a2004c013001201cc003803323aa3d541f287df042e0a1c1938321065a0c6c09890fd08660364054812c8027001c00c84110242004c190916900820c9c18d832102a603bc335801f025213a403f867b0e4606cc0528077021e02040d38df8803f03bc088854d027205846984013865a001a004c013189600240724013806a004a004c00901fe004a004c4110012001c233801100321fb401b810f1ac1004e8ea84110012001c2338011042e0064193812701e2004c08d82a101ce17c401c401388220024003846700223d548ea83e5064e007c0998013029a027c21b8e750ab9007e004800708ce10440368263018e03c40938327003207c409e8eb301490026190800780320024307847d027e127400385e50a52007c0fb81a90be23ada00fc0090932001c2f3860f1eae2202003c0090032181c20880990012006409f84990c3a104400f8029009e09ac07291d5000e45148dd4007800e0552027c7fd23a900a630390bb0ffa051c0a58441010e02bc2918092803f)) (q (ReplayFast.packedGroup 5 0xe0038003008e00ac002801a8017000c03c80470036001c03f80058a5206da000c0050016000403c4005801a00040028119002100160038003000201fc07e803f0a1e041c002800f00260112002c00700fe01240394001800e002c0048003000a041c006800102fa231a000c007005603f4000817d11a5000601f8575003600a402c85eb0a1e004c000800f8b1236fa000c0010b92012402580f308c2228414888cc800b011c003800f00120012007c04f000e003c01f802b00b6000c07e8009020e005489e8daa802b05f4057400f8012002c028817d10ad002e00580168003000400d400b800603f400180470a5e0e3a001c0470006006c007805f13e1000e00f8003007e27aa001c02313c6000c005801313f5002e00380250046278c001850f0042007c00d89eb13a200542ba800910d60164026801d1a6a002c00c8d26804b008c4f180030a1e00844fd8013001221ac0268025013a0e5c69a40259c6e019c68b4023806e002401d40218036003c0038055001219fc435400f800e006c2948237001d007e003801b0a5227d411b8182803b0ac400d80550aea013402481e50b1234d200dc009007200a200cc9fb021a00da00bc0070055005616b8036802715ec004806902fa2332008c00900e500060438000801f27d40c189ea801b00040478281011a146c0408136801302240004005820e07cc0648005001a003c02d80f5008e00440da80091b45004605c804d22d233fa007c091001b21ac0f980c9008e0014124810700b6301c01581a703e6062c295400580e602440238107019200dc0f981a704f61ad4376800d012e02e402d81b51b4600147e480b6801b09ec35b86f500fe012473c80f28017026c45540098b060052000c01900a618443018033003a465c00f80010022024c2df801b050900060068001015a06d40054001803e00748cb801900a6184430180270046001c01981c70a9200240008ea90036458a005c00d003a008c019800f0026002a007c0ad00b6003c0358e25002e381a006c01f00a6184430680270042017403780a1001a048a010ccb90069007e0ef801d804e147403a801900a618443018033003602a40598bae80373324120812b050601f409d91bb1d91006601380b12316421c02b401180ba009a007c0530c221834013805d015a003c008851d1c81003e7158031001e382c1118017835202da009c4b31d5210fa008c06b02b63472000c0010086183411d4001802e009400e8e1b0026002403184ed0042017c1a9808b18e602cc05880b50032027c0368389033601ec09d8011029202240848063010a000200cc013002e009400e8e1b0116) (ReplayFast.packedGroup 1 0x90006006c02f80011192000c00d805f000205f403040038006002c0be8009118d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29354 : (runProg 6 (evenMask 217) (s29354,get4 s29354 0) p29354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h83 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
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
  have u19 := (R u83 Z917 83)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s29354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4575 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1098 u30 30),Z5511,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2074,Z6116,Z2074,Z2074⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7518 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z289,Z4828,Z289,Z289⟩,⟨(R u91 (R u83 Z1372 83) 91),Z5630,(R u91 (R u83 Z1372 83) 91),(R u91 (R u83 Z1372 83) 91)⟩,⟨(R u62 Z2354 62),(R Z6480 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨Z481,(R Z5146 u84 84),Z481,Z481⟩,⟨(R u1 Z1678 1),Z5737,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u98 Z2589 98),(R Z6738 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5306,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1871,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨Z2843,Z7007,Z2843,Z2843⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5540,Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R Z6180 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,Z7676,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4856 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1487,Z5653,Z1487,Z1487⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u16 Z553 16),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u98 Z1752 98),Z5766,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u83 Z2652 83),(R Z6847 u28 28),(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R Z5344 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),Z5930,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2943 57),Z7067,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4728 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u83 (R u71 Z1172 71) 83),Z5571,(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6252,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3302 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4886 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u27 27),(R Z5689 u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2440 107),Z6594,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3594⟩,⟨⟨(R u14 Z609 14),Z5247,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1789 u43 43),(R Z5784 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2695,Z6890,Z2695,Z2695⟩,Z3860⟩,⟨⟨(R u83 Z956 83),(R (R Z5369 u90 90) u117 117),(R u83 Z956 83),(R u83 Z956 83)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7176 u75 75),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4392⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4789 u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5598,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2316,Z6368,Z2316,Z2316⟩,⟨Z3357,Z7825,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5074 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u16 Z1614 16),Z5710,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2507,Z6682,Z2507,Z2507⟩,Z3651⟩,⟨⟨Z705,(R (R Z5274 u56 56) u120 120),Z705,Z705⟩,⟨Z1828,(R Z5834 u117 117),Z1828,Z1828⟩,⟨Z2744,Z6927,Z2744,Z2744⟩,Z3882⟩,⟨⟨Z1047,(R Z5398 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7341,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4587,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,(R (R Z5518 u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z2081 u120 120),(R Z6132 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7526 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4835 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1427 91),(R Z5634 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2362 62),Z6492,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452⟩,⟨⟨(R Z490 u90 90),(R Z5165 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5743 u117 117),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2602 98),(R (R Z6760 u75 75) u108 108),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3754⟩,⟨⟨(R u16 Z783 16),(R (R Z5310 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1877,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1877,Z1877⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7032 u108 108),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4680 u117 117),Z35,Z35⟩,⟨(R u7 Z1137 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,(R (R Z6196 u28 28) u75 75),Z2159,Z2159⟩,⟨Z3231,(R Z7692 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z324 71),Z4862,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1497,(R (R Z5660 u56 56) u120 120),Z1497,Z1497⟩,⟨(R Z2423 u43 43),Z6532,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3546⟩,⟨⟨(R u16 Z564 16),(R Z5201 u90 90),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u98 Z1756 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2666,Z6864,Z2666,Z2666⟩,Z3806⟩,⟨⟨Z877,(R Z5350 u90 90),Z877,Z877⟩,⟨Z1926,Z5956,Z1926,Z1926⟩,⟨(R u57 Z2947 57),(R Z7118 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R (R Z5578 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2256,Z6272,Z2256,Z2256⟩,⟨Z3318,(R (R Z7759 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4895 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1585 91),Z5693,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2454,Z6636,Z2454,Z2454⟩,Z3609⟩,⟨⟨(R Z646 u78 78),(R Z5254 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u107 Z1796 107),Z5788,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6895,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3864⟩,⟨⟨Z982,(R Z5374 u90 90),Z982,Z982⟩,⟨(R u7 Z1987 7),Z6012,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7236 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4795 u90 90) u117 117),Z194,Z194⟩,⟨(R u57 Z1253 57),(R Z5604 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2321,Z6380,Z2321,Z2321⟩,⟨Z3375,(R Z7838 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R Z5108 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1643,Z5715,Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6695 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5286,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1838,(R (R Z5840 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u62 Z2780 62),Z6957,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3988 u90 90)⟩,⟨⟨Z1070,(R Z5403 u90 90),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7360 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z5525,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6152,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7562 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4841,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,(R (R Z5640 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6500,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3471⟩,⟨⟨(R Z515 u43 43),(R Z5172 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6805,Z2619,Z2619⟩,Z3762⟩,⟨⟨(R u1 Z830 1),(R Z5330 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨(R Z2876 u120 120),(R (R Z7049 u75 75) u108 108),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4699 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5560,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2171 98),(R Z6216 u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3257,Z7716,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z331 71),Z4867,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),(R Z5668 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R Z6560 u28 28),Z2429,Z2429⟩,Z3564⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5207 u90 90),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1760 98),(R Z5775 u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2674,Z6876,Z2674,Z2674⟩,Z3823⟩,⟨⟨Z909,(R Z5357 u90 90),Z909,Z909⟩,⟨(R u98 Z1951 98),Z5968,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2952 121),(R Z7135 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z163,Z4772,Z163,Z163⟩,⟨(R Z1207 u56 56),(R (R Z5584 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2260,Z6284,Z2260,Z2260⟩,⟨Z3326,(R (R Z7764 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4901 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1590 91),(R (R Z5699 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2472 16),Z6652,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3615⟩,⟨⟨Z651,Z5258,Z651,Z651⟩,⟨(R u107 Z1808 107),(R (R Z5820 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2722,Z6899,Z2722,Z2722⟩,Z3874⟩,⟨⟨(R (R Z992 u19 19) u28 28),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨(R u7 Z1995 7),Z6024,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z7276 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4813,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z5612,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,Z3386⟩,⟨⟨Z440,(R Z5120 u84 84),Z440,Z440⟩,⟨(R Z1655 u80 80),(R Z5728 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R Z5294 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨(R u62 Z2792 62),Z6980,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4012⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2053 u56 56),Z6084,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7384 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4639 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z5535,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6164,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3207 126),Z7641,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4848,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1470 u30 30),(R Z5648 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨Z546,(R Z5181 u84 84),Z546,Z546⟩,⟨(R u98 Z1744 98),Z5761,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2645,Z6838,Z2645,Z2645⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5339 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5878,Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z7059,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4716 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),Z5565,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6228 u75 75),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3263 u123 123),Z7732,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1557,Z5680,Z1557,Z1557⟩,⟨(R u107 Z2434 107),Z6580,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3570⟩,⟨⟨Z599,Z5233,Z599,Z599⟩,⟨(R u98 Z1764 98),(R Z5779 u117 117),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2681,(R Z6884 u75 75),Z2681,Z2681⟩,Z3837⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5363 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1962 98),Z5986,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2960 121),(R Z7163 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4371⟩⟩,⟨⟨⟨Z178,(R (R Z4781 u56 56) u120 120),Z178,Z178⟩,⟨(R (R Z1230 u84 84) u120 120),Z5590,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3351,(R Z7787 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z387,(R Z5066 u84 84),Z387,Z387⟩,⟨(R u91 Z1597 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6666,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3644⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5266,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1824,(R (R Z5825 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2735,Z6918,Z2735,Z2735⟩,Z3878⟩,⟨⟨Z1038,(R (R Z5393 u90 90) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z6032,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3079,(R Z7333 u28 28),Z3079,Z3079⟩,Z4444⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4822 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u28 28),Z5616,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2346,Z6468,Z2346,Z2346⟩,Z3424⟩,⟨⟨Z456,(R Z5138 u84 84),Z456,Z456⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨Z2582,(R Z6727 u108 108),Z2582,Z2582⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R (R Z5300 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1857 98),(R (R Z5851 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩,(R (R Z4039 u56 56) u120 120)⟩,⟨⟨Z1082,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1082,Z1082⟩,⟨Z2058,Z6098,Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7507,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4576 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u30 30),Z5513,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2077 u120 120),Z6124,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),Z7520,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4831,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 (R u83 Z1378 83) 91),Z5631,(R u91 (R u83 Z1378 83) 91),(R u91 (R u83 Z1378 83) 91)⟩,⟨(R u62 Z2356 62),Z6484,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3443⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5147 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5740 u56 56) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2592 98),(R Z6744 u108 108),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3738⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1873,(R Z5859 u117 117),Z1873,Z1873⟩,⟨(R Z2850 u56 56),Z7020,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4663 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5543,Z1128,Z1128⟩,⟨Z2136,(R Z6188 u75 75),Z2136,Z2136⟩,⟨Z3228,(R Z7683 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z320 71),Z4857,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1490,Z5656,Z1490,Z1490⟩,⟨Z2404,Z6526,Z2404,Z2404⟩,Z3531⟩,⟨⟨Z555,(R Z5196 u90 90),Z555,Z555⟩,⟨(R u98 Z1753 98),Z5767,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u83 Z2655 83),Z6849,(R u83 Z2655 83),(R u83 Z2655 83)⟩,Z3801⟩,⟨⟨(R u65 Z856 65),(R Z5345 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),Z5942,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2944 57),Z7084,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4751 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R Z5573 u117 117),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z2253,(R Z6256 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3303 126),(R Z7752 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4887,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1580 91),(R (R Z5690 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2444 107),Z6596,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3595⟩,⟨⟨Z615,Z5248,Z615,Z615⟩,⟨(R Z1790 u43 43),(R Z5785 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2700,(R Z6891 u28 28),Z2700,Z2700⟩,Z3861⟩,⟨⟨(R u91 (R u83 Z958 83) 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 (R u83 Z958 83) 91),(R u91 (R u83 Z958 83) 91)⟩,⟨(R u7 Z1981 7),Z6004,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7184 u75 75) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4393⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4791 u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1235,Z5600,Z1235,Z1235⟩,⟨Z2318,Z6374,Z2318,Z2318⟩,⟨Z3359,(R Z7828 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5081 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6684,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5275,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1835,(R (R Z5835 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2745,(R Z6928 u108 108),Z2745,Z2745⟩,Z3885⟩,⟨⟨Z1049,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6058,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,(R Z7349 u108 108),Z3115,Z3115⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4623,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5519,Z1105,Z1105⟩,⟨(R Z2082 u120 120),Z6136,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4836,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1430 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6494 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3456⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5166 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u98 Z2605 98),(R Z6775 u108 108),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3756⟩,⟨⟨Z811,(R (R Z5311 u56 56) u120 120),Z811,Z811⟩,⟨Z1879,(R Z5865 u117 117),Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7033 u108 108),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4683 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5549,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u34 34),(R Z6200 u75 75),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3232 u64 64),(R (R Z7693 u28 28) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4864 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1498,Z5664,Z1498,Z1498⟩,⟨Z2425,(R Z6544 u28 28),Z2425,Z2425⟩,Z3547⟩,⟨⟨Z586,(R (R Z5204 u90 90) u117 117),Z586,Z586⟩,⟨(R u98 Z1757 98),Z5772,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2668,(R Z6865 u108 108),Z2668,Z2668⟩,Z3808⟩,⟨⟨Z879,(R Z5351 u90 90),Z879,Z879⟩,⟨Z1927,Z5958,Z1927,Z1927⟩,⟨(R u57 Z2948 57),(R Z7124 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4765 u56 56) u84 84) u120 120),Z141,Z141⟩,⟨Z1203,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1203,Z1203⟩,⟨Z2257,Z6276,Z2257,Z2257⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4897,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1586 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2459,Z6644,Z2459,Z2459⟩,Z3610⟩,⟨⟨(R Z647 u78 78),(R (R Z5255 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1797,Z5817,Z1797,Z1797⟩,⟨(R Z2716 u84 84),Z6896,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3866⟩,⟨⟨Z983,(R Z5375 u90 90),Z983,Z983⟩,⟨(R u7 Z1990 7),(R Z6016 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7246 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5606,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2325,Z6382,Z2325,Z2325⟩,⟨Z3382,(R Z7844 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,Z5716,Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6696 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),(R Z5288 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1845 98),Z5841,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2781 62),(R Z6972 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3995⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z6076,Z2030,Z2030⟩,⟨Z3124,(R Z7366 u108 108),Z3124,Z3124⟩,(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4635 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z5529 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z6154 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),Z7566,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4842,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,Z5641,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6506,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u98 Z1740 98),(R Z5749 u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2630,(R Z6819 u28 28),Z2630,Z2630⟩,Z3763⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R Z5332 u90 90),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨Z1894,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨(R Z2877 u117 117),(R Z7051 u75 75),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4700 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),(R Z5562 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u98 Z2180 98),(R (R Z6220 u75 75) u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3258 u123 123),Z7725,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4877,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R Z6562 u28 28),Z2430,Z2430⟩,Z3566⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5222,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u98 Z1761 98),(R (R Z5776 u56 56) u120 120),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2675,(R Z6879 u108 108),Z2675,Z2675⟩,Z3824⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7143,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z164,Z4774,Z164,Z164⟩,⟨Z1210,(R (R Z5585 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2261,Z6288,Z2261,Z2261⟩,⟨Z3328,Z7777,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4902 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1591 91),Z5701,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2475 u64 64),Z6656,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3619⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5260,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1814 u67 67),Z5821,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2723,Z6900,Z2723,Z2723⟩,Z3875⟩,⟨⟨(R (R Z995 u19 19) u28 28),(R Z5380 u90 90),(R (R Z995 u19 19) u28 28),(R (R Z995 u19 19) u28 28)⟩,⟨(R u7 Z1996 7),Z6026,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7285 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4814,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5613 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,Z3388⟩,⟨⟨(R u14 Z447 14),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1656 u80 80),(R (R Z5729 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2556 u117 117),Z6710,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z5295 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1851,Z1851⟩,⟨(R u126 Z2815 126),(R Z6982 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4019⟩,⟨⟨Z1076,(R Z5411 u90 90),Z1076,Z1076⟩,⟨(R Z2054 u56 56),Z6092,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7393 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4640 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,Z5536,Z1124,Z1124⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6168,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3208 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4849,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1471 u30 30),(R (R Z5650 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2388 126),Z6514,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R u16 Z547 16),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u98 Z1746 98),Z5762,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u83 Z2646 83),(R Z6843 u28 28),(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3780⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R Z5340 u90 90),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1902,Z5898,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4723 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z5568 u117 117),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6232 u75 75),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3291 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4882,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1568,(R Z5683 u117 117),Z1568,Z1568⟩,⟨Z2437,Z6584,Z2437,Z2437⟩,Z3589⟩,⟨⟨(R u14 Z602 14),Z5241,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1765,(R (R Z5780 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2682,Z6885,Z2682,Z2682⟩,Z3854⟩,⟨⟨(R Z915 u90 90),(R Z5365 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1963 98),Z5988,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2961 121),Z7165,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4376⟩⟩,⟨⟨⟨Z182,Z4782,Z182,Z182⟩,⟨(R (R Z1231 u84 84) u120 120),Z5591,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2304,Z6359,Z2304,Z2304⟩,⟨Z3352,(R Z7792 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5069 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1598 91),(R (R Z5706 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2504 u80 80),Z6668,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3645⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5267,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1825,(R (R Z5829 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2738,Z6920,Z2738,Z2738⟩,Z3879⟩,⟨⟨Z1041,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1041,Z1041⟩,⟨(R u71 Z2012 71),(R Z6036 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3092 u64 64),Z7336,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4448⟩⟩,⟨⟨⟨Z247,(R (R Z4823 u56 56) u120 120),Z247,Z247⟩,⟨(R (R Z1314 u28 28) u30 30),Z5625,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2347,Z6470,Z2347,Z2347⟩,Z3425⟩,⟨⟨(R u14 Z458 14),(R Z5140 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u1 Z1672 1),(R Z5734 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u34 34),(R Z6731 u75 75),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3732⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5301,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u98 Z1860 98),Z5852,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2836,(R (R Z6997 u28 28) u108 108),Z2836,Z2836⟩,(R (R Z4040 u56 56) u120 120)⟩,⟨⟨Z1088,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨Z2061,Z6100,Z2061,Z2061⟩,⟨(R u62 Z3181 62),(R Z7508 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4579 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),Z5514,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2079 u120 120),Z6126,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),Z7521,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4832,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5632,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6486,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3445⟩,⟨⟨(R Z488 u78 78),(R Z5150 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5741,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2596 98),(R Z6748 u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3739⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5308 u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1874,(R (R Z5860 u56 56) u120 120),Z1874,Z1874⟩,⟨Z2868,(R Z7023 u108 108),Z2868,Z2868⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4664 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5544,Z1129,Z1129⟩,⟨Z2140,(R Z6190 u75 75),Z2140,Z2140⟩,⟨Z3229,(R Z7690 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z321 71),Z4860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1495,Z5657,Z1495,Z1495⟩,⟨Z2415,Z6528,Z2415,Z2415⟩,Z3534⟩,⟨⟨(R u16 Z557 16),(R Z5197 u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u98 Z1754 98),Z5768,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u83 Z2658 83),Z6851,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3803⟩,⟨⟨Z864,(R (R Z5348 u90 90) u117 117),Z864,Z864⟩,⟨(R Z1923 u117 117),Z5947,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7085 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4752 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5574 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z7754 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4888,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1583,Z5691,Z1583,Z1583⟩,⟨(R u107 Z2446 107),Z6600,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3596⟩,⟨⟨Z625,Z5250,Z625,Z625⟩,⟨(R Z1791 u43 43),(R (R Z5786 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2706,Z6892,Z2706,Z2706⟩,Z3862⟩,⟨⟨(R u91 (R u83 Z961 83) 91),(R Z5371 u90 90),(R u91 (R u83 Z961 83) 91),(R u91 (R u83 Z961 83) 91)⟩,⟨(R u7 Z1984 7),Z6006,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7186 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4399⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4792 u90 90),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z6376,Z2319,Z2319⟩,⟨Z3372,Z7832,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,(R Z5713 u117 117),Z1633,Z1633⟩,⟨(R u57 Z2512 57),Z6688,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5276,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1836,(R (R Z5836 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2772,(R Z6949 u28 28),Z2772,Z2772⟩,Z3886⟩,⟨⟨Z1051,(R Z5401 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6060,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7357 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4624,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,Z5520,Z1106,Z1106⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7529 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4837,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1439,Z5636,Z1439,Z1439⟩,⟨(R u62 Z2365 62),(R Z6496 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3458⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),Z5746,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R Z6796 u28 28),Z2608,Z2608⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z5312,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R (R Z5866 u56 56) u120 120),Z1885,Z1885⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7037 u75 75),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4684 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z5550,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u34 34),(R Z6208 u75 75),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3233 u64 64),(R Z7695 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4865 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1499,Z5665,Z1499,Z1499⟩,⟨(R Z2427 u43 43),(R Z6548 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3550⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u98 Z1758 98),Z5773,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2669,Z6867,Z2669,Z2669⟩,Z3809⟩,⟨⟨Z882,(R Z5353 u90 90),Z882,Z882⟩,⟨Z1928,Z5960,Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z7126,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4768 u90 90),Z161,Z161⟩,⟨(R Z1205 u56 56),(R Z5582 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2258,(R Z6277 u108 108),Z2258,Z2258⟩,⟨Z3321,(R Z7761 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1588,Z5696,Z1588,Z1588⟩,⟨(R u16 Z2461 16),Z6646,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3611⟩,⟨⟨(R Z649 u78 78),Z5256,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u107 Z1799 107),Z5818,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6897 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3868⟩,⟨⟨Z986,(R Z5376 u90 90),Z986,Z986⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7255 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5609,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2328,Z6384,Z2328,Z2328⟩,Z3384⟩,⟨⟨(R u65 Z431 65),(R Z5113 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1653 u80 80),Z5725,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2542 121),(R Z6700 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R (R Z5289 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1847 98),Z5842,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3996⟩,⟨⟨(R Z1073 u117 117),(R Z5406 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7368,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4636 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z5532,Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7633 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4846 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1464,(R (R Z5644 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u126 Z2380 126),Z6508,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3509⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5178 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u98 Z1741 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2634,(R Z6829 u28 28),Z2634,Z2634⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5333 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5871 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2933 57),Z7056,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 (R u71 Z1161 71) 83),(R (R Z5563 u56 56) u120 120),(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R Z2185 u108 108),(R Z6224 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3259 u123 123),(R Z7728 u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4879 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5670,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2432 107),(R Z6568 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3568⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5231 u117 117),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1762 98),Z5777,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2676,(R Z6880 u108 108),Z2676,Z2676⟩,Z3830⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1957 98),Z5976,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2958 121),Z7156,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z165,Z4777,Z165,Z165⟩,⟨Z1222,Z5586,Z1222,Z1222⟩,⟨Z2262,Z6292,Z2262,Z2262⟩,⟨Z3337,(R Z7778 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z370 71),(R Z5060 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1592 91),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2501 u108 108),(R Z6660 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3620⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5261,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1818,Z5822,Z1818,Z1818⟩,⟨Z2726,(R (R Z6913 u75 75) u108 108),Z2726,Z2726⟩,Z3876⟩,⟨⟨Z1023,(R Z5381 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z7288 u75 75) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4816,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5614 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2344,(R Z6456 u28 28),Z2344,Z2344⟩,Z3390⟩,⟨⟨(R u14 Z452 14),(R (R Z5134 u84 84) u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1657 u80 80),Z5730,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1854,(R Z5849 u117 117),Z1854,Z1854⟩,⟨(R u126 Z2816 126),(R Z6988 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4024⟩,⟨⟨Z1077,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6094,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7394 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z5538 u117 117),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6172 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7650 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4852,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1472 u30 30),(R (R Z5651 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),Z6516,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩,⟨⟨Z550,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z550,Z550⟩,⟨(R u98 Z1749 98),(R Z5764 u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u83 Z2649 83),(R (R Z6844 u28 28) u108 108),(R u83 Z2649 83),(R u83 Z2649 83)⟩,Z3782⟩,⟨⟨(R u83 (R u65 Z851 65) 83),(R Z5341 u90 90),(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨Z1919,Z5918,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4724 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1169 71),(R (R Z5569 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6240,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3293 126),(R Z7739 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u27 27),(R (R Z5684 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u107 Z2438 107),(R Z6588 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3591⟩,⟨⟨(R u14 Z605 14),(R (R Z5244 u56 56) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1787 u43 43),Z5782,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2686,Z6887,Z2686,Z2686⟩,Z3858⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5366 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1968 98),(R Z5992 u28 28),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2962 121),(R Z7168 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4383⟩⟩,⟨⟨⟨Z185,(R Z4785 u90 90),Z185,Z185⟩,⟨(R Z1232 u120 120),(R (R Z5595 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,Z6360,Z2310,Z2310⟩,⟨Z3353,Z7821,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1603,Z5707,Z1603,Z1603⟩,⟨(R (R Z2505 u80 80) u108 108),Z6672,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3647⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z5270,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1826,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1826,Z1826⟩,⟨Z2740,Z6923,Z2740,Z2740⟩,Z3880⟩,⟨⟨Z1044,(R Z5395 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6040,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7337,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4825,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u91 Z1368 91),Z5626,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2348,Z6472,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u14 Z459 14),(R Z5141 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u1 Z1674 1),(R (R Z5735 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2585 u34 34),Z6732,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3733⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5302,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1863,(R (R Z5854 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2839,(R Z6999 u28 28),Z2839,Z2839⟩,Z4044⟩,⟨⟨Z1095,(R Z5417 u90 90),Z1095,Z1095⟩,⟨Z2067,(R Z6104 u75 75),Z2067,Z2067⟩,⟨(R u62 Z3182 62),Z7510,(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4580 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z5517 u117 117),Z1103,Z1103⟩,⟨(R Z2080 u120 120),Z6127,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3198 126),(R Z7524 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z296,(R Z4834 u117 117),Z296,Z296⟩,⟨(R u91 Z1426 91),Z5633,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 Z2360 62),Z6488,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3451⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5742,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2598 98),(R (R Z6754 u28 28) u75 75),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3741⟩,⟨⟨(R u16 Z777 16),(R Z5309 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1876,(R (R Z5861 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2869,(R Z7027 u108 108),Z2869,Z2869⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4668,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1132 7),(R Z5547 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u34 34),(R Z6192 u75 75),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3230,(R Z7691 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z322 71),Z4861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1496,(R Z5659 u117 117),Z1496,Z1496⟩,⟨Z2417,Z6530,Z2417,Z2417⟩,Z3545⟩,⟨⟨(R u16 Z559 16),(R Z5198 u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u98 Z1755 98),(R Z5770 u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2660 u123 123),(R Z6852 u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3805⟩,⟨⟨Z875,(R (R (R Z5349 u56 56) u90 90) u120 120),Z875,Z875⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7093,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4760 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5576,Z1182,Z1182⟩,⟨Z2255,Z6268,Z2255,Z2255⟩,⟨(R Z3315 u120 120),(R Z7757 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4891 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1584 91),Z5692,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2451,Z6632,Z2451,Z2451⟩,Z3606⟩,⟨⟨Z644,Z5251,Z644,Z644⟩,⟨(R u107 Z1793 107),(R (R Z5787 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6894,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3863⟩,⟨⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R Z5372 u90 90),(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u7 Z1986 7),Z6008,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7213 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4404⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4793 u90 90),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u57 Z1244 57),Z5602,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2320,Z6378,Z2320,Z2320⟩,⟨Z3373,Z7835,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5086 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,(R (R Z5714 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z6694 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5285,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1837,(R Z5839 u117 117),Z1837,Z1837⟩,⟨(R u62 Z2777 62),(R Z6955 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3984⟩,⟨⟨Z1054,(R Z5402 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6068,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z7358 u28 28) u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4627,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,Z5522,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6148,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z7530 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4839,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5637,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6498,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3469⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1701 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6804,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u1 Z828 1),(R Z5329 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,(R (R Z5867 u56 56) u120 120),Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z7043 u28 28) u75 75),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4696 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z5559,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u34 34),(R Z6212 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3234 u64 64),(R Z7696 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),Z5666,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2428 107),(R Z6552 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3563⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5206 u90 90),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u98 Z1759 98),Z5774,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2670,(R Z6874 u108 108),Z2670,Z2670⟩,Z3821⟩,⟨⟨Z897,(R Z5356 u90 90),Z897,Z897⟩,⟨Z1934,(R Z5964 u75 75),Z1934,Z1934⟩,⟨(R u121 Z2951 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z162,Z4771,Z162,Z162⟩,⟨(R Z1206 u56 56),(R Z5583 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,(R Z6280 u108 108),Z2259,Z2259⟩,⟨Z3322,(R Z7762 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),(R Z4900 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1589,Z5697,Z1589,Z1589⟩,⟨(R u16 Z2463 16),Z6648,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3613⟩,⟨⟨(R Z650 u78 78),Z5257,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u107 Z1805 107),(R Z5819 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6898,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3873⟩,⟨⟨Z989,(R Z5377 u90 90),Z989,Z989⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7263 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4798 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5610,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,Z6392,Z2334,Z2334⟩,Z3385⟩,⟨⟨(R Z436 u75 75),(R Z5114 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1654,Z5726,Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z6704,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1848 98),(R (R Z5844 u56 56) u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2790 62),(R Z6978 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4004⟩,⟨⟨(R Z1074 u117 117),(R Z5407 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7381,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4637 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z5534,Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6162,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R Z7639 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4847,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2382 126),Z6510,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3512⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u98 Z1743 98),(R (R Z5751 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2642,(R Z6835 u108 108),Z2642,Z2642⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R Z5872 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z7058 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z1163 71),Z5564,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),(R Z6226 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3260 u123 123),(R Z7729 u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z334,(R (R Z4880 u56 56) u120 120),Z334,Z334⟩,⟨Z1553,Z5671,Z1553,Z1553⟩,⟨(R u107 Z2433 107),Z6576,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3569⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5232 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u98 Z1763 98),Z5778,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2680,Z6883,Z2680,Z2680⟩,Z3833⟩,⟨⟨(R Z913 u84 84),(R Z5362 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1961 98),Z5984,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2959 121),(R Z7159 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z166,Z4778,Z166,Z166⟩,⟨(R Z1229 u84 84),Z5588,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2264 u43 43),Z6356,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,Z7780,Z3341,Z3341⟩⟩,⟨⟨(R Z386 u80 80),(R Z5062 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1594,(R Z5704 u117 117),Z1594,Z1594⟩,⟨(R (R Z2502 u80 80) u108 108),Z6664,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3642⟩,⟨⟨(R u14 Z657 14),(R (R Z5265 u56 56) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1823,(R Z5824 u117 117),Z1823,Z1823⟩,⟨Z2729,(R Z6915 u75 75),Z2729,Z2729⟩,Z3877⟩,⟨⟨Z1032,(R Z5390 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z7316 u108 108),Z3071,Z3071⟩,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5615,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,Z3422⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1658 u80 80),Z5731,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2581 u34 34),Z6715,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3715⟩,⟨⟨(R u71 Z746 71),Z5297,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1856 98),(R (R Z5850 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z2818 126),Z6990,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4035 u117 117)⟩,⟨⟨Z1079,(R (R Z5414 u90 90) u117 117),Z1079,Z1079⟩,⟨Z2057,Z6095,Z2057,Z2057⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R (R Z5539 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z6178 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3210 126),Z7671,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4855 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1484,Z5652,Z1484,Z1484⟩,⟨(R Z2396 u78 78),(R Z6520 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3528⟩,⟨⟨(R u16 Z551 16),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u98 Z1750 98),(R (R Z5765 u56 56) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2651,(R Z6846 u28 28),Z2651,Z2651⟩,Z3783⟩,⟨⟨(R u83 (R u65 Z853 65) 83),(R Z5342 u90 90),(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨(R Z1920 u117 117),Z5926,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2942 57),(R Z7064 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4727 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),Z5570,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6248,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3294 126),(R Z7749 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4885 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1578 u27 27),Z5687,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2439 107),Z6592,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3593⟩,⟨⟨(R u14 Z606 14),Z5245,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1788,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1788,Z1788⟩,⟨Z2694,Z6889,Z2694,Z2694⟩,Z3859⟩,⟨⟨(R u91 (R u83 Z954 83) 91),(R Z5367 u90 90),(R u91 (R u83 Z954 83) 91),(R u91 (R u83 Z954 83) 91)⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R Z7169 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4391⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4786 u90 90),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5596,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2313,(R Z6364 u28 28),Z2313,Z2313⟩,⟨Z3355,(R Z7823 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R Z5071 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z5709,Z1606,Z1606⟩,⟨(R (R Z2506 u80 80) u108 108),Z6680,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3649⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5273 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1827,(R Z5833 u117 117),Z1827,Z1827⟩,⟨Z2741,Z6926,Z2741,Z2741⟩,Z3881⟩,⟨⟨Z1046,(R Z5397 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7339 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4464⟩⟩,⟨⟨⟨Z270,Z4827,Z270,Z270⟩,⟨(R u91 (R u83 Z1369 83) 91),(R (R Z5629 u56 56) u120 120),(R u91 (R u83 Z1369 83) 91),(R u91 (R u83 Z1369 83) 91)⟩,⟨(R u62 Z2351 62),Z6476,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z470,(R (R (R Z5145 u56 56) u84 84) u120 120),Z470,Z470⟩,⟨(R u1 Z1677 1),Z5736,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2586 u34 34),Z6737,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3735⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5304 u56 56) u120 120),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1869 u108 108),Z5856,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2840,(R Z7005 u108 108),Z2840,Z2840⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z1097 u30 30),Z5510,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2071,Z6108,Z2071,Z2071⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4567⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29354 ok29354)
