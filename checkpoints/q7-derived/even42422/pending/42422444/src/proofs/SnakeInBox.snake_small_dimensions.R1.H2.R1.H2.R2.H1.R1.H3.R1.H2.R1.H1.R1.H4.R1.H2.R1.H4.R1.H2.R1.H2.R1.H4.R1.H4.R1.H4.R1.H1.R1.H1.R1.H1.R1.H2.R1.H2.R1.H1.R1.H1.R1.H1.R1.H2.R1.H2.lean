import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227993) (lf 7969876227838769135638) (lf 57349)) (node (lf 30239724199971) (lf 116560715481146) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013001) (lf 9150422830154240180278) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 138002668584992) (lf 16040943819) (lf 16040943819))) (node (node (lf 106507) (lf 1105960) (lf 101166210400294) (lf 106507)) (node (lf 16040468655) (lf 1035913683047710748) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 9150593969139103825978) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1053936877918584839) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 100064014286888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 116556689080404) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 936849886690279432) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635340) (lf 8456536075) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620231119024) (lf 1116987273641754668) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668568) (lf 1130493675819008012) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375405) (lf 7453340366678639755276) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597573) (lf 3490145) (lf 7674701303260138422298) (lf 1597573)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 9150503894947532996662) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 134702523793446) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 14630838362) (lf 882802288686039088) (lf 112711552835717)) (node (lf 4362477609) (lf 7527136358968959959068) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 954868680830386240) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 828743704423596040) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 1053942375476805643) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325083) (lf 112158642372648) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 1053965465221365856) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 8781587002582412951560) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 10469802012) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 102261292744756) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 792714906532446228) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 792714901499150356) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 114361557975072) (lf 4630683653)) (node (lf 128654538801314) (lf 128657088397396) (lf 128654538801314) (lf 128654538801314)) (node (lf 42336231399437) (lf 1116992771199893558) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344681134) (lf 1130525564072607792) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 647215) (lf 837755296490422283) (lf 130854232637510) (lf 647215)) (node (lf 12550856883) (lf 9150539909450900865052) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 1035933475868033088) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 7231817306008113594376) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256632915856606773254) (lf 105559827677195) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 1053968763756265512) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331803290) (lf 138000521404464) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 828744804203675660) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884652048) (lf 15435874344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 1117004865827602484) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720846502) (lf 134700241305622) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522881) (lf 936849887495585812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3441021) (lf 8191102056431446442020) (lf 1122439)) (node (lf 15906218125) (lf 16643981412) (lf 15906218125) (lf 15906218125)) (node (lf 936861435992506508) (lf 864793391492759610) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 1130534361105285182) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 123154362794024) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1053928083168247836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 1008918473428697164) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056381) (lf 7969732104954111623176) (lf 2056381) (lf 2056381))) (node (node (lf 102814874558611) (lf 1117009264881107028) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 9150485875051465343020) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 1130507969201946632) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 6125057699778824273932) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 123153758814260) (lf 5973286983) (lf 5973286983)) (node (lf 991305) (lf 909811795379175450) (lf 991305) (lf 991305)) (node (lf 3440973) (lf 7969687076654419230742) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 7969930271034297679894) (lf 548869)) (node (lf 88859811120685952419553286) (lf 128655343566906) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 7822284278442500816950) (lf 118760746287240) (lf 118760746287240)) (node (lf 893035) (lf 1130500274499485732) (lf 893035) (lf 893035))) (node (node (lf 42334217805837) (lf 1105972) (lf 999900283486847014) (lf 42334217805837)) (node (lf 12819226791) (lf 7084369465202851627036) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1035930177333149754) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 5534653800828964536328) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 100059182432267) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 102263037575208) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248486494280) (lf 1008926170010091610) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3187075) (lf 855758700689211400) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 128651317035019) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 1116987274044571692) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1130507969470382092) (lf 6778806339) (lf 6778806339)) (node (lf 3522861) (lf 936825693676290060) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7674755346455666966554) (lf 1335443)) (node (lf 3288670245) (lf 136352864600136) (lf 3288670245) (lf 3288670245)) (node (lf 129207314800843) (lf 954863183272247350) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523735147) (lf 1130511269750145062) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891648401540) (lf 1106020) (lf 999895880608301104) (lf 918828891648401540)) (node (lf 864788446912544912) (lf 8633941003393546321948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8265082710607389065360) (lf 981890278594658368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800631) (lf 7969660047360073564168) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 918836583665713163) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 1117009263874179112) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 9150639026026098540640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 10470015004) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 918839882200645684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1103492969312894996) (lf 7449927751) (lf 7449927751)) (node (lf 3440955) (lf 972858889278324756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 936853181466918944) (lf 13221568645)) (node (lf 1417261) (lf 14630551642) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 9150639002936354357302) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976881) (lf 134703329247300) (lf 7449976881) (lf 7449976881))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 882809985267433534) (lf 1433745)) (node (lf 12550824083) (lf 981870489130188828) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 738665108095631368) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 109959619084299) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 128651317035048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 1130480481410842632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326229) (lf 7231817308207136849932) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 11543150636) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 116554944118836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040425) (lf 1130525562327777302) (lf 6913040425) (lf 6913040425)) (node (lf 3227973) (lf 882786895523250196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 8781442902787499622436) (lf 40134926016521)) (node (lf 130304007577741) (lf 15704506474) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8486421110491804434490) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 1130525565414785092) (lf 1007699) (lf 1007699))) (node (node (lf 5435957257) (lf 128649974317067) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 94564711235624) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054487) (lf 112158642569292) (lf 14967054487) (lf 14967054487)) (node (lf 2007277) (lf 7231871349203642138632) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 1053962166686400523) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 918828890439909420) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1130514566271811592) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 747674508655378444) (lf 3522845) (lf 3522845))) (node (node (lf 55528894308389) (lf 16643981364) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 1117019159478976564) (lf 5436416069) (lf 5436416069)) (node (lf 1925227) (lf 1130525562596212762) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 747680006213517334) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 936833390257373210) (lf 548875)) (node (lf 819750800901554310) (lf 119859653066816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 8486367065097252634678) (lf 50033081294923) (lf 50033081294923)) (node (lf 893029) (lf 134701180829732) (lf 893029) (lf 893029))) (node (node (lf 81000834017453136398098442) (lf 12885426183) (lf 972868784883286054) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 9150404801462079504412) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 900825485301841984) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056518695862450) (lf 6124949611188743929864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 116553870114827) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 981890277923356712) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 1117012562409193562) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 103364630364308) (lf 100066027552796) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235326147) (lf 100062269456436) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 1130514566540247052) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260721) (lf 8781559983183671934988) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3391851) (lf 90164651393056) (lf 1089541)) (node (lf 15772016813) (lf 13691027532) (lf 15772016813) (lf 15772016813)) (node (lf 1053955576194228418) (lf 981884781036519478) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449927759) (lf 1130522264866586662) (lf 7449927759) (lf 7449927759))) (node (node (lf 385041) (lf 15704580202) (lf 909831590682116158) (lf 385041)) (node (lf 105564995960976) (lf 8265042150715703230492) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 1008911876358930496) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 6493929528659879837704) (lf 2023655) (lf 2023655))) (node (node (lf 116558702747794) (lf 1053944574500093963) (lf 116558702747794) (lf 116558702747794)) (node (lf 12684992669) (lf 1117012562409111592) (lf 12684992669) (lf 12684992669)) (node (lf 12765696388194831515674) (lf 126452293746788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 12482723880) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 1116998268757737524) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780391) (lf 1103512760522489876) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 828753600833699860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 114354578571296) (lf 11074183301)) (node (lf 1351139265060642828) (lf 14630764634) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 114912724082885) (lf 7527136375461634375738) (lf 114912724082885) (lf 114912724082885)) (node (lf 893009) (lf 138003608961118) (lf 893009) (lf 893009))) (node (node (lf 1695879) (lf 94567060045864) (lf 8191291221909447508030) (lf 1695879)) (node (lf 11363716796102272647188) (lf 1008892086894460956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623764) (lf 1117002666804543560) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 74771488571400) (lf 1007707) (lf 1007707))) (node (node (lf 50029859659795) (lf 112156897542155) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115691405495) (lf 1116987273641361452) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913288357932668928030) (lf 1130488177992351752) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277079) (lf 7969687071156861091852) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 128654404042796) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 119853479051316) (lf 1646665) (lf 1646665)) (node (lf 8121016361) (lf 1130494776270176282) (lf 8121016361) (lf 8121016361)) (node (lf 3227975) (lf 909808493555925012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152082650513412) (lf 3473791) (lf 972867685371658276) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 1008892084880736284) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8265096210403906191418) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 138003205521478) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 819749693805658123) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 119852807651368) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830153938) (lf 9150566961834990714964) (lf 135254830153938) (lf 135254830153938)) (node (lf 69826975227967) (lf 8191102041038283653128) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 981886983818403986) (lf 123154362826848) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 175926222913568) (lf 954857687458938924) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457315872) (lf 1130534357481406472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 855785093665898508) (lf 3277089) (lf 3277089))) (node (node (lf 94569074278532) (lf 109963377180726) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 7084387493895012302902) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261609034) (lf 137999849668640) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342673) (lf 855785094336987158) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 792718201510559770) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 128655746220096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8633977046484216512566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1130525563267301412) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479126669) (lf 13691314252) (lf 855785096081817648) (lf 112710479126669)) (node (lf 35737416605737) (lf 8633913981795782049820) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 8486421113790339317824) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 7453115184498247565320) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 8456142859) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 1035937872303685672) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 136904298930389) (lf 1035947769519194202) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 972852292208869384) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 864793387331960884) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130488178797658132) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 828747003763834900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 96761721258016) (lf 4630585349)) (node (lf 12550791331) (lf 119860995244116) (lf 12550791331) (lf 12550791331)) (node (lf 1679437) (lf 981884782781349942) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 1130511270421233712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647179) (lf 1106046) (lf 1071964475802632260) (lf 647179)) (node (lf 3959857203) (lf 9150503880653881835548) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1053947873035321408) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7674521149379438624776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 126450683117608) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 1117021358905032810) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 14227767336) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965122) (lf 1117002666804314164) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135255904018658) (lf 1130493676490096662) (lf 135255904018658) (lf 135255904018658)) (node (lf 3375425) (lf 7674638249566820237332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3219847) (lf 6494001601647080685604) (lf 73735)) (node (lf 11879686285) (lf 136354475212896) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323589) (lf 864793389747929146) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 1130514569895690302) (lf 974965) (lf 974965))) (node (node (lf 927837191354318982) (lf 105562176487464) (lf 8191327254005001420868) (lf 927837191354318982)) (node (lf 34638307581975) (lf 8634112140179386712092) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 954875277900152908) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 6493992579054663139336) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897410068490) (lf 1008922873824018516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 9150404810258172526636) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 1130494775062216712) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 76970511826956) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 12885426228) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 123152013983796) (lf 40136939708425) (lf 40136939708425)) (node (lf 827433) (lf 1130511268944838682) (lf 827433) (lf 827433)) (node (lf 3162443) (lf 7674755343157132083220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 9060024331) (lf 792724798580326438) (lf 900799099506311300)) (node (lf 7449600047) (lf 837755296490618908) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 8265123232001670463546) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 136347495333928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830153878) (lf 9150593983432754987092) (lf 135254830153878) (lf 135254830153878)) (node (lf 14093884496544902529086) (lf 7969786148149640167432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236557) (lf 123153758814219) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 1008900881242652716) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 1130484879725854732) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943))) (node (node (lf 94569074278532) (lf 128655075131446) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286921) (lf 8264979114614571089974) (lf 5973286921) (lf 5973286921)) (node (lf 131407546245323) (lf 16442245152) (lf 131407546245323) (lf 131407546245323)) (node (lf 3473749) (lf 972878684648833046) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 936831191234428950) (lf 90117)) (node (lf 88858040197222780681601030) (lf 119859250413626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118761216090308) (lf 837769594705231926) (lf 118761216090308) (lf 118761216090308)) (node (lf 15772442827) (lf 138003608223776) (lf 15772442827) (lf 15772442827))) (node (node (lf 221195) (lf 327691) (lf 909828290939273254) (lf 221195)) (node (lf 1433767) (lf 1116978477548339228) (lf 1433767) (lf 1433767)) (node (lf 16040730831) (lf 1008908579568877626) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1130534362850115672) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1053936877918584843) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 864793387331960872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 9150639019429028773972) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 972878683709308936) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096901296) (lf 94566456524844) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668560) (lf 1130494775330652172) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440941) (lf 882782497476739084) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3514795) (lf 882790194058133530) (lf 1204359)) (node (lf 3288670247) (lf 123158724870216) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 918834387998048310) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307833036972) (lf 101166210834470) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 112711552966797) (lf 14630469643) (lf 7969876242132420296752) (lf 112711552966797)) (node (lf 4362477585) (lf 7822284264148849655836) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 9150539929242110165056) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 7231790284410349322248) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 1116992771199516683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 981901273039798312) (lf 12550824091) (lf 12550824091)) (node (lf 52232909905995) (lf 1117015860944076896) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1116994970222805044) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 1103486372243030036) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424567) (lf 101165002129428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 118759604551712) (lf 9463472261)) (node (lf 128655344124076) (lf 136353669906516) (lf 128655344124076) (lf 128655344124076)) (node (lf 59928551710733) (lf 100064014663734) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407076245678) (lf 1130534360165761072) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 864776894657298439) (lf 972888582535184458) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 954848891365916700) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 9150639008433912496192) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284696) (lf 693629114103578632) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 1053947873035026443) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1117019159478976552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020317460381850) (lf 16845283398) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 7453160222693544607756) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919820304) (lf 15704342568) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284611965060) (lf 112158642372660) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 843877) (lf 137998776188950) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 999900282278887444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3473789) (lf 828759099465662500) (lf 1237127)) (node (lf 97318390243469) (lf 1032292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 8043681238323460374586) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 134703328313412) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 123151745089547) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1116978477951549468) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070629994644) (lf 9150593979034708475980) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2105589) (lf 8191093033839028895752) (lf 2105589) (lf 2105589))) (node (node (lf 120407060603027) (lf 116556688949259) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 8265060173910305767468) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103489669972656136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 828752500785184780) (lf 3440925) (lf 3440925))) (node (node (lf 29140078338083) (lf 819252) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 128649974808628) (lf 48933166964745) (lf 48933166964745)) (node (lf 991273) (lf 1130514567479771162) (lf 991273) (lf 991273)) (node (lf 3457357) (lf 101165136347158) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 8191327228716233981974) (lf 155655)) (node (lf 88859811120685952352403462) (lf 136351925076026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118761216090248) (lf 8043645207327418089526) (lf 118761216090248) (lf 118761216090248)) (node (lf 7315742821) (lf 134702523777060) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 1071957877524906022) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 1071978771065200842) (lf 9150639005135377612858) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859795) (lf 5682227753418909384712) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 102258474123275) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 900825483422728232) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297288) (lf 8634085152666482901082) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195139) (lf 7969849198544423469064) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 136347898544139) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 837769590141796404) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 134699570216972) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 7674755338759085572108) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3457381) (lf 7969903251635556663322) (lf 1597587)) (node (lf 2751766537) (lf 13422805064) (lf 2751766537) (lf 2751766537)) (node (lf 129207314768067) (lf 8634031089679745056822) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960527) (lf 137999849930790) (lf 7449960527) (lf 7449960527))) (node (node (lf 918828892453732493) (lf 819211) (lf 7969930285327948841008) (lf 918828892453732493)) (node (lf 105564995961004) (lf 9150449837458353291292) (lf 105564995961004) (lf 105564995961004)) (node (lf 941365585509941392) (lf 8486484164185122619456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 954865381221548043) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 116556688949288) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844703002698) (lf 1117015861346893920) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 11543085096) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 954868679756480564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1103496267847827476) (lf 7449927719) (lf 7449927719)) (node (lf 3473723) (lf 6125057704176870785044) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 972881979022753824) (lf 10000375941)) (node (lf 26941055082509) (lf 126458467762266) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1053942376819408950) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909393) (lf 16845832262) (lf 909393) (lf 909393))) (node (node (lf 1695889) (lf 85768618082315) (lf 936853181466984510) (lf 1695889)) (node (lf 837769598262853778) (lf 1008892085149630492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369477) (lf 9150566955237920948296) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 747672307484590088) (lf 2056315) (lf 2056315))) (node (node (lf 50029859676187) (lf 954875276826345483) (lf 50029859676187) (lf 50029859676187)) (node (lf 96114251527134608856825886) (lf 136347898544168) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 1103463281693196296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 693631313126834188) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 105564659515436) (lf 3422871587) (lf 3422871587)) (node (lf 12027736542807803314182) (lf 1053958868151468084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 991335) (lf 1130534358420930582) (lf 991335) (lf 991335)) (node (lf 3342661) (lf 7674728321559367811092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 855785095276511268) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 16644030584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 8633995063081749282874) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 1130534361507938372) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 136347495235595) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577667223) (lf 9150639015030982262860) (lf 16577667223) (lf 16577667223)) (node (lf 2007229) (lf 747672309632122888) (lf 2007229) (lf 2007229))) (node (node (lf 837756402579759250) (lf 1117012562409111563) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 175926223028272) (lf 954857685714108460) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 1130517864806744072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 7453232280287582666764) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 1032244) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1117021358502264884) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084363) (lf 1130534358689366042) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211601) (lf 7969741119849947774998) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 972862187813208090) (lf 286739)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 8633941017687197483062) (lf 50032947060803) (lf 50032947060803)) (node (lf 893005) (lf 137999715713060) (lf 893005) (lf 893005))) (node (node (lf 86321394720901) (lf 12886007872) (lf 999890383050162214) (lf 86321394720901)) (node (lf 35737416622121) (lf 819740902544556060) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 900825487046672448) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 828739306377019400) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 119852807651339) (lf 12013723795) (lf 12013723795)) (node (lf 1414197357364863026) (lf 105559827677224) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15101272265) (lf 119855223963738) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 103364630364300) (lf 102265050841116) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161633475) (lf 1053942375476805684) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1130517865075179532) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 8191327223218675843084) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3441003) (lf 101166210138144) (lf 872488965)) (node (lf 12550774947) (lf 128656551526476) (lf 12550774947) (lf 12550774947)) (node (lf 1053962173398221003) (lf 8486484158687564480566) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826438324327) (lf 1130525563401519142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 15704342539) (lf 936853188446388286) (lf 647185)) (node (lf 105564995944592) (lf 9150485866255372320796) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 8634085138372831739968) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 828744803935240200) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 1116994970222805003) (lf 116558232961156) (lf 116558232961156)) (node (lf 864795044787617948) (lf 119855223881768) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825607806998102042) (lf 1117021358502264932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 12885426216) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 105561572507700) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 747678906701889556) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 118753161953312) (lf 13221666949)) (node (lf 1351139264859242508) (lf 15033204832) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912724082829) (lf 7822284280641524072506) (lf 114912724082829) (lf 114912724082829)) (node (lf 892977) (lf 138004682702958) (lf 892977) (lf 892977))) (node (node (lf 1433759) (lf 94560953106443) (lf 8191327250706466537534) (lf 1433759)) (node (lf 1387172460461588500) (lf 1053928081826021404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308434414017740820) (lf 9150620998433449492552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 936823494652723208) (lf 1007675) (lf 1007675))) (node (node (lf 50031738740763) (lf 1053954470104891403) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 94566456131628) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913288357382577569822) (lf 137997836353544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293463) (lf 8191048000041778364428) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1053962166686400564) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912811049) (lf 1130500273828397082) (lf 6912811049) (lf 6912811049)) (node (lf 3260743) (lf 936830091722801172) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083120300038) (lf 3506559) (lf 8191327236412815376420) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 1116978477548240924) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 954865382295502906) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 138003608223814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 123151745187880) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060287918230) (lf 981901275455766612) (lf 122060287918230) (lf 122060287918230)) (node (lf 69826975096895) (lf 828759097586614280) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 981886983952621714) (lf 123152013983755) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691421881) (lf 981879283478380588) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 666609718516678668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326241) (lf 882806691430170636) (lf 3326241) (lf 3326241))) (node (node (lf 11544076450) (lf 112162400469046) (lf 11544076450) (lf 11544076450)) (node (lf 5973352521) (lf 7379535399074901999670) (lf 5973352521) (lf 5973352521)) (node (lf 13355992209000642732130) (lf 138000520839200) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3375445) (lf 882806692101259286) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7453277323980437848090) (lf 1106053)) (node (lf 26940786663461) (lf 136352327729216) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 9150485880549023481910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1130534359360454692) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 13690830859) (lf 882806693846089776) (lf 112711552868493)) (node (lf 3288703017) (lf 9150422815860589019164) (lf 3288703017) (lf 3288703017)) (node (lf 101553310987325458780586000) (lf 8633995066380284166208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 7969624018563054534664) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 918834384642424843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341499) (lf 1117002666804314152) (lf 12819341499) (lf 12819341499)) (node (lf 136903762026697) (lf 9150639022727563657306) (lf 136903762026697) (lf 136903762026697)) (node (lf 3482023) (lf 999873890375745544) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 116558702215196) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181763) (lf 900822184887795764) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442787) (lf 137998641659924) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 693635711173345300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 104465953177632) (lf 1409392645)) (node (lf 15772115119) (lf 123159530176596) (lf 15772115119) (lf 15772115119)) (node (lf 44535388921925) (lf 1008906378800791606) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 138000521019440) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 385031) (lf 1032203) (lf 114361557975110) (lf 385031)) (node (lf 3557187619) (lf 8043735265026314502172) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1116998268758032448) (lf 14295916739) (lf 14295916739)) (node (lf 141303956299993) (lf 7969669054559328321544) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956091) (lf 128649974808616) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410684874907) (lf 137998105485324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749213) (lf 14630469672) (lf 35736342749213) (lf 35736342749213)) (node (lf 7822338331541218279556) (lf 109959619084340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387704486) (lf 1130494776001740822) (lf 130857387704486) (lf 130857387704486)) (node (lf 3408193) (lf 855785094202769428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3375485) (lf 828753601907441700) (lf 188423)) (node (lf 15906250925) (lf 15033417824) (lf 15906250925) (lf 15906250925)) (node (lf 114912724033677) (lf 8486367067296275890234) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 1130517868430622782) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 105557411561483) (lf 972891874627551302) (lf 1187857)) (node (lf 65425170161703) (lf 9150620974244193681436) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109380) (lf 9150539935839179931724) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 208915397509228) (lf 828752500516749320) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 87421711769747) (lf 1008922871206674443) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084410014100092207262) (lf 864785693166534700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 1130500272620437512) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 909804095509102604) (lf 3244315) (lf 3244315))) (node (node (lf 15235080355) (lf 13422362676) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 1035951066443415604) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121000009) (lf 134700509741082) (lf 8121000009) (lf 8121000009)) (node (lf 3195211) (lf 7969930269934786052116) (lf 3195211) (lf 3195211)))) (node (node (node (lf 109960357789828) (lf 123154362793995) (lf 7674638259462424887334) (lf 109960357789828)) (node (lf 1450159) (lf 954848888547082268) (lf 1450159) (lf 1450159)) (node (lf 7449731143) (lf 8486484160886587736122) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 8456142888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104726) (lf 1008922873220038740) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902398014) (lf 855785093397463048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 128649974808587) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 8634085127377715462188) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 1130485979237498892) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 972878683977744396) (lf 3260711) (lf 3260711))) (node (node (lf 11544076420) (lf 12214845494) (lf 11544076420) (lf 11544076420)) (node (lf 119311039013061) (lf 837769592960401462) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 16844898336) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 999900282413105174) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 972859988790263830) (lf 155653)) (node (lf 88859811084653856798556166) (lf 123157785346106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211803272) (lf 7379562420672666271798) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9224444023324234498250) (lf 138004682096672) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 614411) (lf 11543830572) (lf 936849888703545382) (lf 614411)) (node (lf 1564847) (lf 85770363109404) (lf 1564847) (lf 1564847)) (node (lf 14966972619) (lf 102263037919290) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 1008908577555300392) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 1053958869493825620) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303889002688) (lf 999900281473581064) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1279039888305586188) (lf 126452293746699) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 140752589619408) (lf 1130500272888872972) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457325) (lf 7453367388276404027404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3539297) (lf 936833390257684506) (lf 1335431)) (node (lf 2751782921) (lf 13422592072) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 8043735279319965663286) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 138001058676774) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 15033491552) (lf 936845484885590064) (lf 774704907479523460)) (node (lf 91880723694654925561987088) (lf 8043645193033766928412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 954868682575216704) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 666607516339306504) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 100064014286859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 1008922871206674472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 123153758847072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 128653330300956) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 102263037575220) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 1130507970007253012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 81368558338068) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 122058139484192) (lf 10000343173)) (node (lf 128655344107682) (lf 14228111444) (lf 128655344107682) (lf 128655344107682)) (node (lf 59928820162629) (lf 8634112154473037873206) (lf 59928820162629) (lf 59928820162629)) (node (lf 1076488969238724782) (lf 104465953628222) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 864776894657298443) (lf 972891881070067792) (lf 1187975)) (node (lf 12282388627) (lf 8486484144393913319452) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1053947874377547840) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 7453178234893030866952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 105561572507659) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705583) (lf 126452293746728) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 138002266234954) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 828747003226963980) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516225552) (lf 16643981352) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630151028807) (lf 981901273039798324) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121016421) (lf 909809595953266710) (lf 8121016421) (lf 8121016421)) (node (lf 3178821) (lf 1071957876316946452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3506557) (lf 792723699068698660) (lf 1368199)) (node (lf 130304007577765) (lf 128658296356966) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 900822188511789114) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 138001863196740) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 6711214091) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 981879282806915112) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352151) (lf 1053954470105088076) (lf 14564352151) (lf 14564352151)) (node (lf 2105581) (lf 6494001586253917896712) (lf 2105581) (lf 2105581))) (node (node (lf 120409073885339) (lf 1008926169741606923) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 8633995055385167888428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 134699301781512) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 7453223273088327909388) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 15435874356) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528713) (lf 136347495727156) (lf 4899528713) (lf 4899528713)) (node (lf 598057) (lf 1130517866014703642) (lf 598057) (lf 598057)) (node (lf 3490125) (lf 82468069965846) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 101165404782618) (lf 155659)) (node (lf 127005875298467) (lf 12483280954) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211803272) (lf 8265006136212335362102) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742797) (lf 138001058660388) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 882796791127900198) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 819740900799725596) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1053944575842664506) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 630578716770140168) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 105557411659787) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 918839882200645672) (lf 16644571321) (lf 16644571321)) (node (lf 15101272277) (lf 1008926171754922074) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 882780298453483528) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 10469310492) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 864791188308672564) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 137998105100300) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7969903243938975268876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3506533) (lf 8781587012478017601562) (lf 1597603)) (node (lf 3288670217) (lf 116561923440716) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478226456770) (lf 9150539923744552026166) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960495) (lf 1130514568285077542) (lf 7449960495) (lf 7449960495))) (node (node (lf 139275) (lf 15436144742) (lf 8191327243009885143088) (lf 139275)) (node (lf 97318457409680) (lf 864776898818342940) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 9150566950839874437184) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040055) (lf 675614713043927048) (lf 2040055) (lf 2040055))) (node (node (lf 85771907383428) (lf 981886979388424203) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 1035947767908483112) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844703002650) (lf 1053968763756265572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 426024) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1008911876090232884) (lf 117111478853827) (lf 117111478853827)) (node (lf 6912794663) (lf 1103503964429336596) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 6493992585651732906004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 999903577189629984) (lf 11074117765)) (node (lf 1351106279510409228) (lf 128657491050586) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12249124496039062568972) (lf 1116992771602710582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909361) (lf 138002266783818) (lf 909361) (lf 909361))) (node (node (lf 1302663) (lf 1053928081825431563) (lf 972881979022819390) (lf 1302663)) (node (lf 1387172460461703204) (lf 8486511165991677591580) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972254741) (lf 981894678385999944) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 101164196823048) (lf 1040507) (lf 1040507))) (node (node (lf 50029725442067) (lf 981896874993221643) (lf 50029725442067) (lf 50029725442067)) (node (lf 96114251527134608588390430) (lf 94564711301164) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451359) (lf 1103464381204840456) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 7453178237092054122508) (lf 3211543) (lf 3211543))) (node (node (lf 6644097059) (lf 123156845821996) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106405347334) (lf 1117009263874179124) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 843849) (lf 137999044313114) (lf 843849) (lf 843849)) (node (lf 3162439) (lf 7969876226739257507860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 882806693040783396) (lf 9740205138888510980100)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 138002265882694) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 8456044555) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 94566456066088) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 1117004866230616140) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 7674593206973476683784) (lf 1941693) (lf 1941693))) (node (node (lf 981871590655615122) (lf 119855828156506) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 175926223028256) (lf 8634031084182186917932) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 1103500665089097736) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 792710504929165324) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 102266795671606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 128651317035060) (lf 5973286981) (lf 5973286981)) (node (lf 59930565173323) (lf 134701180551200) (lf 59930565173323) (lf 59930565173323)) (node (lf 3244369) (lf 792716002487304214) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 7453223280784909303834) (lf 548883)) (node (lf 1035927981061849222) (lf 12885721152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 9150449851752004452406) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 1130514568150859812) (lf 892973) (lf 892973))) (node (node (lf 112709673787525) (lf 12885426187) (lf 7969930279830390702118) (lf 112709673787525)) (node (lf 3288719401) (lf 7084387479601361141788) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 8265060184905422045248) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 7231754255613330292744) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 6711312395) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 105561572507688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 8634112174264247173210) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 8781532959386884407304) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 105563585773596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 1116992771199516724) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1130525561656688652) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 828744804740546580) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 91264163037216) (lf 1409359877)) (node (lf 15772000419) (lf 136353133035596) (lf 15772000419) (lf 15772000419)) (node (lf 1053962173263995074) (lf 8634058111277509328950) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 16644104312) (lf 107764488126532) (lf 253963)) (node (lf 1466419) (lf 8265060165114212745244) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9150593972437638709312) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7231799291609604079624) (lf 2023607) (lf 2023607))) (node (node (lf 954848892909928580) (lf 102263037575179) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 123152013983784) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 128651317035108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 666609715362562060) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 13422362664) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 109957874253876) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 137998775877654) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 7674593213570546450452) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 972891874627551264) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 126458870415456) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 8043645209526441345082) (lf 112713566560397) (lf 112713566560397)) (node (lf 663601) (lf 1130511271360757822) (lf 663601) (lf 663601))) (node (node (lf 1695903) (lf 3489988619) (lf 936856480001867844) (lf 1695903)) (node (lf 1499191) (lf 1116978477548732444) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486509076) (lf 9150639012831959007304) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056427) (lf 972852292208558088) (lf 2056427) (lf 2056427))) (node (node (lf 85231410240267290920763402) (lf 112158642372619) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 819749696892747820) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321435) (lf 1103472077786349576) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 8781343810401557757964) (lf 3326231) (lf 3326231))) (node (node (lf 15235063971) (lf 12214255668) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1117012562409111604) (lf 48933166964805) (lf 48933166964805)) (node (lf 991333) (lf 138001058578458) (lf 991333) (lf 991333)) (node (lf 3293511) (lf 972858889278636052) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 8781650068370359042084) (lf 79174032212100)) (node (lf 4228243495) (lf 85770363011100) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 9150539925943575281722) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 138004682096710) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 864785690750451723) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 6711312424) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621060246) (lf 1008922871475208276) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 792708305905909768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 1053965465221333003) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 8634058105779951190060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401054597152) (lf 1103463281961631756) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178789) (lf 101164465569804) (lf 3178789) (lf 3178789))) (node (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 7822257256844736544822) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992209000642732106) (lf 16845832224) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3391829) (lf 101165136658454) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 7674638252865355120666) (lf 1204357)) (node (lf 22542605918217) (lf 12885934144) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 900819989488533558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 1130500274633703462) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 14228185172) (lf 101166881488944) (lf 95118293049477)) (node (lf 35737416605713) (lf 837755301054070812) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 9150503900445091135552) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 6051198663690790535176) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 981884780365135883) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 981896874993221672) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930377) (lf 1053962168028708954) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 954865381221548084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1053968771877191842) (lf 1103472078591655956) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3506485) (lf 7674539170375017906196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 107764488110112) (lf 2483134469)) (node (lf 15772115107) (lf 14227898452) (lf 15772115107) (lf 15772115107)) (node (lf 44535388921869) (lf 8634085132875273601078) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 1130514568956166192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 385055) (lf 85764591550475) (lf 118759604551750) (lf 385055)) (node (lf 3959873587) (lf 8265096193911231774748) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 105561572802624) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299961) (lf 693629111553441800) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1252017190627065862) (lf 1008911876090232843) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356211759) (lf 136347495727144) (lf 35738356211759) (lf 35738356211759)) (node (lf 1126021967331868874) (lf 16845283360) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 15033172008) (lf 53330676293661) (lf 53330676293661)) (node (lf 918844288368394372) (lf 954875276826345524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135255434215590) (lf 1130500273559961622) (lf 135255434215590) (lf 135255434215590)) (node (lf 3440961) (lf 101165002440724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3391869) (lf 747687702794911780) (lf 319495)) (node (lf 11611185293) (lf 15435874404) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323533) (lf 8633941019886220738618) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1130522266477199422) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 112155286634507) (lf 8191327257303536304202) (lf 1140957193)) (node (lf 65425170161687) (lf 1035913684658733084) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098997070630109332) (lf 981896875664425036) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105595) (lf 738665110377365512) (lf 2105595) (lf 2105595))) (node (node (lf 102815008792731) (lf 116554944118795) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327662) (lf 9150449846254446313516) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321375) (lf 134702523547656) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 936825693675978764) (lf 3277083) (lf 3277083))) (node (node (lf 1466531) (lf 14227767348) (lf 1466531) (lf 1466531)) (node (lf 5436416071) (lf 1053965465221333044) (lf 5436416071) (lf 5436416071)) (node (lf 8120999977) (lf 137999044624410) (lf 8120999977) (lf 8120999977)) (node (lf 3342667) (lf 828747003898052630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960827576454) (lf 10470088732) (lf 855785095410728998) (lf 109960827576454)) (node (lf 11879702695) (lf 981870486713958428) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 981886981804605498) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 936845489248239752) (lf 1008900880973791243) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1053958868151599188) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 882806691161735176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888187405) (lf 136348502524004) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118384) (lf 1008900882987483180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 1130488178260787212) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 999900281742016524) (lf 3309863) (lf 3309863))) (node (node (lf 30239321546787) (lf 105565599039546) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 8486340043499488362550) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 111058526748704) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 855766397270605846) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 999881586957139990) (lf 286725)) (node (lf 88859811120682653817520134) (lf 12483067962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362699776136) (lf 7527136373262611120182) (lf 114362699776136) (lf 114362699776136)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 11543085067) (lf 972878685722574886) (lf 1155085)) (node (lf 1958063) (lf 6863008536317934354460) (lf 1958063) (lf 1958063)) (node (lf 16040714443) (lf 8634112156672061128762) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 94566456066059) (lf 5570224147) (lf 5570224147)) (node (lf 12886417590) (lf 1035930175722176552) (lf 12886417590) (lf 12886417590)) (node (lf 1549291054346960968) (lf 1117009264277127252) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1053936879261270060) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 909804095509413900) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3228003) (lf 972862187813519386) (lf 1597575)) (node (lf 26940786647049) (lf 128656283091016) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 8265096208204882935862) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960551) (lf 1130507971215212582) (lf 7449960551) (lf 7449960551))) (node (node (lf 918820095555379332) (lf 15033171979) (lf 972874282441424944) (lf 918820095555379332)) (node (lf 106114751766673) (lf 864776897073512476) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 8265123235300205346880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 7674512142180183867400) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 864793387331960843) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559227) (lf 116554944118824) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 666609712812425228) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 900825483422728244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 909808496441638932) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 936830091722489876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 104458302767136) (lf 11074084997)) (node (lf 128655344124066) (lf 123159932829786) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535388872717) (lf 1035927978309894198) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 104465953677374) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302673) (lf 918820090991050763) (lf 1071975470918910040) (lf 1302673)) (node (lf 12550824099) (lf 9150566931048665137180) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1116998269160849472) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 7969687068957837836296) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672815) (lf 1117021358502264872) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 138003608412254) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7010456379322219577356) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1032232) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 1008922871206674484) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040457) (lf 1130514567211335702) (lf 6913040457) (lf 6913040457)) (node (lf 3195205) (lf 855765297758978068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3539325) (lf 7674638258362913259556) (lf 1122313)) (node (lf 103915728511117) (lf 136355146301546) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027648652) (lf 918836585276473402) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 1130522266879852612) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 126450682626059) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1008900880973791272) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716441) (lf 1117004865827799116) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 828753600028393480) (lf 2105533) (lf 2105533))) (node (node (lf 120409073901723) (lf 119853479051275) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 137997836664840) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 828753600296828940) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 15704342580) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 8456536116) (lf 48933703852101) (lf 48933703852101)) (node (lf 8120770601) (lf 972862189759823898) (lf 8120770601) (lf 8120770601)) (node (lf 3539277) (lf 828753600967917590) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 84667093221402) (lf 286731)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 864791190724673590) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1130507971080994852) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 936839987327451174) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8486322014807327686684) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 1116994970625966138) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 6051162634893771505672) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 112155286732811) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 954868679756480552) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1053962166686482522) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 10469408796) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 981884780365135924) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 909804098797781004) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 8191264172823892541452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 747687700647411744) (lf 873787397950718084)) (node (lf 12550791341) (lf 123158993305676) (lf 12550791341) (lf 12550791341)) (node (lf 981897982156300482) (lf 954863185017077814) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523735143) (lf 1130517866820010022) (lf 8523735143) (lf 8523735143))) (node (node (lf 253969) (lf 15435874315) (lf 104465953243198) (lf 253969)) (node (lf 864788446912544912) (lf 8043681221830785957916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 981890280339488832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 6051207670890045292552) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 102261292744715) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 1053962166686400552) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844702937114) (lf 1117019159478976612) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 12214255656) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 105559827677236) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 1130525562193559572) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522875) (lf 7674584206371291693076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 107756837699616) (lf 13221601413)) (node (lf 1351139265060642852) (lf 136354072559706) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12249124497688531337228) (lf 7379562422871689527354) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449747505) (lf 138002669437008) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433735) (lf 85770362912779) (lf 7969930293024530235454) (lf 1433735)) (node (lf 1387172460461703188) (lf 9150593952646429409308) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308436063486623812) (lf 9150593976835685220424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007723) (lf 882780298318970888) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 1008918473160097803) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 1053936877918650412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913153249393756454942) (lf 1130485978969063432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 11543543852) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 116556688949300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 843817) (lf 1130493676758532122) (lf 843817) (lf 843817)) (node (lf 3211591) (lf 8191237155624174780436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 936849888569327652) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 954848888546983964) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 918836587021303866) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 138002668585030) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 94561490010123) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 102258474123304) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 981901273710936148) (lf 16577716375) (lf 16577716375)) (node (lf 1153058959936815292) (lf 7969741112153366380552) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 981886983952629915) (lf 119855223881739) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1441187619047604256) (lf 9150539918246993887276) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315920) (lf 1130525561388253192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 7453277316283856453644) (lf 3244321) (lf 3244321))) (node (node (lf 88255274378863047984037892) (lf 105565330604086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 136347898544180) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 137999715434528) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260753) (lf 7969786155846221561878) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 828753601236353050) (lf 548899)) (node (lf 1035927981531652230) (lf 126456722931776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 864791192469504054) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 1130517866685792292) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293082253) (lf 13422878792) (lf 8191327237512327004198) (lf 95118293082253)) (node (lf 4362477615) (lf 837755299309240348) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 918839883811356736) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 630578719320277000) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 136347495333899) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357364863002) (lf 109957874253864) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16711885001) (lf 9150621008329054142554) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 936823494653034504) (lf 3416479) (lf 3416479))) (node (node (lf 103364630315148) (lf 109961632350236) (lf 103364630315148) (lf 103364630315148)) (node (lf 1017928978064244931) (lf 100064014286900) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 675621312663830548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 972868784883023904) (lf 2483101701)) (node (lf 15772115117) (lf 13691240524) (lf 15772115117) (lf 15772115117)) (node (lf 1053962173398212802) (lf 9150566945342316298294) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411994831) (lf 1130507971886301232) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385035) (lf 16643981323) (lf 936856486981271620) (lf 385035)) (node (lf 3691421747) (lf 918820092602056732) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 1035933474257403968) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 675614715594063880) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747780) (lf 918839882200645643) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356244535) (lf 1053965465221333032) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 136347898544228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 13690830888) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1053952271081603124) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351)) (node (lf 3350935) (lf 792714902975676436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3187075) (lf 999917870841004064) (lf 1105927)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (node (lf 130305886871693) (lf 8265006138411358617658) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 138001460543550) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1695919) (lf 100059182333963) (lf 7969930296323065118788) (lf 1695919)) (node (lf 34638307680279) (lf 85770363502620) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 1117002667207360584) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 6125057697579801018376) (lf 2056411) (lf 2056411))) (node (node (lf 85232590831888008332066826) (lf 981901273039798283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 8633895976193365557292) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 1130493675550572552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 101164465258508) (lf 3162395) (lf 3162395))) (node (node (lf 1368227) (lf 12482723892) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 119855223881780) (lf 4899528773) (lf 4899528773)) (node (lf 827465) (lf 1130507970409906202) (lf 827465) (lf 827465)) (node (lf 3342663) (lf 999880487445512212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900799099506311300) (lf 1105931) (lf 828759099599880230) (lf 900799099506311300)) (node (lf 7449468967) (lf 819740897712701468) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 954865384040333370) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 128649974415400) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254427451542) (lf 8486511196778003169364) (lf 135254427451542) (lf 135254427451542)) (node (lf 14093884496544902529118) (lf 7674638242969750470664) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 9150566939844758159404) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179345) (lf 666609718919331852) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407))) (node (node (lf 11074289796) (lf 12214632502) (lf 11074289796) (lf 11074289796)) (node (lf 5436416009) (lf 8043618185729653817398) (lf 5436416009) (lf 5436416009)) (node (lf 13355992207901063921738) (lf 138001460477984) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3424597) (lf 936849887629803542) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 909828290133966874) (lf 1335429)) (node (lf 2751782949) (lf 112163608428616) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 918834386253217846) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 101166210785318) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 14227767307) (lf 855780690921766960) (lf 112710479093893)) (node (lf 4362477613) (lf 7379562406379015110684) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 918839885556187200) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 1008906378532012043) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107355) (lf 1117004865827602472) (lf 12685107355) (lf 12685107355)) (node (lf 1117015867454554312) (lf 1117012562812010586) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 7969930263337716285448) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 1008908577555300404) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693667) (lf 1130494775867523092) (lf 7315693667) (lf 7315693667)) (node (lf 3522869) (lf 7969687075554907602964) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 12348604448) (lf 4630618117)) (node (lf 102266259734690) (lf 126458065109076) (lf 102266259734690) (lf 102266259734690)) (node (lf 59928551710789) (lf 1053942375477182518) (lf 59928551710789) (lf 59928551710789)) (node (lf 1076488969238724782) (lf 1130517867491098672) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647199) (lf 774704900767711243) (lf 122058139484230) (lf 647199)) (node (lf 3959840803) (lf 954848889621086236) (lf 3959840803) (lf 3959840803)) (node (lf 1794259) (lf 8634112159970596012096) (lf 1794259) (lf 1794259)) (node (lf 136905775325369) (lf 828747002958528520) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1252030385236402182) (lf 105562176782400) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 69823350956087) (lf 8456536104) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967331868826) (lf 137999850315814) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808796176) (lf 819240) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954873085387358340) (lf 112156897542196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135255904018598) (lf 1130507970141470742) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506497) (lf 909828289731313684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3416479) (lf 7674593222366639472676) (lf 581639)) (node (lf 12684992653) (lf 15704342628) (lf 12684992653) (lf 12684992653)) (node (lf 1062963875027697860) (lf 9150449853951027707962) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 1130525565012131902) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 119852807553035) (lf 8191327260602071187536) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 9150638988642703196188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 9150566957436944203852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 7674584199774221926408) (lf 2056429) (lf 2056429))) (node (node (lf 120407194837147) (lf 1053958868151468043) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299327646) (lf 8633977040986658373676) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070927) (lf 138001058430984) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 972854491231813644) (lf 3326235) (lf 3326235))) (node (node (lf 1859747) (lf 14630469684) (lf 1859747) (lf 1859747)) (node (lf 44535120453641) (lf 1117015860944044084) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778593321) (lf 909811794976522266) (lf 6778593321) (lf 6778593321)) (node (lf 3375437) (lf 693636810684973078) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960827576452) (lf 10469212171) (lf 882806693175001126) (lf 109960827576452)) (node (lf 12819243183) (lf 85768618278940) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1008908577824047162) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 94564711235595) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1117009263874310228) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 101164197134344) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635348) (lf 136347495727115) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620231151792) (lf 1053936877919043628) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123709958062288) (lf 137998104789004) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326247) (lf 855760899712466956) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 8633913996089433210934) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943843) (lf 138002265882656) (lf 16040943843) (lf 16040943843)) (node (lf 3178841) (lf 882787995034877974) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f46e8522f8dae1b542198d8d08a639ba916c0eb01ce354a65fc6d5197e18bc662522b806a01aa914ce2d0b6639b23c6c78d011d1cb642c872ca44f3744912c5b31bb943fe33986db21fe210a911d17f0df54886349917f22d91c7638e88690f31487e3138d1ca43b013405251eba3d61de290dc73710ae1caa90cc0430149321e36c86d5191218a464352078dc2010c02281948e1300cc389806f040a1c7c00b87090f9a0f228f4c47f240d1dde23b847b1cd91c563eb80c30e2a1d02389c7770efa1c24389871f0faa47a290bc73b0185485606187370e761c24387871f0fa247a68f4806ea427212c3e852118efa206c3ea520f80ba017c715520d838e091a905ce3b241316cc90152078dae1b548d752058dc21b7436c86890cfa0bfc1c1835ca4070e2c1e75201a2fa47fe14291fd8052091a8fdc05d0db21b5410181c723f30a1412351f788f638ea8fac06b000a04ea3c6c72d10b21e328f9c04500e947c623f80d8a3df212c3a751ed8c52271a8f5c84b0e750506061873b0e1e1d3c0a047938e261e4a8f4c0090791479e42b874aa38b016c8e251e380d6465606191950e3d4786144918a8ebb20ec3ae518b8db21b548c551dd8db21b540fd82892317075c1234e538db20dd4173835c83f7477470d8e53231638d40fd821d23c507ee0fd91e0a3cb0b541b39136a3c3394c8cf91e104b2390a8f1cd71008644728f0d1dd1c3638d40e4919f04921b6436a8285048e00a48de8deb010647848ef80eb1c09478636c82850daa091c012918b08d2463c06c81b91d09477e137805d0db2030c8cb873b06ce1c3c1ae877905aa080a8eece5304ba467a8dad1b50eed476e0d1813aa3b3073c0fb51d78e121d2c09e5137854a44dc101519b90ae1dda3acc8590eb1394e6cb919f23ae381406f919b04fe020412486d90dae1b5412b82471c3600a4016803d237a37ac0bc808b0e561c243ab8e5306c203540dc81b5086e3a146e58e7d020a149c0ab4e53a33e394c8ebc6e10dbe1b6436a826b050a47428c5d19f0dc21b7c36c86d5018e03241b082a72316475613591d183a2091a8c5d19f0db2031c0648361054e390c1b3918b0196092437086dd0dae1b5404d80f501e210cc7408e05070635c473e919b05ce01640428e3504de08848c9511388721b5c22a84531cea39ac740805f08da0e1c1e991d11d0a12142b185652225474e42b87cca3a311b402f81a7239f030c39d870f0fa20f1a8e6c76b0381460e37086dd0db2460a8e5c0c3239346543b551c78db21b5c0b7518d8d1219f4031806505fe46328e2c1052387030c39d91c18e1e1d3c09e51bf81e201d28dec1b122f946ee3a8883b0ef546e609d806b236f1d2c8dac8570e3d46ce3b691b190b21d12729c3751ca5467e36c86d5233d46be2298432a35b1c4c3be51ab837206d427d51a9808601d28d3c86d1063217c41851a585d2051a8d1c77d01861c4c39f51a18db21b5c8cc519f850a090a0fdd19b1c0907ce0f9801f03f546761ff9184a337066436c86d7033606746f58dcb233304440b95197854a030c3c5919590ae1cda8c9c0ef054a1e2c3848737018611b473a5191809602928c7c4791ce9463636c80cd019e0d928c5c6d9018e03241b2518980ca0a248c3c1cf04214616030807a907f1364099471b8e3620fa8c1c0c901ee0e0c1b05181809244228bfc8690e3a216e42d86daa2fb1b6436b817286bf1a1c33e84f686bb0d7c069835ca2f71a741d884da8e2f0c543d287a70e3a1c5c3ca87a1059a45e610f82dea2bf457c3d251778d3a1444363517583b2076c3485173865e45228b8c69b0a361b0a8b7c14f02fd45b635087988f2f217c3cb51638db615cc8b1885ca2d71abc34d8701060a1b1a8b4c7bf06d9459e893802ea2cb1aa437d516390be207a3ccc6cd0df51c663cc836d0e321ef28b0c86922bf21ac3ca515d859e44a636d91290f31456e34986b8908f211c33947f790a61fda0fac05103e9456640788230f59455e3f9880790d6201a8aac7190f460b828a9c6d9064a0b1c12051518ec6453e4298798a29b00a4015859ca297077c1438240a29302640c95147850a08fa8a2c283048112c630e842708bd129e25380cb0961450e354833f05bd450619281d1227f0a14120513d80c203dc03a513b821204b2636cc670baa31b21f9c3f31e3e0f7478c43f387e60f8478b5139825a00a40fb51378eee215c3c551358d5a1b22899c32d0ddd44c63e9912f90761d42896c0d1005d44ae36d88292253214c430512783a607543485125890a10da891c6ad0d8544862008076a23f122406c511d80c201d2409c8571025446e084812ea2332d741948c5ea22f120425751158daa1b646465113878e444624d87cd10ae1fa227cc4f90d0213ca887c57b0ddd443624084af018e158a885cd690a4e35ba883c38d220d442603080f907fa01da883c451220b11fc21751038db60dac42e885f0f75183636884150c1a14ac880c6db100e43fe435885aa1fb0a1c12150fb83ae08fa87cc6d10c3643de12790f58db61e1442088628a97188437745338da2152c29984770ded43ce0878119032143c642690ef90d621a2876c11902d943ae34986a50d7143a625d84bd005d18b6315862d0185439e36982bd066e0c4a872c1d705060862871c6130891438614f8615049d338e24a849919c5) (ReplayFast.packedGroup 6 0xaa2504c17502f248746c349a58daa1b6412b824490a3016406e808b00da212691b872e904f041409d46b98db21ae237dc065230d1ae60d8827f06c119d694880c28b230cec1b5441184f6091a1c1c6d50db24aa2083c07b0df606cc0d8819901aa1c5c35c8383060a0d9c8d086d70daa29a452689e714ce2144083927f1b92152437a8a57252a372a083c0e50daa29a435086d914120ae434c807b222a1b5c365841101fe00540098107020205c493c81750f3e06fc3e1876f1092212c33988270bba17442c8441181ca1b5c36a8a4d11661b645048a6900b201ec38b82d50cea1a1c09d874b0ea2215c41d876b0e7a462c0e281750a9205c472f802b02160d1421b8daf018639ec0be89a5082211ac6ca84e11466116c73f48518dae1b545268a691bee380c2a486f514ae4a5470246fb8e2e1ae41c1830506ce0164033807b23420b5488a86d70d1219f436586d50db205bc8be817501fe042c5348a0913ce299c15c88512316366c952813b251248b437d8df2a54b06ac0d4916d062a4a2e43687a790be1e9a944c03500b21d2c42b871f0bce01b28c5c05901ca06740df813b1ca747bc3b748518d720e0c36a807b13ce1b6450491a1222a1b8436586dd10a236f41bf8227066a48d2428c07b23421c5c344867d0df70dd4181827d23150e0e35c807b23421c5c37086890cfa1b741c182fd03624a2c88a822b1c191ae688a86d5255a286435c836b044e394c4f346b98dae1b5452686d9141229a403d91a10d961b743dd87bd0f82217c42987c30f4e214443a83150cbe199c37d8547251215245338a570d7213f42c0527780a207da928c0c7056101ee38b91150dc21b7493b8dd300f635441108dd51ba20b9c6eb837f255901ee93b8dd300f63664030804500ea032407c92511bca193c6f551d980a2476293bc07b1b3249dc609c061182549de6a892af24ee4abc38b91150d1219f436a92b505fa0c1495252b5a56a09f488a82251ba14ad603d8d990212445437092b51ba208746e78051025a064c951c0f325454ad638b82eb1ba94ace3f892b18f6e1cd2957c6d9255e09fc1b081b5037237a46ea928906194abe6eb92ad8daa1b6495652ab9b9e03cc13182a8a43b03cc131921ca54f4a0c3de407ba55601ec9538e538d961b5436c8a691412286419d923480f74a9c88a86d50db24aac6ea830d00f63544113821d1ba637447298dd7255b29a4504833b143101ee08e86750daa1a1c03092ad134a1374270851b009201ea956c0610dc2065490391bea5571b544f352a983ae0a0c12352a78e2e375418291150daa4a962f18a66934b290409089a4a547098c15652a184fa084294fc6db109e217c42e529d837e4a6e8e0876ea5330074021819702e1472e8e581c2a52320ec39e4717a5221c5c36a89f9068629a294bc0c7019a47ca94ac6e10dba1b541bf85830502499a949c6411b95461e13e91868e2f1c5c948c6d50db22822947c6d906ea0d7238bc6d50e2e27e2946c029003a07da945c6d70db205cc0b786e10052007408581f104c6065a943c70f1c39202643687a590be202238bd28b0d520af488a86cb0daa1c5c9468699062a1e943d487af10d6214c3e187950f4621d416682e103d204e469986cb22ca151c36b867d0daa1a1c6878549250e3482946d28b0e2e1b545f5928d0d964a3c3d0528d857a1aa436582e102724a348b2928f10d94a3636b86d517a619f434385470a924a1c5ee47178d524454365871725194a3e42f87a724d54a3636a85dd17c51c5e34982bd0e2d4a2e15e86d517da1a6488a86cb062a1e9443587950daa2fb416681e91a690b7e35282df04460daa944c5470dae19f436a868714d229342a48a57250f145427a528585420daa941c85310a14a0639f80c2a4ff375c8d08dbea4fb46846ea47f590be1fd293dc69924f30ae416751158daa270a609c0f723e52ffe1b386d50db2304c5ff911498bb1b5436c8c1318b949de1ba8dd498271b54609833706863312609c6d518960cec6094bff867e2ffa93ac2b9059949c636a86d924e149ce0d88364a4e30914121802901a645f28d0c1af234149b636b86d924d949be36b86d9006600d46c48da524db042c0c38170a4d70af41a18314a4d31b54146926789061902434c86b10d245b23a2c74510b21c828c1c0c72305442e8858d50a4cb1224320526389060362928c04524a1498623c8e2aa4bf1b640da82e906c949761138e06a43303c490c525b851a496636a8640a4af042c8de5255818e4642929d25324aa35e40bb8d7ca4ab05f40bc8d98a4a7366c6e6817b1afd48d634c9234a4a3018436a8075019619028d2c063036a4692927c6d50c79493606a8640a46b0ae491a524b88f611c4234922f0eed2d16917803300d52d065a086291689477e14286d90daa090c1238249038e477a924c6d70daa10cc9178439248f00cc046524590961de2921c21b0442355a900c6d9240149063b7923790961c8a915c05d044248aa387c6d90e1e48060da82e9050a0d92387d1e1240248dc6dd870f033a37c291fc64f1c5d480636c86d5010637440d89200a46f036c0738d5900c248da387d1e11b76016c8ee923b04e6030c39d870f0e9e48c491ec05b027948ee23d8e2aa473016c0a0523781ce03846ac91a91b0548c607f8105246148d6166915f062948ce43587a4a463)) (q (ReplayFast.packedGroup 6 0x1c3e36c8b010c630cec57e462b83fa37c219cc6d70db22fdc19b833f18f90a4e36b86d9181632bc1a18c5483fb0a4c19c81fd0c5618c416a928f1c4918c63158293067207f491892c31ba2034c8c58179222a360a315c339052607f409c80d501a61b5470e92050c821c3a0fec1b901ca4b0c0cc80d500b21b5c36a862b104e18c43b78771109620ec38687230e9e1cf43a8806b044207fc0fe8dd31c82020c08280c3003211d41c292888ea3066402c8005027918c6413862b037203940cc8059038a06fc0ba878f0e961d4442b883b0e3e1e2c39e877b1b3201ac0188003000e00cc01c86311c8215ac6d746318332035406380d30daa09bc15280c3040a092431880a50c82365a6d7c0c71b0a38e490d8e3e9b3306e407292c30332016411081ff1ba63904041856b018638fc8fb92691c851e3e0cc80e5037e05d43c792c300b236bc6e7813d01fe04046cc805102591e3e36c882701ca4b0c06980590daa08743c8871f0e46215c425874b0f1e36bc6e9826f054a09241214daf8332041409e48278c560b5407292c3033201649478dd5020a269470691d70f2118ae9618199259e18ac6e98dd506ea4aaa315c199259e039402c8105104e462c3a5817502f2215c955871f0f224b1c1ba862a8f23016410e803700d518ae6c3921d1c190ce614980e52586066402c83390f224b3c3158dd71c6e0414413918b0e9605d40bc8857248e362438f806d243a00dc707462b8f220ce409c86890cfa0c0c14992c301aa034c34286d50c56041c3208deb244e170461ac629188d18ae0cc80e504ea46e410e80d501a6016437086d70dba1b540418105104e462c3a8874f1076212c955873d0f620dfc06183490c82053c965862b18691e4619c92c3052603940698dd11c4e04148e0918b0f22360a19cd2c3052603940698daf1ba2389c8e08d8306721e460ba81771b3e1e4492a529d81aa034c92c47918492016488a825d1c3a381c1388227006e0a940358341a46e1e3a19cd1c11b064b0c6e8829301ca066406980590daa1b640df83390ee20d0441d8791048e090c88a81d1049238747038227054947069618dd101060a4c072819901a61b5436c8179037e1dc441d873104860924019808a8673041404183389b5f4b0c072819900b20b646eb81051b5e05d494e4dafa5860b646eb808301ca04e40cc80c700b2491c9648e5b259a00c40198037007236247078e55014a029c90e824908aa4a5472c822104de11ac8cb429381ca04e49618199018e016436c836705260b541ae8daf05b2375c04191c1248e4b2472d92cd006200cc01b80391b12383c72a80a7243a115494a8e59044209bc235919500e54b369618dd7020a03940cc805925994b2692392c31bae0414072819900b24b24966c06d23af475c38f52c9818e00c401980391b12486c72a529b81a61b5436c920ca48f0f4494d8e5b248e39541ec8e56a5370f7c72b5247a586375c082808301ca066406a80c700b204f43a588570e561dac94d81c10aca12a421c845b248e362294dc0c702ee05e46d28d890096486e22d80a6a3834b0c36c82d506ba0b646eb810501ca066402c817523824a6c0e051c18dc24b0c0c986d905aa0d7416c8dd7020a066406a80c700b2159409e874b10ae1c7c8e083d11cae0f641ef8e551cb6116c25451c18dc24b0c0c986d905aa0d7409c80e500b201cc11092c9252936be1b386d905260b541ae8e27066e0cfc506433982aa47043ad429386ce03949618199018e034c02c83392556374404188270e961d4442b883b0e561c7c39e8daf01860a4c703803700d6089c70e82a9243609249668d82852703940638059052601ac01880331b0609740524293a5863744041836701ca031c06982931c3a48741548d830492498601992cc9b5f498471981b91c4e0da46d78e1ca5574b0c0cc80c701a64b3c95582b11ba54aae0cc92cf2556039402c88270e96215c38f92b51b0a4b1c019821d00d54b3e072822104de46e2966c17901154b2e4d28e1aa58f034c704433986ce0ce437092c303264aae02c81992556209c3a588570e3e4b1c10e822101a63824964c0d322294b1e072819901a601648dc806b04de00dc88a8e08a5570394961819901a64aac8dc826f222a374a955d2c301a6088410e92ab1ba50ce637092c3032605d407281390332035402c86d70daa37440418105104e1d2c3a8874f10ae20ec425871f0e7a1d6c0aa8157067238b421991e908aa38ac7178e2907be00e4036433981060664344867d0a4e38cc0dc83031c4e2ffc19c8417018549b601980351b0649b46cf52c580b200e41f8806ca58706cc960d1a10cfa1a1c27d434d8332031c06986f5069a0d9c15852bf81a61b5436c920d040546e602c91f510361df41018013000e46e28fac0590e4e1d4c8fa51bba37604ea95ec47d231d47ae8f5820897ef1b5c36c8c3906762fda95dc059027d4ae64d28deea56f190470251c9818647240e252b5818e034c15852afa22a35ea956c4791b854a9623a80c2a52b38dc16c8dbca4e71b6413f9272a3a347bc3ad4e098daa1b648e88e08934b07444d2529181ae12ba944c4371c791f2642587c8a4f31edc3eb521b84da44528c3c3750561445636a86d904b2090a6d7c6d508d248ec71a8d9b85021902534d21b0185295e0e881f0949b1ce40614a3381e6) (ReplayFast.packedGroup 6 0x53c18880912492360c69d8d850b66088416d4ae18dbe1b5436c84670146322436a8ae0a4b3016471a8e751c8639ac110803907b201ba6a2c34b1b260e0c6a24d9383fa1b5436c80db01ce03740748247004a036423f8e3f222a364a6a2c151066a18b433e86d50dae0d2c34285c1257a069c04180590db2030c39b88570e56351437a8243048e00b40e88437086a11fc92c8c89829e32343138c88a57300cc04752598872092402c80c30e6e215c395867d0d0a170436a80912226028c570cae10c4e2b72889cd931b0636346c083df0b6608745a24d45810607f436b86d50db2090c1238249005a074421a8e1b0872444c01b808f1b2d0d2e92c826d02a2149c73e92bd034e020c02c828504f6396471e86f501ce030c39e883b0f66351495c834a9a8b054495e8083034e496413680590a4e09ec71e80e7070638b41108e7d050a39646a285250d960c4491482db81861cec42587790e4608240e682db0c9243fa95cc3691bfd4ade06582b0a55f39f4342867d0db24aba92cc1510a4e39f495e81a70106496407380dd1c7a44546c852af8b8248a464452ad8c9e38f292cc0590daa1b641c182471c5a071c0e882771c2a0874914872282a34894143925902a12fde073847317ed054614381509ca311ac02c838b1ca1491e02c8e5187be0f220a8d2471cf639fc739838b07be4ab40a88e5e94db0dd472841518db239fc074808300b21b541c182471c66071c0e88e19043a00dc037871f10ae1c1c00c8151029a29b2956d2471ce60f7c23580e9010606948d152ab8b4e18f28d1c0590daa1b641c182471c66074413a91a31c31491e1439246a527039c06e8d84a51f039c23c85ad17ed463e8c780c2a4c30f645a252478daa190493085270cfa1a1c243924709f5498636a926724c14a2602c83df0799498629381a70106489473b846f237639b292cc48324b1497e01380d8a4ab033c1234a6d9cfe11ac207808302921b8436f91df1c8244546ca8463032610f453652479cb20a3492f8e4ca46339b4912c6d90daa0a1c123802d0dae121c21b521b8906485636a9205850e19028ebc487086e00b48e0c287048d46ee02c86d50db237fc73b80e507060a1c12383df1c5a074413a8e152347030c10e8037231f1cec91b806e9c73365c8f48e809bab39d46fd877708e205e49174db38dea29423a0c741018536be6e485271b8d3666425870c8aa71bd42a9451f89b2147a09ec059027932fe36b86f50a4e2b2262ac2d50421302e91b87ec97ef08b41f28b4580b24852413c71507990b5e16e82d721fd07f61c181fc8eef1ddc73a84731cf91d4672f81b71b7d18ae39b80c283fb035406986d50c8207f40da862b0c5b18b413b82791c4d18b671a82751cc118ae316862b2586066406980590daa1b643a88e351bd63a148c7808301861cdc42b871f048e07443c88e1a8ea318b431587511c664b0c6f480830332035406980590dae1b5436c8247005a071c0e884371c3239ec10e84770e4616cc73947518c5a07f40da86e10dae1b745a2837f17ee1d444138df11c4e38b470e86f51815209e069929b104e088410e8e0898170da42938cae904f11f40cc80590106030c39e883b10321cec42587790dba1b840da837f0e46080c16a8c550dea302c4138dff0a4e0ce262ac47d03323964293862f0aa5302e37a882706d2302c19c4827810611f436b8caf104e302e2938e3c97ef1b7437081fd036a0dfc23e92c30332034c36a86d91ba2375c6e68dd30dea08841b48247128a071c4134b4588fa18b49618b451ba24b0c0cc80d300b21b5436c8247222a26940e38d7d1b9e020410e92250e452d1623e862d03fa06d40cc80590106030c39e883b10321d445fb8df7168a37fa5fbc47d0c5a066402c808301861d4439e883b10321cdc42b872b03fa06d406986d50db2302c37a8bf70a4e090c88a824924c23642605c08301a61b5436c8243222a09249308d8897ef06642a94b458dea149c2a9475181aa034c36b86d50db21cce21b802d048d18b606980e501ce03746f991151afd07f631581fd2586066406980590daa1b646d98dbb1b92020c94d92ad048e07446dc821d253a372c13b862d0e46039c06e92af1b791c8e8d182048c5707f40db8dbb0c56088410e8dbd134a36e2315c1fd036e36ec0dc8dbf1b6a1a2433e830301aa034c36a862b17fe0ce4949929b258636cc041827501ca066406a80590e461df440d873f0e4e030c20b847108f62d146e3472384ea1b641018337067e2c22315c1fd036e36ec94d81b91b7e09d406a80d300b21b5431582050b4e19146e5862d8b66370a315c05903fa06dc0dc8dbf258636cc6da80e501061a2433e83030332035406986e10dba1b543be881b0e7e18ac1bf8c5d0c5a4a4a315c1fd0efa206c39992c3036e36cc0418db501ca034c36a86d90486445412492611af507f60fe862b0e461d42422c47b1bf51c8e13a82d9108a1c8c9618dcc908b087411092b91be51d460fe87511bed209e13b805901ce030c39d884b0ef2081431385a7197d1d460fe88271c0618ac9618dcd108a1d449618dcd0106066406a80d30daa37d41ba8df301ce4adc6f9847d23bd211606380d3044237d48c38df2904f06e46fb478f90be211433947518c5607f406a80d30daa1b641ae82d50e4609dc95b472380b204140cc91bb257d))) (q (q (ReplayFast.packedGroup 6 0x10dc0168410885b11ec36b86d50e6e1cec42b884b0fd21f4424d83c7079a10e41c2842d24512b661ef81ed029a1cfc1a7847b0cfa1a142e086d702a207f42b18565010601641c583c70f9a1f4442b884b0fd21cec24d841515b214960a980c304da09dc2924ad98daa1b64943414d83da0544244834f029a48bc56c8b418c9e38ea56cc1fd01ae1b640f68ad9029b07b40a88489069e1204342867d0daa053472d92c31c7e478471785c10b6608845a052c383fa035c36c81ed02a212040a68e5b06c20dd472752bfa3c24ab63278e36a50f321c3178c8ca4931cec42587d118d70f7c02c8c6a9b3f030c39d884b0fa20f7c635c38b078d05361c18151091205340f6834f090a11a4342867d0b821dd40a98c69990e16cc3278e1c8eeb07bc6cf92ac83df09cc13b8e1c829b0e0c0f6815109120d3c24284810d0a19f42e081ef0eea31a4889814d033635fa634c6df010e10f423186d50db231ac637863318d107be234808302a6053c92481ef222605360f6815109120d3c2428469029a360a924c1ed02a212241a7848508d238b40a6c277029907be019838b087a0234397884b0fa207ba917c4811cdd07b60f680e501ba039c7358df29d07019413e80d89cd7444c6bf4e6787c60f647334e3987d6126a718c0731c5349040e24d438daa492216dc1a501060b6a3c6c3e307be39e42bb8e768eeb48a4643464587c63a0a2d7c48109123a020f7c0590ee907b60d2815101061b5c36a86d903da12142198437087200b41c685af07064894123824504f609243228e751c5638ec7328471044200e4917878d03dd191623d846d1cd638e492c80391092023a2d7c6d7090a1b5421b838d070a009c016833500b21b641c19225048e18b413d80c30e6e1cec42b884b0e3e1f4492c86450b5e38aa322c059078e0f3c1ec85b31c5107b60a886450eee0e0c0f6477587be0f1a0f6d28704f206940a8814d1c6239b40d280831c5614a413c8059018607b406785af8e76212c3bc873710ae1e2c13c81fd00b21b5436c8e3b044207bc12482450052071c10182d505b2051c6e141ef84f20a941b48dfa83db1b5436c8243048e09240e381d10e76212c3bc873710ae1dd413c80590d96350c71d8e13044200dc0f781ed040a080c30882b70b5d38c613c8083034a0164061873b10961de43e88d9f1c5a48a471e8221040a005c1e74d9f81060164061873b10961f440fe86d7071634ec70e8d4501ae158c1e383e307be360671885771c5d351639c88590e161cdc42b871f0106016436a86d9048e007c01481c703a2381c01b8227003201bc08183e307b2367c718883f1c5134ee1c5805901861cec42587d11a890536041805901861b5436c827b134a444c12182470492071c0a68e6d0e722164385873710ae1cac04180591c26363401b8d3a829b020c02c80c30e722164385873710ae1cac6c08037252638b46c1838b02994a4e02c85b3043a1c8a6c0c73910b21c2c39b88570e56020c02c8e151b020e2c019814d829a022a943c1510c8a39f43bb8383066a18b40d2808300b2030c39d884b0fa239d4930c1fd0dae0e2c93083e307be3a0c74084810aee158a930c059078d497e39d884b0ef20e0c71a83350c5a07f402c86d50db24b2c13d821d0392091c101802500520b5416c81471b95191636a84890c8a492614586408c8b364c73091150c8946ee11091a385b246e288ad1151cda11ac90d8e6ea22b11cc236921b1ced398613882751c3919166c98489034a020c02c86d501861cec42587d10ef239843228e6980b21b5436c8e2b1c760a1c1238221038e0812730c48900b21b546cd838b079e19162d382870c89366e90d91ba9b27122439fc6d51b350b6e08282d9247105460a882db1d0a3984739847b01060e0c71982770b66364c39f8e5f034a39a26c9c2db1cc2039c6c9827b1c8139a61c18e331cd239cc88a8b4504423902734c6d71ce60f641ef8e69220e39fa88ace7303fa09ec8d1834b07be39fa730c2db1cc20394701511384f64452730c15105b63a1473d84771cc21cfc72f4a6d83fa1b6413f8a6d06c11cfe04181fd00b21b5436c8383050a38cc123836504ee071c0e882d51c320874101877d10361cfc061819b1c0539861c182db1c66054474280591cc239ca2d8c5ef21fd16be2d885af21fd398623b8083034a09e4061873b1cab212c3e892089a8b16cc1e74d3ba572022c209814d829a0062644c34b1c012b869438e2495b3395c3d9c36106ea392a292c1fd0db2389c3d9836086971b5c36a847f01f6497c21b42db8706054416d834f06964af40d380830dae1b5429280d704da0a1413d84371cae389c71b838d0b66039c11092611ca914960a882db069e0d2c0fe86d91b261494316827304ee0d8470e87b386ea3892292c6d70daa1b64123802d086a10e421b847f03a2090c124867d0d0a170495e81a701060164061873710ae1cac95c911308aa028c57086d50c5218bc643814f15b10d3e8ee8e6085b70e0c1a586d70daa351406b8437005a09b406786d904f6091416d80e701d24a4c8f48e3e85b709240a8867d0daa1b5c1a586850b8210dc1c6802b0866149495e81a7010607f402c868701861cdc39e885710761c7c3d992590dea2b8424691e905b60d3c16a814709f50b6e041805901861cdc42b872b0daa1b5c21984390d96) (ReplayFast.packedGroup 6 0x1b542b58e5c8faf05440fe827f0db20d841ba87d7033637d23ebc7d702a2477436c827f03fa0d841ba8e2503fa054413f86d906ca0b541b0837506ce020c02c82770b66030c3ed8737043a215c6fa8e0d0ed628240df47d783fa054413f86d906c20dd424187d71c9d1f6e8f580c28faf054436c827f03fa0d841ba8e4b02a2121c36c827f03fa0d841ba87391c9a0e2c72886d904fe07f41b083750296020c3e788590fb6106421e91131b0d05463eb814b02a21cfc72b834f1cda389a0a8c1510fae396c713814b0dae1a1433e86d50906395c2e0882798f60d3a3ebc15102961f5c23488270e7e25b4557c6d708d207f42b1814b02921b8436a87771cde10cc8f491070aee12840c98e651baa39c41f78aae92db07f423d87771d0209ec1a54827904e4af4742847b243d209e234873e8faf06940a8808300b21f5c4b6873f0c5a030c39d884b0fa2191456c8e2b0fae05444b681a5010601640fe873f0c5a030c39d884b0fa2191456c873710ae1dac38f86d70ac615946fd81c10f2205d40bc8e13243a3632322c6d703fa158c02c8e811cea15dc322882692db052c36b86850cfa1b5424084890b5e48bc6c48e2e8faf05440a581fd0dae1f5c39f8c871c6638bc71a86f501f625b46444c87834a020c02c87d70e7e18b464380c29b3703ec6444d1582f232fa643c14b0dae1a1433e86d50b82487c92f8c7b8b6634523ebc7d70c5a366c0d2808300b2030c39e883b1032052c342867d0b8248040d2808300b2030c39d884b0ef2035c0a586d70daa1b6464385b318f634641a1920da41a082a643c1a50106016492f80c28faf035c0d281510106016424384831cee38bc737838b04ea030c39d884b0fa20f3c39cc6d52555054664387391c4e05440a587d70e7e0d3c72b8e6d8dae1a1433e86d51b1316cc2e08d159a3218a468a47d78296020c24484851cae0d3c72c85b307161f5c7284d4390b21f6a39cc739190f11a423684710e7e39d239cc1510e721cfc3168c86991309ec06c4c878dae07f439f8083034a0164061873b10961f44635873710ae1fa42b185650daa38ac16d8dc309d239c41fa849b087232242198e6c98d701641ef88268e7306940a8808300b21224242862d01861cec42587d10e7238ac6358e2c8e73020c0d2805901861ce442c87db0e6e215c395848501ae052c36a86d9190e0f7c6a18e6c990f020c0d2805901861ce442c87db0e6e215c38f8489090a052c6c48e6d1912321c20c4d898106069402c80c30e76212c3e8925f0b6626945a28e51043a38520a8c1511b12395a958c46f1ce536266c4815102961cfc90fc6d70d0a19f436a8e731cea170437a921f1a31492602c80c30e6e215c38f806f000e1c8a6c4c1511cae054402c814b1b12366a900ce330aa638d272ecd0d0c52342a6cdc14b0dae39cc7158e750dea2694709821d166536260d2846901ae020c36a86d9090e39b4715827501861cdc39c885710b21cac3ed8d4399121064004911304863634124808e991310f48898d8c990f0164004806f043a269470941518106016423683df02a21cfc3168c891cbe069c6434c8982a21cfc31683df08da020c02c81a5190f030c39d884b0fa2209a5a0d1131b05209e1e383cd070a0e2c96192291cf905461ef846d010601640a88e5f1c4e069c5a0834f0c5a16cc4134b4181ae11b40a580830daa121c72c838b0fae2c1e9558e508faf1f3c42c87db083210f40f6d1131b110546236808300b206940a8862d01861cec42587d10e6e215c38f83df08da054e02c8b0682a3121c0d280d707be11b404180590daa1b640a680c304ea366c1c5911304860f1c6c182490fae10f495892b8829b016439d884b0fa20f1c0d280830716366a0a5c1fd0db205440f6814b01b6039407380e91bee37cc13f83611c020dd42408c8682972d040a586d702a207f40a6856302a639bc2bb867d0d0e13dc9008e4a98d3496c1a74b41870612340a5815103fa05340f68c89069e054c5a0842d8dae158c344867d0dba1b6413f836106ca16141ba84e905fd054e0a581ed1cad052e0a886d703fa05342b181ed010601640a5842d02a6350c1a791e108f638dc6348df704e60f8c0cd8d8181861cdc39d885710961c7c3e88b0780da00241e34153885a052c0a681ed02a2020c02c86850cfa1b64644834f0b8211ec56c81ef0fa2212c39d80c30336054c6f98df10b6608845834c89829a4852634ce5b0aee3972216c14b029a07b42168d43257e0d3a216c3df08da052c36b815103fa05342b1856503da020c02c9215069e07bc6348153018649242164c698cfa1a142e08c6882970e0c0a5452581e63a0a0a5c14d03da054404181fd00b21cfc1a7847b0a4a360456c87d110961cec061819b029637fc6fb8a9984fe32220a5c1ed029a1cfc1a7847b010607f42928d8100b2054456c87d110961cec061814b02a6066c3e688570e56052437086d50db239ac0438033011a10540c98a9895b311ec36b81fd0ac6016456c838507164b0c914878d07994b0e36b86d5086d360636c826d04ee18b41b08e2f06ea03ec643d18d01b12b6623d86d703fa158c02c83c7079e0f8c2d98d808a4b07b40a6873f069e2b649618059029a054436b81fd0ac615940f6873f069e0f7c56c842d08f619f434285c10106149464352c38dae1b5436c9229250f)) (q (ReplayFast.packedGroup 6 0xd2e90a815109124b040a5848903de120c570846900b2374c6f18de51bba09c40428d9e82a3054413d882682a30e0c0a8834b03fa11c456c415186961b5c36a86d9250e0d2c0fe81510c5a11c438447158db227c4515834313fd1c263bb814b00b237ac6e88de30b660e2c4d283cf1b9e1f540e4821d10361df4102447184f61b8436b86d9160d0d2e1c1814b0e1211c406b81fd0dae1b5436c834b0ee911c606b814b03fa1b5c36a86d9090211c46f2434b8cfa1c2406b814b03fa1a1c3eb834b0e291f5e0a581ef02a218b406b81fd0dae1b5436c847108d2035c0a586d50db237ac6e88de3010a269488982471b9e35f40e380dd25251c2638480d70fad2cce02c8dcb14da38d256cc14b1bb91c2606b815103fa1b5c36a86d908e21c22536c2d902751c261c1814b1bd609e41ef80e908d237442d9814b00b226948898dcf1afa08743844985829637ac6e885b30cfa1a142e0827901d211a402c81ef1bd21bd44c280c30e76212c3e8928882a3052c0fe86e10dae1b64140896d15c205446eb8e5b238e05cc011810b15b2052c6eb926f00b211a42438e591cae0e2c53641518daa0a04320896d029619f434384891666054438ac7151bc92cce14087d68e2b468427d41518706121c1408715050207f436b86d50db211c40a5848903de11a44b68ae105021b546e8827502a12c1e8e381730046042c56ccad901b12b8607280e91c012b66079819694db0f7c536806c9413474c38f496d89061cfa413c14b03fa1b5c36a86d908e2375a3ebc14b03fa1b5c36a86d90eeb11c46ee4715829607f436b86d50db2378c238d1fd02e507be0d481ad1b9246846f44151a556016404287151ca1052e0a580e701ca37cc0a580dd01ca39aa0a6c7590f9d052e0a5815103de053423891dd23c2191491d82210ee90a4e19c8292829b07bc0a68151029611c495e86450f1611ec3eb478b8dc21b5c36e834f070638d41bf8e0504420da45884645a3ee390a238c1ef03f711a490a41ef82a2052c0fd84710c8a47748f081ef0eeb1b5c36a8b330c522cba322c1fb029a11c4146926903fa1b641b282d506c20d9c02c86d50706467c1238e2f0492071c110826f226d11c61c184711cae11c4715847112da020c02c87750c5a07ec0a586d70442191473a862f16651916061873710ae1e2c36a86d90fb61c8c16a81c70672091412482a488e319f43ba86850b82052c36b86d508e2209c7134471829605343ba8a0912da020c02c862d01861cf441d88190e76212c3e881fb08e238d43228ad90aa638ca322c0d708fe35141c58e2c88e31dd44b6862d08e219f434285c102961b5c36a8c7b029a020c02c80c30e76212c3e881fb0c8a4a3c74244718eea25b431681fb0daa1b6406b824708e2090a504c67d0d0a170436b86d51c5e31ec740496d834a066c6fb4775a4361dd23e6c43909551dd60fd814d0daa1b647178e5b04ea0a1c1238243034a11c60e3824912d907ee0a8814b03f611c471d91e11c3a390c36b86850cfa16cc2e08b2d043a0a14704447183f60cd40a681511c7e18942418c6883f7054471d81511c6e0694041805903f6390c13c80c30e76212c3e8814d02960e0c7218e3f0eea120456c41fb82a2053490d8e3e829b0534238846d08d648c473a41ef84422b820a6c1fb03de05343e6496d81060164061873b10961de40a58221232e080c16a83388f9b193c73a41fb82a2053471d41ef829a07f436c81ef051a0d940fd82e71c9507ee0a88e3b24b6020c2448e2b1ce608840d391de83df0e0c0a6921502a2020c02c86d501ae12242168e2b1cae09d4061873b10961de49558e68829b05440a586d70d0a19f436a81ef029a47840fd85c10c9e31ec70e414d870605440f7814d0106016431687cd01860694956834e8f9b1cec42587d118d51dd633e86850b821b5c71b8e1d1c863904245c6f50b6634620f7d215029b0e0c1ef8151029a07bc24581a5069e193c71b80d700b23874704896d0b660874389448b82a2053424581ef8c5a07bc0fd448b8dbe1b840a886d501ae1b64246814d0486091c0e8826b005a020c02c80c30e6e1cec42b884b0e3e1f443e68a0909161dd49308e7c94131b5c36a843508aa193c92c47cd9c3a382472181c92525053606b815103fa016436c8489029a02f40d3842d1c6639041b0836504420d9c16a80d70daa1b641238243038e092489b414d8db2035c0a6848707be054404180590daa091c0e88a09190e09bc7168e07006e089c037871f10ae1f345834c8781ae054402c8e1d1c7a38241c58037043a2abe0378a6d8e3e215c3e683c694131b5406b86d903fa0d841b382430492121c02c80c30e76212c3e8877912da493c8cb85a704423944716496d83fa035c36c836505aa3874704821d23f5053624380d707be054404180590daa1b6412381d1029a389c71b8e0f04de088401b918e829b0f7c0a8808300b239840a680c28faf2abc73947b39ca607120a8c38302a110b60d281a71cbd05460fe81510f6611a4216873f04fe477423d8e6f06961dda216c469091a11b421692b08f671f5c3d981510db209fc0fe836106ea463472780fb01b11f5e3d9815103fa1234216827f066a1b544b68641069d1ece3eb81510db209fc0fe87b292db282424686dd0b0625b45364a0983fa09fc36c836106ea37d24b6c14b0dae) (q (ReplayFast.packedGroup 6 0x1b648ea824283f71b5c2938db283df1b6414386d5048e0744121824903da39840d2808303de38b471e8e151bfe017410d836901d607ec8cb41ef83da1b54143924d0dbe1b8436a82870db2090c12381d104d6071c0148025049239840d28083015e07ec0f7848901b203c43ba8d5a83df1b74370837f1cc2069404186d70ea21dd407880d90906160c907834b1c5e37c40f78e328697020c0d28e6109161cec42587790dba1b841bf86890cfa1ddc18182930a4e0d2c70c821b04051dde04181a51cc2122c39d884b0ef21b54955820b05aa051a3bac0af1ab2354c916924300ba0da48cb4751815e1b5c36e86d91ab637cc72080f10a4e036424185831c7e15ac6538c790676343235cc6850cfa1b5435c407780c201da39fc4a100f11c56057862d1ab519d60e18aa9154a1dc420b86748e131cf406146b98b7a18ea316c04300c246fa03bc51300ed122e2458e3f1c0239fc07592a4891711ac06180ef01da37ca0f7c3690a4e15ac65341ed8daa1b640f780d3033207b46eb8de31ba2021402e8275253a37ac4d291130486091c23b8dcf1afa092400f803d091610b406f8dcc891702bc6a88441087a37648848de488e334546a441ed810607bc06a920f0e7e1ddc2388e591c4e0d3c72b929b071616cc2458dbf020a07b44d28e0f007a1c52245ce2701aa1cfc1a78e570b6619f434285c10dc21b5c09c87511bee149c0f6911302f2064c56244718cfa07bc06a873f0d0a170434486d508e238b473e92290916035439f8e7d245219f434285c10dc21b5c0db8e7b0dea4abc68c814f15ba444c0c9447183de035439f862d0cfa1a142e08777241e020c0cc80d30dc21a2436a86d908e20c0c38489a52226090c12381930492071c3ba877d1c5636ec6f88b411c0e0e2c0828179007a037c00c86b901151df616c8dc31b6a36e46bd85b301be087c39147758eea1df42d48e2a8efb16ac3bac6d70db22ff4619814f151d1c2633e86850b821b8436b86d91c6a372c73a82d90b5a2ff4619814f2226064c547448b8606371c16c8c35188911c60f780d50e7e034c36a86d9036e122a0f7c1ef015e11c46a841ef83de1c2238ac0190e1621643e792028e1302bc6b0847181ee1b6436a827b0d0e091a0f7c083034a07ba188c3110de243fa0f7c1ef0eee483c36c86d504f6091c01282430492444c4d287150e961c24238474f8db22a4c543833b15111d2e07d848101b11c560f786d90daa09ec245c24709161c2607b8686891719f434285c1015e1b5c6ac8d711ace442c2458d6e83df1b6436a827b048e02bc39f80cb03de1a1c6a841ef8e7e032c36c86d504f6091c05781ef0d0e35820f7c08303de25b436a827b0db2090c124824722262694907873f222a032c34384708d7336643974471815e11c46b44687804a007c03a4471815e35646b58d571a9209d401e843d01c610b6534808e83df10b46eb8d9303dd10b66c9842c8697149c6d782d91c6507f618885290de217bc2f590fe82a302bc6a980ed1ad501fe024807e8297010c8df41078ad6153a057c383020e07f436b86d50db202bc8ff8172815f05441a580af017a041c0a581fd00b21b5436c8dd11ba608848cf8285048e09241b08365038e47921a5c34b08e20e0c3434471820e07f407280e9153211c2343c34b03fa1b5c36a86d90d7205cc015843701ae1a1a35cc34b02a2041c0a586850cfa37446ee8dd3044248948ee85c108f616cc47391de86970e0c08386890cfa0d2c38491a108e21ae4939837505fd1c26072814b1b990d2e1a58107050a1a1e36b86d903fa05cc01486d5048d0d2e0a88107066a052c6e98de31ba20d2c234847718d10d2e110814b1bc602148ef810682a3041c0a581fd0d1219f436c827f06c20d941ba927d05fd041e08381510706389a19cc0590186016439d884b0e9e315409d41518296041c93f8151033a37da0a8c151020e38dc0a5927f1bae1b5c36c81fd02e6042c6d2847124561c7c42b874b01fe04f2083c383020e05440a58059067202bc05f81ef090a4b0c3848385071a46842748dd91ba637746e88e6700720884557433982a239840a583391c76377471580e7234208843be433982a2041c36a86d703fa19f436c8687067246840b9802b086e121427d43399cc248940a580591bd6374c6e8922708f6039c110833925860e346ec83d924921c4c00782048673052c23f8485130a3792083c3830e2a2b648d0870902a20d2c38a862d15b211c48d081070eea38ea083c34b0c5a054438a8ad923421a2433e83030296041c19c864508ee105c3c54339a4e2092404286d70db207f40b980ff238e05d423891a100b2030c39b873b10ae212c395871f0e9e2ccc3eb833924da022c6c1806b04ba497219cc08500b2030c39d884b0ef21cdc42b872b0492052c0838221232e189c19c87230412105400381c905b2023c6dc825d1af51f5e02c8dbd14da387238ac3830e291e361b481be8e2b0d2c0a8862d0fae46843848151069618b43eb86d70db207f40b980290d1219f48d0830308e21ddc343882713e2158c27b85130aee1c541ef878d1d0238bc0428d3a93e30d2c0a8862d25821f5a413c6d50db2035c12347d78eee052c6f58de31ba21f5c0cf8dcc8faf02140a58dd301ce34ea3bed1a31b851dd671691bb1b8d1c260d4819f1b6911c607280e71be5) (ReplayFast.packedGroup 6 0x1f063e187c08f5f1f0c3d7479f8f861e7a3c4c7c30f111da63e187688f8f208c41047b79046203a3dac8230ff51ec641187e48ecf208c3b3478b908220d23c2c8410fc51df6420882a8ce721ac339477990d620ba3bbc7b710391dd63db88048ee31edc3f847578f6e1f2a3a8c83b10311d3e41d88028e7f20ec3b8470b90b21c2a39ec8590f8d1b6e43386da8e77219436d473990ba1b6a39bc8630db51c4643086da8ce7210c33940198e220062386c70d00311c2e38580188e0f1c1c00c4717820a016c8ed45af833616ba38ac06525411c3e34c92748d971aac8b846c98d5a45da108c065042108660328218842b019410a421380ca084a10bc065042d0c9636c83248d871a6c36144dd8d3a137229fc6d70a7d150636b85408a871b5c2a1453d8dae14f20a3c063028d01f6030807c89c71a7427144df8d3a137a26dc69d09b5138634e84e08c0b1b54302407980c201e2362c69b0d891b1e34d86c88d731a6c36345458dae1512344c06521c919d60578d6a8c8b02bc6b34635815e356a306c0af1a9d17ae14692628b5f020c081817702a914a62b683f51c61122e2cc802e88e3116c25544178f360e06420878486fb039c915434f8a2e448a1a5c27101d60da41524311a3de1ec216bc563097e150a149c81b0f6909161c086e706f9071e3db87dc818707b403a86d904fe0dd4928836080ef215c3ab407580ee030c03a81ec82a30204070824b007a022a061c38300ee4684344867d06061b7437080c306fe0c1a03ac245038e01843708075237e031c0a8424582164a5c8be4243820204ea0fdc0f30561030e1c180c283df06cc3a541ed815e357a061c077018602bc0f68d60818701dc8d086890cfa0c0c06181eda27a071e02286e10dae1b6494c4151832e471a061c1490e2e468405786d70daa1b646ac8d691aa6353c02e8275010a067c16c80c31ae211dc93889a5222609ec12382491aae352401480df007a10b48be8415036630e437a8d6e8187021402e80af0daa1b64140896d1ad6054423580c30e76212c3bc920d05021ce203bc38300ed052e01683c080f7011c89e407780ee374402e8de3010a07b46eb8e611ba601ec36a86d91b9a067c1b480eb029607bc6f584770446465c1248627048a071c39141ef9bae37440f784731bb907be075819f00ba0214061873b10961f4424486d50c76169c9018ddc829707b403b8dd70dba1b841bf8dd31b9a0da40a5921b0c9a37aa0a5cde91b9a02bc6a880611bc601ec36b86dd0dbe37942c1856b194e105464a814b08c501de03b81ed1cb207bc0fd41fd8d5243fa0fdc34f0c9a38da0f7ce2703de122435c41efa43637dc0cd80831c6e03ac02e826f1cbe11d4061873d1076206429381071cb501de0f781ed1cc21b84344867d0dba0dfc03b81fb1c5a38f473e8dff00ba0da4075848b1cf606dc1818dc718ba0b643148c1683f701dc06986dd0dc207b41bf81ef0d1219f436a86d903f6151c0db830304860d2c12e82931be234f46f98e051b6a37bc16c821b0e1e07f2149c2490d1219f418182930a5239840d280830d960c441b480eb18ba105c23885ef0bd616bc69f8dbb05ae07f22d7cc5d00ba465c314821b182e0b646dc44719c6a386c02e821b232d0c46344867d06060a4c29486d91c3a3504721929503fa2ffc30683110c52300a188c293029e0cec3a780a3184507f614985290d961b641888c5c83f707b40f781fd1c8607ec72040778dba1b840f6837f03de39840d28083015e1b5c2388d691c5a38f473e8dff00ba0da4075848b1cf616bc043804301e218d42b180770b0a19143b8883b0e7a492c061463588d21c522d7ce3d1bfe03ac04186e10dae1b546c88193069605e406b8aad1552158c31a85652395122e0578d6900c237fc73e81a501061b8436b86d9257a1bd40618caf18c21cdc0a78857155a1dac9038193038603c42b585691cee448473c44718dba1b840f6837f03de122c0fe84710b5e02bc3168d52862317bc2f58bf10622305a2d7ce61034a020c05786d70dba0da407585af1c6a356491d804301e219d42b180770b0a19143b8883b0e7a483c06146759c6a120491f45af81d60da40d280830dae1b7402e85af08ee030c39b88570ed619d402180f10e2a158c32280770b091c5602e86d50db2035c24082430492097432791970436385a33ac1a5010603ac02e847701861cec42587d1015e48246b345af80ba03ac1b481a5010602bc36b86dd1ae2010c07885af0ac601dc2c286450ee220ec39e80c308e639d2322c56501e2010c03081c302ea1cfc05345af80ba1b5436c80d70b5e090c124825d2326086c70d44719cc2069404186e10dae064c1a580d70ac615942388df11c0a21146bf805d01c2030c39d884b0fa248246fd4471834a020c1b480eb0c8a360c0bc88c308e119160d2808300ba11c40bc8d9708ee030c39d8e551b1911c636b86d50ce907f636e86e103da0dfc0f781fd0c5a02bc36b8d711aa6442c6b783690dea32ba0fec6dd0dc20dfc0c9834b019e03240fe86e1032611c47028e03197e47cc92941fd8dae1b2c36a86d906d219140fd8d471b2a05e45528a95155a07f455446458dae3a146cb852702f22a92238c0af1ae2354c2388d6e8917398470e8df30c8a390c38a805d034a020c6c280df01861cec42587d124150d2e37086df0daa))))) (q (q (q (ReplayFast.packedGroup 6 0x44e614f91029ae335c41e351378a161dd439451358dfe1ab428a83070d7136266c483cca24700cc21e808ca2430144099511f8f8e1cea534c04114d1445614280d8a227441c79b510b87de442626685068e8b0fbc266874500d9439608081051e491d163a28124a1c7045c0b950a38f760db2742c05b23853a0602a81f69cff01540174e7d8b2a1acc3484e7b819603243204e7988f616a41e44e7783620c84142835a9ceb0c848a34e738f6e21cc406878b0c5217c4738c6630ded39be286851307750ace07980a885570acc06482aa8f7b453c3de4e6d8146065a57cce6d15f217645f24e6d8bc6175457a4e6b8f8e21ca734c7010ddd04de085816a826304dc00e81309ccf18a437c4e658c22216a730c33b0db61ebc18b4e5f897245ea72ec78b0be9396e14283629cb312e426d4e578a2238e272ac6970e6d394e28c8e389c9b03d42564e4b8ed2060a1e1c6990e6d0ee61dc80210785390e07a80a89c830adc3cf82cc9c7f1ed439d4e3d8dfe38ee2aa85809c7312e426e4e37896e143426e45f58c1217d271ac4b909c138ce19d83169c6302041284e2f8c2636e2716c6b509f538ae35a82fc85c30adc19f82e09c4f1cdc3c585f69c3b12dc26e4e1b8f52453c93d4e198a8e14fa2fac6290be9385e19a83249c2b109c29e4e138ece1cea707c7790fbd38360b2853e9c13192c37b4e078a9214ba702c083010a369425a880b1c071fdc2684e018ce20c626ffc6a122b537ee14283609bef213c8ad4df5a5061344332915a9be7125c6f8c613089537be09584e09bd305946f2c4bf0a7d376619486ee9baf14342c04251853e09426eac1210305374e3f3878904a5373e3c587369b9b1edc2984dcb8db619848ad4dc990b60ae491983189b8f201c6d24dc38f0a20326dfc2b9063136e604280811b7136f60428dae9b774a7c8ad4db9892e112a0c0c083010206f40c04db5901636ce941915a9b5f161c2fb4da5896a14c26cfc7850ec91f5602e87d5242646b490b800f0409366604284770c55365e02780a69b2b1cb43e74d9387160f946c6c3c91b1328240374d8780b6208c898813a9b0b05f40454d8384e20da41a44d7f8b2618126bec27106d24a0414983489af700e41ec83c91ae328240364d6f9ade429c1f790a09adf0f641f190a29ad73e442d98f869ad3010c0534d678abe358625f853c9abf06bc088816a9ab718842324d598a6e43b262ac08b18aa07026abc1af028d354e0d482d90275354625f85550a79353e0b5816f023214f26a4c40100f9122e2cd848a9a8f128403c4d45a36a081213fc27f06ea34ea6a0c4b709b5230e13488c29a7f48741318191065e0aca69ec1c90f2246d41014d3b81f60ac268cc30f06c93456237862a9a1b0de43774cbf80660fac223806d109321240464ca7836e051a64ad1e72399321e14082a898f7035c2544c35837230d263cc50f096e45ea635c56d093531a61c383c6900b018440245eb836a018c2f54c5d8382023462ac72d0ed931161c783be945712245154c35851a447a619c7470e5d308e019806a97ff0ae41894bf7888e02325a0c4d9077d2cce8f3886a960f00b40fb4ae1859a1e5c3dd836a95bb15b40e0437786ee1bba56cd23310b5217e42f871e958b0b541844aa98c561d0438f927915512abe1fa8072955301bc552c009078d2a662b481c11ca648f254ac77f24f20f2a547c62b239929b62bb84ae94d313340924a2b851a190a4f8d23d23a2055a4d2c02503e12616187835a92db13641e148e7870e0f22461c45d015121ae0d181052479219e3e086da90cb1fa424d48638c3a1bba430c08b0e5e48dc035485fa3ce04f242ec0f508b602a242cc72f10af47bc91e48538db61f041b6438f87220e3c348485180d646dc38b484b851a0d8a423d17f0ded2116022911c90871f1c2b748418f621cea41dc77b225e04ea180c6b505f50be617c8683060120d690883c88673019419c452980b214a2216c08108591c8e02e87228fb701743ed482f8d9a488a415c08517ed20a6137928e8e27017c389482781d238e22a9c47d0aa50b6e13a82da904711d490148218d9a488240ec08110a1206e34d91349033014489c480f8db24502121c19d0485201607b91a8827b067409e4803833a4b3a400c46d248d1fee04092b88fe31b4c91a47e58da649aa3f1c6cd22c901be02c806e80d70164035407180b201c2036c05900d901ce02c80728beb1b3c2fa45f78d9e17da2f9c6cf0be517c636785f08a5f1b44297452b8da214aa2d2c6950b490556041815484070174101408f8102023a0abc08302ad056604181588797017c1e543c980be0f22045c0810115106e042841a878f017c1e343cf80be0f3a1e6c05f0799081e02e820684170174105420580ba0812104c05d041104fe02d813e8277016c09d4419810a1062046c0810119024604080908fbb125c87142d18d320b42167c699059d0b4e34c82d289ab1a5c26a44d38d2e134a268c69709a10b3634c82cc883b021420e46f78d9a1bda189c6d3062514c636885308a5b1b4429643198da60c6218bc6d3062d0c563698314899f1a5c26746f98d9a1be237ec6cd0df90d3e34d834e8fb3018c8f947d790a6211a3d1c8530f451f4642988288e73217c39c470d90961c323e5c84b10011d1e42587468c57215c315470790ae1c1a3e1c8570fb1) (ReplayFast.packedGroup 6 0x432a7e6c06521224b2c8474fc987ee0fe486d4eab8a3e22920e6c1cd00c23a9475583f71fa53aae03081cd1d4a3f5c1e892f30aee3f541f78eab1f9123867cd88e11f493aae7d28027003638dc2aa83bb1f9e116c7cd88e1831e3aac79a41cd839a147c1e88fcd25720f7c47092bd1f5d23860328fb5043a23827e6c3d1039a0f641f183df1f993f3e06880cd018a008c0b9816d065611c40cb41ff82f207fa7e6ce371f9a4b747e74fcd9c6e3f3496e8fca9f9b15dc96e8fcc9d5705e443e41cd80c23aac28f81cca5c712bc75341cd80c207341ea8ea3114a3aa61e885bf9c6e4b720e6c06107a23aa40e68e370aee3a9c96e92e2839b018497992e51d4d072e0e681cb0ce5147e0308565093216fc28f92f31d4d4c163e99213225e485c006923c8a3f15942df849907a2034406280610a3e12bc78b52fb865e04b2790c8b50bb622a228fc5bf07a2034406284af0a3d260e345867f09ed147e24c86bf01a2033c03280611dda147c78f850525f6260c2d986431e41147e030849907a21afc28f930387ae3c42980c5390ac54bfe197830ca5fb09d48d152fb8a0a13fc4b092f98d6242b22dfc5bf09320f4406880c507ca0fe41f892f9095e436a97cc6bf01a2031428f84af21a916fe1f2849907a2034406292f88b7716fc33f85baa5f312bc7e952f787f20f9485e52f587b242da979c3d125714b1e96292c6a01f063405241ff810200cc046872f0e5648dc8f7862b00d607fc09d4c3382fa30ca7a5cf4b201e05ec7ac4f4b82fa05dc7a552f1a3ce04ea977c6a10ded4bb6213860484cf099c15452eb8c42028c23352e9867645b28e2c38b08313af60d191c49d1b0334011816d252a05ca745ce8b1d1a05ec75e4e8b82fa05dc7454c33811a30cc09252e7a16a3bfa972c06107ba3a926c6c017000e363296cc06300c20f7475b52d386564b4a445c3a90e7a1c8235fc88b0d7e145c96c8896a5c74b8c1ef83eb1f914b8e0308ea507a63a8a85ac3df07d642d2970c71f23a60f1a96fcd9501194b76013801b077d48be3578305245d4b6e35686c4a5b3126445252d7899e184471f4ae1856e2b8296ac2a106e135ee1c38d7aa0bb01940308eeb20ba089c83c52cb80ca01841ed83f51dd545e635690ad80c612dc27b48939a7642b235fc6bf111745dc06880cd00c6158c3568873897e13da41dc83b0415210e011801b02651afe35f887310861ab491748439116229445c84fd11260cfc42187e290e7033c066806500c60be435782ff245e0b041b0486f8c5e1bda35fc8b9114a1afc36084fd10de45e4449830511161aa443988430ded21ce03286250b7e18bc4564843908621ca8bcc3672599223619f87e311130dac3e0887490df220444492d511260c1444582b70d5222343f1886d10de1e5c3d191790599223619a83432596223296ac88100ca018c1b3830725aa0cd419d83030582223296ac06505420dac3dc90ef0f321bf435386250b7e22b2736c3311cd94b4e0b28190a5a31e5c16752cf8a220efa966c0cf018a0ac2965c32706fd47f68fe927aa593417c1128edea58f01940308ee720ee089c82d52c58442087483152c18e464afe00b83cea57b006c01281f6a573034406284aea563447400f821082a71c943e983df02a54abe30086030b71360e0cf8d82a55b09bc39147138e260812955c2c1254b0ca419252a1870e0f541e3529f84ee081294ec4db026549ce0219272a33b01248ce529b8c6e164c2dc529988aa4a5e1c6842e81c309cc07092168a6f14dc0b9529586561bba949c52702b14a3e26083950d214a2600f812ca50f03141c68053005d49fe02983bd07821364205527d835204ea93ac41f1acd27c60d1810502ee27c2939c0f100f149be1988193032e042c0b9526d8e6e1e2c2f8526b8f162032934c9e3134249860908a3ca4bf1b6419386eea4bb12dc92dc6b50d2144ce3819132a4b301148c252538a3645ea928c6650cce47fa927c4bf09f5492e3048549249619b433285f1249b469c37b524b8a9218247399242a493109c232444f8e6e1e1422752478d6a13c2921c5490a551f7642087dca47f0cfc1b652098d32482291dcee7246b41fc1ec9080a4631c041a7522f8e021b12916c7112457453c1664d459a8a01ba914c5470ae5489e88f85708d73145435c522389421612910c1330329487e7d18f9902f23cba90ec79724f5486e16792158f3e21548ad52118efa1e6a907c2b7059d483608e8194a4171ac427b4e4b9c961b6a904d1290e1d481e42787970e1d480e28685849beb1a4c280873b0e221ed46fa5201896a13428ffc4d1059e47f63cf87fca3f712e42a151f78f161eaa6c9c4731b2547ce6e785f28e371cdc38d8656a3d71b4c39c5155a2aa21ba8f4c6130e75479615c915ca3c3152429651df897e150a35cc6ad0d713d3e0be81771e9d380e7018710a3bb38fc2674f7b9ef605e48214f5f82f63d7a8edc28303ae084a8ead2c5239b46dc09d51cb84fa470a0eec1dd238f077c34851c3839e084a721ce430662029a8dfc0fb09591c1e02e81c90e0d11de23b838b0b660f3a8ddc5b3079946a66f28436a34303cc12c80a8a33f06c4190816aa32f1a9c37c519384f60ab28c7c27b04ae074411f486990d221328c6c4b50a5945de03184f8a2e3161c2d2516580aa31128a0c43d08763cca875d29f21d5)) (q (ReplayFast.packedGroup 6 0x70462e817502fa05dc74b8ec3014e02940b686210a421bbc2bc8f1b08de153a247c06100c63adc0448ed1033a040491e91ef0ede0f4495c8f1701da12640e0817502fa3a5c076806100c63adc0ce8101247a44bc0328eeb018a015c00d80a504b212642478ef510f609bc3844d5d82fa037c046496192c2132403084cd1e1a0f4496e496189fa047470e889c92b32564282896098bb01840318eb7033a04040328eeb019e033402b8c5d03821dbc3b691ef0eb2090c6a982d51e120dcc1ad830f063a16bc7614c5d80c205f474b80cd018a0184011801b02ea05dc76e80a4986705f462e483f88820232061c03b01be30ca044c3d101a2031406184af0111147e25b84e08113022441f8061063f3e6c78683e91e2d030e41f808900c2030c768806107ae3b3a061cfa5107e02247e480c307a201840d0831f03da35747508eff1dfa11e41e983871e02210c7528e930a3e35b2752c73501a2031403080570046020406f803f0e8209d42558efb087202340ba81791a97467c75f484380c23bfc23c80d1019e49e41e785a70b66190c783431f907e02247e480611a96210c786831f1d4935b62be8ea30ddd147e28f8ee0863f01841f48f170afa19141e8831f1ada1bba18fc0d1019e0314012831e90873f2428688429d470344062845d0955210e044883f00c2210c1eb8ea29f370f749814d4b80c2008c00d869d0266352a6b6cd6d1f36210a7dbc2d5027d3ece1bd8d3a9f4b20fc7e4806500c23f5c74f483f87e220fa7cdc51925fd3e5e16c88029d531ac427d4d4f87ee435241fc08907ca01948468225110107fe2a787770ea902267e48023003620fc75481ff01120f441f28d4e9a1b4b341bdc37b1a19353e03080d1018a4b8a0ffc3dd011302240ff8fd300c20fdc75248e18eee153a157c375259907fe86d8fc881133ef47e480c307a24bcc86d80610c8a4c2c1f9857d0dde033406280270046006c7d281ff1c860eec79a851911c2226497f887d02d60224194888483ff018475280631f2e03940d580651f6615942a380cd00ae10e4228845b1fa23cd40428475006607fc7cd82af1a9e05d462e42af80c23a9407280631f2e01947d980cf018a015c187832706520c741578fc71f6e0b646be41ff81ca07fa7dfc79f05a53ef67de900510853ef67de83d1004e006c80283bb08a2030c06880c51f7e12bc6a88fcf1142149c7cc50059f7a0f447e484d901a2031471b84ae9f7b3f24030900509b23a847de83df1f8140167e4900521b63f02802d00b00c20f7c802500b9f92436c7de500590863a827ffc68f0d0613ea7e6c3e307aa3bf20ffc10503fd3f260618eab8a8e45da731c0cf019a1c0c1b14d3d81ce088413788d98c563a1438f800500d5234638185808a970f7c86241cd87ea42ea061c0c307ca073228fc02300364c3a18fd1790955073696580c31f92030c965831f039a414c07280652122147c012854b0f2249dc838454b80c64014829819d01ca019484880cf019a1c9439f81c506ce34ec853880306d20b541b190cc863f4b2c061831f25ed0fce06880c526110de610e8d3c863f030c1f78eab039a4b2c1f980af0a3e0f4406880cf018a12ac18f904f1cc623446b78d3b06f2152c15648d180c63ffc0ce80e51cc6019484680c501a212ac057880304420b5416c90c911a20d9c1b981c50dde1dbc22e923718463e0a468ce63018a034425580af019e0334012835b06364c4218fc0c507a2034425584391d56073496580c307e602bc012930b24ee116422d86ef063e4ab41998fcd0662234414f88d89f9b07346b6c023003604b2199c28f0442417218fc0af0dde008c00d92fb00ca4b3483c90391eda419407280330f221c8439687fb011a09240ba817906660c7c80c43f3819e1c0c1f988931ada15ec69d90a89adb4b3485283f5214d224e38180cf07be0f8c1fc857b259a42aa1fcc89321bd0fce1e880d1018a01940318057004a039c1f983df07b20f8c1fc8221158a436486f900b24ee12ac83990570872116c01b819d1ada3e4a562c703019e0334031857b20aa402440182d505b20d8c86743f9a12e15ec84a43f380ca0fe41f990930af63f321fcd0bd217e0fd42bd90ba87e70fcc37f870307f2414c562880287e7018c802900707ea15ec80140c3a59601841f992cb00c2030c77f83e11e05030e1e880d1018a030c2554edd9d86358e194816a81873aac0e692cb22ee030c6b18edc9adb09bc0e4824b1ad93b86062801b201d35b6216808f078a1cbc92282049ac701846b68d6507aa358a76ed2bd0af60d7c06780251dba3b84988d1790ddd3b860308ee100ca3bbc067802300364c4477c821b255a236414f88d1261f0cc409652ad8046006c97d4edda57a0d7c067806107c23b74956910f261e3bd4988c3791a754c3e03280611dd6086c44052ad819e00948bcc6210c3a090231ac21b2559030e0e68eab259645dc22d845907a24c2c06192dd22f20c32061c57b06be497c0618635261d0d7e031835e8c6b009489981f481870184061910f06f23bd41f08ef8818701840618634a61f0a3c987832d04d54c3e0678025047d4c360ce81c4a617009c00d869d077d4c2622c84aaa60f033c06282ac8187034403080272586030a972c16505820c92965c1cd1fae3aaa90ad21524f5436e26c88429faf14344214fd585b2) (q (ReplayFast.packedGroup 6 0x41ca068c3d101a20314257808900d2099c1ef83d907c604741e890d725ba018c27c80d1019a090a034c089023a01a40a082ae848738e42b1414184ce01a41ea83db00c205041218f1082830224034814104cd0abe03184f91c3a151c35f895909fe140c4bb414187aa04041e8806300c213e42a3835f078a15ec2aa839b1d9e067491e874d0eaa47bc39692790ede0504157439ba616062c1f98e8d07350f1645286bf0a0a22d21cdc11d00c23a2c0c7887c855f0f541e880d1019e01940308ee9055e22b42d986431e290abe06880c500c2169c1e784ab00120e2c21c8d5d1e1e114c74a414180c613e41ea83d1019a0184013801b01660f1445692f90d62227427b84ff038205d40bb8d59077e3b02034c0890202099c08e83d100c23b540ce806908da0f142398f1f115a48f478e92f90e9a0d2444e872d1e260e7402088991aba114c74d406980c2022443b8ed500ca3bbc034814105aa0b6478582af00c23c7c24c88a51cc61612157c19d00ca0184777810104fe3be413780eb1d09050643b819d00c2040406780c500ae0abc0a080df01d63a6c77c825905590abe03280611dde09bc13a8ef9055e3c2a18ec3710aea1f1c3df424381120f4408e85be80d301a403082431e02099c236808900c63acc0808ecd10ee0674076849910ae01840318eb3033a0194773805700461dbc90b81c104ea05d40bb8d4b1df5090e030806900ca3b9c13382431f9a3bf47818387063a1d54979857710863c1218ec06100d202240318eb302023b340ce923c8487090c21c808900c201a41e8818b1d2600ec0318eb302023b340ce88591ab9090e044811d07a20344062802700360c720c5c0d1018a11c2034c18b00d222020c5c26707be01940c58243210a1e4495e906e848702240c5826707b201840f683d101a2033c06280650486392483f879106fa41b484d82ad1a76099489984ae8487022401a818b00d601840f683d104024af4963420187e64c2c06880cf018a34ec25791330559062e1cd871f23ce1c84044803504ce0f8c08e83d100ca018c02b887710be062c8218ff9210e0d24121819d0202430c239838b0401217e04480630e3e479c13383df20823fdc3e6c19d0af3040491e420184021c2a0c5c3d12616034406283f3095e1c9439f806103da022403185650afa15dc37785791fc63fec0d081c102fa05dc7a0818b1fb915e6044871f23ce04042bc90450c8b06ac91e45798f9a0222100c2010c550e6e38f91e704ce0f6404480631fe6040409e903c8693009c00d8451220e38e41dd431d895238dc1dd42a9853e0dc2134c3f11a9d099e1338089063a40fc2bc903905524c1c1348df900c2191468642a980c63f940808065206a00d41e88057004e006c7ac808101ba0aa41a4872f011602341248439134a40c43c881c90e421c2c8d8839b024a413c26483ba86930aa40318fe50202019481a803507a21d1c8f781251aa6132482392dd04fe413c1f5905085533d6406e80631fca04040329035019e0334062802302ea3d2c0b5830f10be411c0d4827505b2354c8d18753043a0a4c818834906ce095c154485f8046467a2bcc267063a019481a848f84422202199c6110db50c761338063063a0ccc2bc848f033a0fdc801448f84ce0224032806310be423c80190a50202123a42fc2670112039401a83d100ca018c1f5849903821dbc91b874710f60df47f4885f211921ee03190a11fda217e96e8101099204922bcc57906660c74133808900ca018c85d908f20060404966836706ea3f548c547cd8202217a199c31d04ce022407280c500c6006c0ba817d02ee15e48018f89204a067405282590046018c8018065211e429419982212346467c865457987ee099a247c85f06f90cce011826f04ea467c84f418b819a0314011801b0316358c052431d819e03340318333033a066c0cf8ff51fbe3ff42478373063a0d82247c333033a018c0d090071b8202240308645023a0f44979910f0af23a8c0cb887c86670f4406880c5095e099c04480e5006a0474062801b12c21dbc91b806b0f9a123c43d8e4310fa033c062801b004a39b415681f1066521ee91b806500c621ec7f48c5d8202215a43dc48f01ca0184322811d07a20344062837d0f2221ec6b6887d0956033c0628e6d08b60ab46b7487b803600940fb8e108f9b022408e87cd032e15e443e47cd84ce022407280350ede48dc3b6872d07a20344062887b18ba1f340464333866641743c89064934b006c4d24c5d8dd61bb40308645019e01947ba8f6906fa3ecc7b6487b819e03340628065004605d40be8f4b1ed205ac1be8327065221ea4b0c56504ce022407280cf019a031401181c1038a05d40be8367091e3d2c0b5857906520c747bf836910f70aa47b645798112099c247817d07a215e41f983f11f0515e66c580610c8a443c377857d22ed123e0bb8175019a0314011801b014e116c229848f0af235440b6457980c219141e88ddb204635b41f79026891f03140ba801b04be0292133c0610c8a02241e880cf018a018c6b28eff1d6e04044b08f191da2067491e91ef0ede123c2bc8f1710f6037c0758e971dea35b4751837b04cd21ee2b2806100c63adc0ce8d650c8a070462e817d1ada3a5a2bcc56500c2018c75b819d020248f48f7876f0eaa1ddc6b28645019a0314011801b01da) (ReplayFast.packedGroup 6 0xcec3f84dcf8bea18246e74dd18d5a1a426e4c6951b0937060de817e9b7b042c09a4db9a4f644626c2c6cf0c1636126c6c4d11b1719c41674d878da637226c2c5871c4d360634b81211c9535be3668d6d8d4236ea6b4c6111a65359636686cf17d9358e28089e89abb18443048be2839706f40e54d0d92c2343262ac0df18a92a660d08a989a7f03cc69f452981d214a22bdc4870af50d2606f834882a703a40a940e1810203826acc0e50381355e0d58d8690c3182c4304d538c52492a6a7c1a72525353634e925c9a9718247394cd388f646ea5fbc0e317ed334601d8d84997f038c65f4553835a154a411c05f10452076019881c8c1b0154306441988d610621f9c1b307e52c660d98140962f00ec6ae4ac58c1645c252bc33f0fc5212e0dc884a918703d472147fb8222355a3c0c0f5118519f606e87fa8707020c0428de31bba0e0c6e892251bd61a1433e8780934b1b5c36c817100561b540b780d5086e06c403a49618db2009436a92548a6f06cc29b46b98dfe1ae24aec1b31ab125662ff914a92af0a0c87d4951886610c425c838d09c123e62d9871291d319b429848d182ca1502456c50f1a8122ae0418dbe8fcf12243f0c28701b11e062d985c1115d02ae45080ab162d112e24b856e815722844568607010a020430f88e90da202ac47d8967089607ac1d182530fce1132055c8a10fc223a466886d30d9a187c3c088d1115a10e437686e5010a020429c8cd31b1e22ac05589a501e60c841bf444b8c3e181c04088fb12ce255c0f58dd308951f9e3c487e691d3228434c8607108222ae30388a1115a0204042844d089622ac44f444b810a020430388ad089612344688db912a21b9490147818d32181c58c8b170c3e1e0436d87891c62221a3c0c607115a1e0458b861f0106021404086cd19a206cc6ac8ac5089a0e644b087870ece233c4c081830746047427089628f0323a458c88d10d32181c3c089031c621e2436d86cd13111e0658c88d10a8e22b434c86070106021404087811c6225744ac873710b61e144038db9089a14bc4a88399074623ec47c850d1cb1256630386d10da6334447d816512b11e062a386990c0e020c04287810f120e0440386db14ae14bc3668cd112de334e0b2893499a3020c04285fd1bc12c6646886990c0e250c30f8b1907022514619c6cd0e6d26963f387850f12269258cc08111ea256c4a04ac58fce1e143c48ac4962f234445949778d9a1b444b748ab874622aa3f0c8a111a222b430387e112a236e43c287e70f1225da562c6990e6e25863668960934b181c52b89a50c3e24c252bc6990da61cda4d2c6990c0e1cdc369895892ef1a6430387370d9a23a44b0c081120e256c4c04959810224bc4ad88f291d3234430f89590bb223a23f0c8a10dca1f842c0495b83d6094a3f0c8d10a1a256c3f088aa92bb256447f47e189fa22b434c8607010a02041d1844d0fc21e143fb84cf0cd21cda4adc8ad0dca181c042808112be187c47c895d03d6094c3c387b1089612342c149598c3e25ea4a8c8ad0c0e021404089750c3e23f44b981eb04a61e0c3c08787229e201c3d8844d07320e8c4ad895109c2047416949518106021425984b90a62259246ec1650b7d2346303808511ba36f44684915839e084246ec6070d9e1a646e748ad915a1a6430389510c3a25ec3678dcf010a23462fa8980915b234445686210bb22372468c607010207ac12988b98f06453c3c48699059a19ac36d48ad8bb2234a452c2c105f5228646a85d91229227613e82169133360400180111ae1224e34685bc910b039c389487d8d1e0bfa43dc387079518fe24382870c0218fa389cd8d0e2521de24481b90ac521861d1917090bf090c7af90128c7b175c31e48598bae17342f08d2e90af215c2e585e31631215e58d85cf19a5210e07b82b0901f095c40747078c7a33442f18b168c7b17942f08b3c88e300cc2384537823214da31dc40124e518d60788d688c1b095c52b45bf897214fa09bc1b3026d163e348838f0afb165c0174419871210ec20c457b8c0246a2247c1d7228911c606e886087f3046429d817287e7121498043c5822246921cdc61d0b321094302437d82120b940a342af8d6216e2133c1b506c5080631d80d70c79062e13e8212811347440ac40578b664a7a013c06300ae019401382670112062c1f18feb07a2018430683df20120f648008201091e3fba0c5c06300c2183408e83d11d760f6c1ea8eb91d6a0fcc0c582011d123ac4157917700c601846a6860d221e3ab495e817d1d5e21f412583311109015e13383e500c2009c031837d25e64b6475c402784ce0f94013826700ae0f4403092b91f35015e02b837d8bc2145445a435f896a133a013cf2107a2015c013801b259d0d2601d8c32857f072431a41cba23e15d20a0c53902d903462be86ee80d30b5473b405781a2099c03483df07c6015c03290951d56437c2c2826707be0f8c562889280af0344044806904ce0f6401a83e302020474032805710ee3aac0a08e370aaa227445c88a10d2e12d436684cf0fe6201c295852d08e60e2c0d1923d0e9a1d543ac870b24f20f3c353858f039619cc81b82bf0b5d090e0be81771ea105061e8826707c60f64044811d21b20d240c588d104ce0f7c044803507c6033c03290971f2643741fc808107160df438f8707257a)))) (q (q (ReplayFast.packedGroup 6 0x47463de82cea19f013c85244a38656433c7fd449d893a128a8ddc1eb2459455e8ab918c983327447bf89f8976f05948fd4b5f98322d7c7208bb69b5f0e847e347f9882a0e8c1af87f90f1636ba895c6cf0d2e44ac43051a98322064c025813292b31b644ac50f1a2b643c437c51a381aa12a21cbc4c1072d465e3498d6ea2f31214219517189821a428b4c47f0865457e8d887ce8e370a7c38d483d900e14b232bc739107a195a8aec01f005204ca8abc80b0fee0d7a8a5c04f032945163148ece8caf18a432b513f8266064272dce5b0649433e00f8029219d0a7614e82910e1144ce37b86630be5447e31486a90ded44063548629108d43ee1b19152a1d71b343678d38a1bf1ce443686fca1bb0a7c24b86290e35436e2428430a1b31b3c39c506d8a9218a483650d7856e427a5a3cb8505820c9419a87990cce0b340f28b469d3709ec1bf415582aa1d7400c4bc5a20246325decbbd178a2f2c20a8e9a9a171b443678d0a9a3b1b3c68e50d39b961e7c166866b0cce36ea868c4b523c1140e28085031445433e09990a8a19b199c37c50cb85320daa864ca59145213fc5214897804e225a861c02504720362855d0ab2149311e8c084628d471a8435286a3188d42fe5f6854917a542ae0678240a1530cac0c850a7a1420c92852c32b214200bc826c1611ff5412682490d10ada4132824c5690ace4122825d04b219e15ac86950a1858e0b24017509f8d32457284bc6d10d9e346a6e5c8551b953c267848464a12b03d4257495992b21a42849c12523660702848cdad2435423e1c68430a11b1a8490d50798c524bba839c41520a941c620a8d528b1b163431985f296cb18245b2506da2fe4bba76ec4b30ce23b72832c1e50599417620a8deaa04712dc8114ddd823a377282bc0d30372454a82ac6cf10b6201c39b878b248619b42fb4edd9dba1382829cea50f05413e31485f10cc61be2823c4bf1d5941160908dc09a3b1b343688d1ca0871a643888737229e0e041688253010e4832597c5d9165d3dd60f28f749c7f1a9471f4fc78da23f1a81fc7390f760dc232bc29f0cad163e36c802f058e163a513c505144d40f62ea8d20a0730e3421a50378c2a18445bf4dad8d421a946254ae1853e07ac57046619b5a1984335921aa06b15244174e4183d63902818c1bd0ae1409e5c386191a69409634c87630ed2453c36d866b059d3fbe36c8feea047144426d501996ee3dfc61b500f986e32b419f8d1ea017152452b500983d63f52800c6a92001401e35985970d2140160f581e915d5400e3498bd117ce2ebc5ec8b910a921a84800c33f105d3ff61db84669ff744fc1924dad8d2636b27fcc69321d6310a7fbc6931b752c2e2ed8b0a9feb07ac5724fe58ce23f927f9c11d25a13fbe1608d4c9fdb0adc3888fe5a29e1f441688fe50b4929d62ee8a749fd704740c14dad9c7e1c443338dac9f7f3efc5624fe98d62163a7f2c399023a13827f1c76722d13f7e0de923e9fbb12e47ebc05500a2138270bd16d0292385a7eac6991c813f4619f91029f9f1a6c36c82c10d5e1a427e6c29915c137d60908df49f8b1e7c7e24fc98db24a527e3c4b51f4937de15b878f1bed3f1633382cc9d6f06f475b430585820d443578305091e0bea576c1e915d93f0e1ac9114969b182c3078b4c9f7f48441694fbd8d9a1a8471f4fb391123b3a7d2c69723b93e6e04c92209f2707941694be997de18cc5f44f89837a27827c1c5011c7d3dfe0f58f75856e0b326c2c6971b093db67df86da9ed30c9c4334e419c821b6a7afc32705820d441924b659ebe186430b8b649ebf2dfc30d8ce49eb314047a5c1211b193d060de88529e4314046c6d2511b193ade19f8eb69e3f05246f24f1d898e05a429f4f1b8f3a1e7c3da86db0cd2134a6c5cd8b09a538fe34c8dba89ab38fc26a4f198db20b0473e4af797c6177457b4f158d9e161c305926c9e271ac43484dd98db23762787c47f095d3c3693d82cf056e2fea785c1bd14a53c2621b847f08cd3c162828a249df319943cc4def876e37ba6d9c7a90d4236ca77ac32d10cd3bbe349869517c9251e01389469dd700a4015824701ae10da399c0d301aa1cca774c1b106c13b86015802102653b7608e82ce8947128c06c4ed58d361bfc3774daf8c1636ba767c6a9067e1be2761c11d02920652760c6b10b813afe3698eaf8d3247926e9d1591b4920b63da882c91d323a432d865d0bee49ac29848e990b6374c40388e89d372f147578bca9b6b1a842808db51d353aee0d7811102d936368ad884f0f2e1fd46c64eb98ce2134275bc719241d3abe7578bce9d6b4a3c21b4eb39c7e134a758c6091ba521be353886e9d5f354c5e34ead8d5a145c2784eab8d5616e2752d14f05a53a8e09089a89d430e4c015869b0db21ab427d928f0582051a74dc4b524853a5e01782c91d2b130c34844cf896a36948ab84ce9d1b04844ca4e8b8986046a744d11d080d39ce8778a569cd300840fb4e63854e09aa724cc8906fd219e34d8e6886df219c1b74dbf9b7e457c387486990d2456a721c33b17fd38c602a84669c4f128c1d9c3b308cd38462fa86290f1621c437c4df99f763f1437a8fc29bd71b346e74db18f5236b68a782ce9b4736b46d186f51b61378e3498697179937863179196863319bc18c4ddd83c20b4a6edc121133d374e3678e268fe3) (ReplayFast.packedGroup 6 0x44547cd84308be7093c4198d290b0e34ac5ec869521d6216c3bc858d1a4e123c2f986250b752d1e36d8789248520ce419824f13a51f5e15b86a90fad0d5619581651ff60cac0b2802d064a0d546f484bf0abe150c8619173086120ce5de8b4705820ad4347824f17b21a548758c192376093c5ec869521d62fac5ca85870d52327c5ea84b50fae20cc9254c9f849e2fac0b28543081e361260cc2b50d2a43ac8dd8bee968f2d1c5de824f17b21a54875832b17ba29ac5bf8d1b0a921ce442d886d100e43440a48f5f064a312419a87e296ff093c5ec8b7f14d52f4e2a48b498b0e2f4a5a3c24f13a630641278bbd17b21a5487586db0f3e2d1c15a82c117d22d2459d869510b6201c8688149096a0cac2c390ff0d52410c5ca4be997de3dfc6264b47849e2f6434a90eb177a216c40386db0f3e1ce44368c1906562fa469c8beb1a363dfc2a490d1189205245a34be9849e2ef45ec8c1913f21a54875885b100e2fa40a490d1149d2fa61278c1913f20cac5ec90eb1ff6123c5f44c3da25607ac5ea4be98b0e1a5442d8779065617cc3128325066a077c2c68c3d0a9220bc34f8667208617045f44c3d9d82345a4fccbd90d2a43ac36d878917de331c5ec89f9169530665ee8be382ca0cac16491a897bb05942514b218c522c825ecc6190c162e125e9c629223e469c2f94bbd849e340c5c9c79b1a0e2dfe875922096f74acc24d4b798d1a0aba5b8c1eb21a52da62ec8aea96932fac7bf8c489677186434a8bd52252406259acbeb19862b846244b218c321a5442d8779219925c63528df6907b172468b482d958a1334169479b8c32182c5b64457907a1e52182c82d1589093e22b824f1a422de4367860f0f360c1461d8bd90d320adc388914f20ca2cd23cdc457049e34843cd8ce123ca34946848bd90d3241723cdc457049e32c44b8879b18762c8467a84b71fde408c6f7839103be4292590c457049e34845bc860f0d9e1a5c39b838117b22de459a81e521c11e6e127845719622de414f8d211a4a0cfc3148fb2849f2c841828457244a2f745bd8c3d056e07ac30c82cd0f360e04127829b166d2c868f28457244a32cc5bd8bdd1a1607ac30c921095eb18a478a4af18c161b3c9084a41865600a48264a19813e065a22bcaf108ae297a3bec11d213d115e578877d060a1c0434d8b2108ae290457a8a1914c529063808b1c94331b3c34c873910da29242a4893f223e30a222bc69b0efa1c0459086cf15e21ab4182832b02ca37a425f91c724be151c2af85610a860ad4164840f028e286422b8195023a427c5208be695e31df4380869b167634745a48af116d22c8434a83050e22453c60c4b698c164882578cb491676347434a877d0d5a0c14380869b06562da45e990bf17262c84354882f066a2dc45788bca96e3216c40390d102923a6c8a94b698c162d2459d8d1d24412d2659d8d1d0d2a1df418289eb1692409c5c38e4118952d2630586950e2227ec15b922b10df07ac4374b3b8efa1ab418287010d360cac0b28de9097e497c2af85610a86471c16481471432115c0c94b2f83d23fd2590c6071f912bd63808af50bca0d3c5da4b1d8d5a2bc628886c295db144470e4a4197c62e442fa91a7223d2866356843109ee0084288913e90df2bb45a9477da3ca34744378b650efa28645208a6315e241c45f18b7f0d322cec0f2829921f12bc62a48ce5177e1a64572c73910b621b43bc8629226529065b28d1d1a262dcc6878cdd17a21a6486e4a19997232f464b8ca920e61a645d749f983d60a641274861882a36123bec86f16ca479468e89f914321df491089d10d2a1b6c3c4924313cd1996332852c8efb1a545b28d1d0efa2da45c384150fba0e641d1902316e11df63be85d916911df634a8d1d16ca1cdc3be8a4103d61764562839916422184811920294831a5468e8bc3082a1f746c2839920462ef250cd1e510de27e45b28d1d14322b9459786950c521c6c24b85d9163928668f28a5093f32d9468e89f9244228624fcc6951a3a327c6578cc5082a1f746c283992046329249fc62914c921be520903723ca21bc5248a63127e2f8c34c89f8927f47945208d1d0db240dc5248a630c52152435f86ad0d36299451e84b70a22408c70e812b075e0774852486f8d5a347434d8cb9197a32a449f8baf0a9218a434c873914ca21b4650911f10de12dc28890231c3a04a40958c0f196e3c642c74a658a921a5c39c91f310da39c2520d1fb15e248b434a903723ca347442d8779249627e62a491e51a3a40dc39c886d10de295c42d88070d7e299452090d10292128c16089f894cb1ab434d84b70a22408c70e812902560ebc2c78a64a497161c31485f295e347945788ae58bb22b9275cc711213e1fdc75c4af1a45a40dc8f28d1d15e1490e0f590e095e348442ec81eb15e148b650c9225a3ca347481b91fb24431a542c3862923e51b1e28b86c6a4231a5436d920d8f124382901c5d9165547ee2ec89c685531ce43dd82a8a06f182481b45a587321692821c1eb2085414e82990cd8b0e17ca829c8330f16453c43890cd059d094e0f5905304a5479634d832b02ca47943568de9097e157c2a191c708620b24010838d0322408c09951e582ca1a6c19586ad1bd212fc2a385430d7e108c8e390a1013e064a8e3c6d9238e3fea8f0c1e71359477636886cf16e9)) (q (ReplayFast.packedGroup 6 0x17b637f86ad0b63145436145a59a3e1fe4676458d8656057482b458b93f22e222c4c6ab0a3b1bfc28e86c2874b0cfc8bf8de0858f0cac08f81651ff6452401280d9083e155c46841dfa2fe3b3a0aac4a5093e036208fc11f14a6047c52f81df0d061a3c0aa811f058e0e9427e8f051c3a136c856812b075a42821d2c1df206e0b040aa811f0d2635bc1d242c783be40dc16082b502aa1a4c367811f0b1a1624163850120da33ba163c6cf0b1616942a484b5058d16265f181de858f1a8434986cf22b636d4427884d10621e3c87785ef2265077e2c482c7206e0d540aa811f0db216c425b8d4d03be17b427e8f0509b60eb41da90aa8bdb1b3c2f6860f0d4215248ad884d21de41e2307c69317ce2e0c59f86db1b7607947e245ed8d2635bc68945b18b1240dc0aa86cf023e12dc4fb824f13c516965e48e3f1851162e3678b730c1e162a2c6cd010a020e922c5cc311c7e2f421d2c6cf1706183c7fc42c782aa047c2c6868f05820b1c2c586930d9e0e943078b4d16d62d545c18b730a0212d46da85ed12e116360aa811f0b1219b42c686930d9e16947828a4914c631e48398a308b4b1a4c6b68a628b171b3c2c5858d8c1e273a2c5d003049e27da2c4c155023e0cac5ee85890c1e2dac5c18b730a0212d4350854915d5162636785890d2635b43498be71706434c0f28b3e874b1a4c8018739074a21b42808c291a0232848058cee8b13140451e43a58d2638fc6b78c42849f0adc46e8e3e82ab047c1278b8117ca1a6430786cf1a6e055434782b5058231041d28d110a9244021d2c11f049e34dc2d8832b02ca383449f85430abe21b47f9882c82ab055408f824f1a6e2e045f286990c1e1b3c1aa8d110a922b920aac11f049e34dc5c08be50d32183c65d815505823104354833f058e40d46884155823e093c65d8d3717022f9434c860f0b621a744be86cf0db229043368d110a9241cc39c873719ce21b43c5858d14ae12dc6978b3b1881047e08f8b31049e273208fc6330d1e093c598811f02aa13f426e84db0256299c51383ad116242820aac6331662047c0aa83a50b120b0415a90370d2a372c3cf82cd03d64774591458985820ad4347832b02ca38342a18485105a047484843a582aa047c59886330d1e093c5ec8b8521d616920aacb310d2a093c5f58b4f0c322fb46b28d6c823f2cc431982c10b62047c2808bcb0f3630ac6828b6d0d9a402208fc633058216c45988dad0d2a05d41878af715ce34745328b75170e240c4808b6d16ae12d42a4897122b616242c5884f109a1fd43d290ef06be1344868916d074a047c0aa4a659a3a18648048a6518952bde2d88b3115ed05560d28154966317545bf4ae797c618ca46ec4fd0efa1372163cbe306560b0416482c70d1e23740b285430ac242a487d812b019e032401784230152064a416c4e1032a11544a84633849e18cc41689cda07a34a2416c633139a20b425b860b0d9e169459845958d621a442bec5950af920b6319882d0b62177459b482d969216c459886330bba2d2c573860b0d9e1a540f58711229e1f444164b4b8bba2c925a4c633166216c43058b490c163ef25a4c69516e22df259dcdef1e32401c017466d8d3a0cac25c8165238e1ad43364b318c662cc42ee8af2966318cc1278bde965f19c42964b239c7e2d5a575d15b109e21343d290ef1c2e14b2434c6a110d118ce2ea863294cb186434a8d6e92b31774591483d9cfa401c852466d865605945de8de88c67093c36c8bd90b621a7431985210da212dc598866d1ebe1ad40f9815d03ba256412080d70ac620f42a48a650b4a2e1457581e90c5241d22d2c6950b4929963688beb16422d4241ec6d10b62093c532466d86561a7425b86d117b21a545978549107a2cec0a48b4903d61c4439d87b70cda14b25a4cbd9170a2f4c5ac4b3b97b21a5419291c7066a1a7c417483d8da22cbc5ec8549107916960f585a50e212cc62d884b70c661b4434e824f17b20cac34a86d916621ad48e3814914ca15244f487110e76453c3db852d091e077419086710606018c76e82cf071e0474867819694cb27a45ec8a64966316c425b86330da2093c5ec86951662152459d87110e72169443681eb16ba295c5ac4b3b976240045ca4b318b6218cc368824f165f2f644f484b714cb1a5438885a503d62e222d2c7d1229e0b4c166811d0cde1694270483d97d62d245ca466d8cda3f92319c5b10d3a093c5ec86d90c6612dc1aa8bd5212e2ddc68d81eb14ca30dc35a8b3103ba20f470e850f0bbe332a41ec69d0db204ac8558e7d107929962c384b70d2a3fb2319c5b10d3a093c1958633096e1ad453291c68c672cbc366824f0c66059459d8b768c6716c425b869d049e2f6419583251cb642a48e3833520ae047435888dd1a2e2f5468d863320a52cbe59785b10d3a093c19584b70d6a471c0b28d1e965f16c4127832b16962cbc46e8165177b158472d4b2f965e2f525a5c24f0656299419283351712331c6268bef1f9a2d2a532c165149d20ce2878e1c8be7123c18145b1849e43ac2f98d371a462e0467f8d330c1e1a5c419868f056a0b0462086a90e7221b449f8d11096a41542d88a64927f31046998e0d0a8e447a419c5f3049e43ac69b8d2319fe34cc5c0860f106624fc6884833948225f41958165064a3fec00f802d1bd212fc82b855f0a86) (q (ReplayFast.packedGroup 6 0x27360af853e92fb04a40b090a88f071acc41e86908ab7156c3c1497186762fca4a3c19d1d0924fe5808b09066e2c52416c1e51b7d18c6416863115fd086e10d8edb258a416a481c2ff022a1a42480c1b909f122c606480c706c1226617284f690c30f741fb8efe90bb1ad474a46a38d261a8c6dd483d858620f222ec065019e11722d8c04f10b913ae27584e50d21086e10d85b0907b0b140174831890212a2416c33f06862c0a3fcc28b04251f46510850114451e6e35090f08f1f017469e478398be0d0c60a471b86761e6494583168437089c10d8ee68e071ad426182c50d2119b6874802f02521372311c0a308c5183e34c8d868be714045fa45ef866e28322d8d077258a3bca2c7c05f1131163602981328b17314c1a18c088ab70cfc19d8c0089cf051471644a5995a152465a41fd83fa41dc1128ef289470ae415b8bf8893f042c0c9445f8676378222ec063019a0d8417c43538c261b6a163c0d9012e49ba11cc4c70a7d07f6111822d1dcd009626284308037175408f81fd09fa009438185850942006c11c85d719a908e608f84fd0e06077e35686c28037047c0fe84fd004a1c0c2c284a109ce047c27e87030b0216342c2849f094a1e6c19586d91daa11740c9819702c204cc00d835302a900960fe84fd03be009434e82c1023e1b6471b84b70d6a353409584db215a17cc1d7867a804b08e44e885d5023e07f427e81df004a347481b86b504720b1c34a845f168e2faa22fc1fd09fa117c08f42c789fa117c66142398baa077c0fe811f04722da435a84a2847308e40fe81df206e1ad427e80250582047c251855b0f1e009468e86950db61f0439d87b7096a0b0408f832b053e175c163848d09421c6c3148cd68ab7156c65644a389fa117e37f86c2847317bc33640258582047c1958165047245247fd8325093e00947e142c786d60cd43c1832484730cac0b28ffb0b1e08e416341df8baa40dc0fe86950c1e43ac2c5845f17122d740ef8b5888bf162c87584fd023e128c22f8b211059128e2c5858721d61a5408f87d10946188c0f585b1096a1b6c388879f17d21f5c5788c148c472ec45ca8bef03bf18a40ef458f823e0cac82b857e88bf397c22f41fd823e0cac36c81fd0d3a163c38186ef0c46047c0fe87f90b1d20b62eb8cd68ff314343cdc6d9023e1a7419587030dde161422c8d408caf13dc65384f08b1f17542c7445f876212848bd84bb0b0a1b9422f91250afd16960b2854288e3092c238458f8cae07f434e811f0db216941608a411c6e12dc35a8d4d0256136c856838f0b1e19ee0ee859c8b4b19ec32b81fd023e169471b84b70fa2047426d83990b161a543cd85b11f7e155c0f5841515ea2e223cdcbd5178241745f745a58b1643ac34e811f0db21e6c5208e37096e31e408e812b09b60c2c4a385a507323fa47df820103d6431c3148b888f371a3c26d917b1bde0ebc4a390a08cf7047c19586d91daa188c37f865703fa408c22c85848caf07f4286811e8b1731246618d39067e162a319c0c9018e0d8a2f9c6d9107916965a88b2117dd162e59a8b848ab30c3417f455791622d9a291c5d717710d562a38a5683fb17540fe4305867e0daa0fec30506aa2f64160867b056a1a5408f832b0db2162c31186ef0e0643ac2ab85230ab216c425a8fc7074633ac6108ced0b0e07f22accbc117d621845ea4557823e1c0c160868f0656059470685430ab2155c218819321f6008406480a88b172f6416082b5023e1f442d287030a4617cc319858b1a3518ce08f870309ce17ce28992228a47425c5ec86951a0630b46788d070b0e07f431486950e723c544368523223d169608f87d1212e2f64160867b0d2a0cac36c84a30b4a16c425a8fc70e760e641d087b50f6e134408e8191032e05242968da50a8e103c2f986e508be128466b8b61164218ca2f9c6ef08ba160a2d8ccad16ee30dc8078ae08b4b425c5ec869517d62d4436d8b210f3e2fa2251d09717b22dbc5e6900918590d5608f86ff0d0616c2182c695023e0d542f987d1105a425c1828ceb1a360e8c1af87f716ca1c42182c82d06aa17cc25185a50ff22d9c66483a111620c122d2c82d06aa17cc08f87d116ca20c2251c11f06aa17cc3e8882d0b4a1c0c84b8b650d2a144c2c08547094605245e288308b4b047c3e8909716ca1a54480879b091a169441887f916ce195c64e4901823e1f445b288310ff236bc664479b8a2620c43cd8fc69163079c58f483196ee30f466f482d86aa17cc08f8d0319b61f44678869520ba341a3e8c5551bd117ce08f832b0db2188c76a43558bde0d54533458b9b5e33521aac58b023e161c5c983550942139e2eb90eb19ae2c845b04355823e1c0c1aa90eb14820cac2c185850a8e139c28984e9235217cc0a48a4f0d2a12d4296880b0fee0d7c1d08cd718361f5c5dc45f386a217ca2c5d0eb17b21a5408f8bdd0cda162c68d84b50e22216c7e387f7100e0e842688cd5023a144c25090a9096a1e0e0a4852d0a8e15fa182c30506bd162e5b490eb1642162a2adcbdd21d62f6408f8bd503d63f5461b86b50bae332c250829f17aa07ac5ec811f0a26156c04382550f061f443cd8ac48ab7047c36c857f0b0a156c37286e31d6a118a3cdc39908051e3e8758b21198d19b62ec8b2886a70d4c72446338d2a3e941d08b5e8c1f44d408f45ef823e) (ReplayFast.packedGroup 6 0x30466218cbd066e3212606cc0d181e0d0c62c4c0d867e0cec5fd4bfd98220cfc19d8bfc8bdf2d342f78a1c969b2d344fd45f38ab6303419d8fb3067e17ca606c58b0a0230341a18c56a01303940df4ca399462aac0908bb0a00f3fa45225003907a38aa800c6b509e93f668008fd908823ce2800c44708763cda7fec3871cf13fee0ce813e9ff3012c09a4ff5935a26e4090898c9fe70c347154fef9d0a2e147f6c015078d3b6e7f68225043e3b6a7f6d05b04563b9a5a6cb4d13dd3fa675189ea9d9340bc1128ec89d9708ac10f8eca9f670cec19f8bf89dcb26f44d981bd13193b6608b816a9daf3b947d98ed71dca3ecc76c4fe581f22dfa4b8c33f12e13f366178c77066e3292772c2290456087c7724ed784463b5a7e3c0f700f937de19d8df69f8b06f48b74fc3896e3c4a6b7c121213d217e42f8d6e9f7f185489c4b7385722dca134c3e504d13ece112822d045641627d4c6d3037a40fa7d2d2131891224e34188929f373ca42d08f329e8b12dc28684f6904705e40e0414d904605346a74f158056131468bc5431a2e14f2782c09b06521884135823301f63ff40174ef3a4a60ec425d8f089ddf0ca4119802f02d2429a5ecc33b17b227e276ec2592431081e0e4821d040d2c1e02a8b07077d3b060f48a729d6b474c3ff4e9f82ca3d7a504ca0918913a6e22980f508fe12aa74ac72d162d01c650480709ce315942564e63a2223122726c45b1b2d39260718c49087a4b7a720c0e90ef5385e2ae85809c13382470b85d5137d385e704869b138938262ec869b0bc6298260dc041183537de36991029bd3150c09b853c9a5f34bc70e4b6196c200ba468c42711a12bfe0d98afe9bc712fc1c942bb85760b3a6e5c56b03850d066948227068136ee34e8db58dae1bba6d7c101033a424a5acc04316b136b625b8e1d09b6014c89d4d879c6e1434697c05309b5316e34b869913b92d0e62d8b431a5d3306085810f0a7d316e0be8d2e9823330462d8343182123e623d88f8911700e41c48441111603740374d85833e03b43a045f18d9e18246c2878b0be2413c32d917e9b0b21c439b86590df135f66be8229043e41da6bed0630446416a332c54921de201c33286f691d31b3c4744d718d2e1ce228cc6ff0a321b0a6b7cf3b1f3e05e47d448359e663cac79a847b03920e1c1ea88349a5f3d5c0bb8f44968705ec8064b39967234bc59e85c316852f960f281e717c92ce62f185d50b962ce2697c5d90b9e34ba694c0371a5135b611680729acb00dc03640078442001a10bc21704260bb48ba4d5ba24e49da6a4c4850a724a5a69ec485252d34e60ce8bcc9a6f14840b6434186820a92694c22700d5349e019806c9a4711fc8474d1d89fa3fda688c16b003a344268dc2bd0629345e0d9816a9a2300ac1de47b3833a1ecc09d4d0f81f23522685c04703ed3416198861f1da92b760768adc9a0741248254cf183ae0a0c1084ced808a04ca675c7d507921c8e00880170e4533961158e9e91133784150888899bf287452d81bd135131ae1ed8c6a99bb0e3486d41f9884e150a0a5c055029607e266dc05503f11b1e35686c6872b1a2c29f8543072a436a66bc485085d20562a781570eb22052433c6d50c3a219a66ad0e909b53346215853c9997130c27b4cc5a24a13c2661c05515c132de2298e4c996b207c4368e090add32ce8ac852c910b09bc4424caf8d5245543f14c9f847608bc08f4c9d8c420aaa5abc035020605dc072815716ae01b2646c1ab0af1317e23c92a098970a0c06c4c4988e60e2c1e34c418206066c0ab4c3d8ad206846ac4c3182222c623a2c0350e8930ae0d5813a98370e1c1ea84cd074d306620080f90aee20c25fbc60124092fce07a847f08a6029c010842e97b32f643dd47dd8c261f725f6c2b921192fae3b38dc097d3458493d4be3866e2f42192c32b06492f76300843097b31e9c5e84bd38242483a5e8c2b906292f3607281bf248201b25e5c1490fc92f1628b917682a711b40a94bc18146356a5dec60123ad2ee630e92489727037c6684b1f8d9a2c7a590c6cd16412e2634c8eee94cf1b64533434d84f20d325c3c19f1af92e1602d9304906b16cc41a80568ef70fac01c806c800f1dec392806b000e08125c1c15307be44bc09e8015000a35c226ac69709a92dfe022807896fb0a848814b77824249ea5bad15124f52dce8e889f896e315243f14b6f812e398a5b6c04923092da60a1898296cb11d429391c496c320f442e4b5f8d1e38aa5aec6810d06046a5acc0f101512d5e3ac872096ab16dc3484b51865e065a5a7c5470b012d3619d89ec969706e41b04b498a7a150c6b381b301b12d1e35985bc897b12e425e8172967f37ec0d8819292fb25f40174b3b832e064c0859120966f00bc0b090a6966b1ad48b84b318aaa3792591c2b915ed2c8636986cf19192c7e36886d318f92c5687786590f312c26333879896071ac474a4b018dce065a57fc1b906492bde19d831495eb0cdc5cb423982c608e2578c4bf24b52bae13d823e95cf031c8d14ae5807e2fda4b0c9610326065c533810b24ae014c03a8ae1871a00ba562d23d001a18aa533c02d00521b5c0b991bd01aa4b0c03a4393872610ba38cc7190599299634c8de294830a241094a278d520b824fcc33b06d92746263816313a2436c2a149d18a7a14fc21881632259)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c82a9052878b09dc79f80cd0906366a133c26d0a8e03341e282e9234a3c9407f8f3507be099c79b8c490f9e1d642bdcd191a9d099e8d2802b05d20f14136857b1e5a0dd4133457b84e615ec79f4b858352016c069871f23a604e400680150c5609d41388f2b1e5a40347438b8523b540360eb810719e13fee0d48fc7211a034c7ecc06d07be3cd27e3c1a90012001401b813b1e521d548e59279170b169c4008f3490f714842a7477f8502498a343cf270413039403641b5970a0f1a0ccc0f900f9034e0768f26819b3cd40668f2b0d0e3c8c0da8f3104ea06640d78f250106082479c8f2701da017443d8e8707be11b490b921301aa034c3bf487b90f6431a54ac3d318d121ee1048f3908da1a1c79181af1e4a020c0cc80cd1e56017479380ed036a3cc413a92172426035406983d10eff0f3466985a70c863cfa343c2091e723c9c076846d019a3cac02e8199018e2e0c743877f1e6206c4792808310f61a1c90b9213079a0f4403e468790f6082479c8f270efe3cc40dc8f3d0ad611b40768b831d0e1a1c79d80cd1e56035413b826f1e7e3cb454a83d107fe0f3479992130fda126c5fb8fd8952b082479c8f2708da03b45c18fc71d0d21ee06685ad1e551dfe1048f391e4e11b407680cd1e5609d42d6820a8d0f3c9c1048f3907b611b42b686870eaa49e43ba83cd0b96142a104c0cd1e5642ac74382091e5a4034793887b0eaa1dfc7918687819a3cac7fd868720ad1dfe1048f2d21563a1c3bf80cd1e5606d403d8f311e5209d40e490cb04091dfe3bf887ba4f243248558e87019a3cac1e883fd1e6a3ccc2d6887a841342ac7438f27019a3cac0cc822304de03ac86483d107fa3cd479985ad070e33ac54a8208a19716b479a50c9a1563a1c863c0c700f942ae85590c381ca3c9a855d0ab019a3cac11281991e6a16b41f28ceb04ea3cc434391b700e542fe0ee8246a15703347958225016642ac85f8f3ca15703347958199036e06e479192fd1e61082606080cd1e5616b423c82091e7a06dc0dc8f2320af0b647984f9b81d63c9a343c199036a06c43438f229203039c69443e9a06e3cc2066c0cd03ae0fa2343d0e52479033606380d3019a4ac482b8cf1019a1a1c1068139020e3cb41148d0b1e511a1e06380d30d0e084a066ce8701a608ac7948f2f122a0bac17380cc87d3034c1098f3504220b542d38199018e24047cd8e8707ca42ac79e847920863c8c1f483cca15706dc0dc80cd9e4603347934f9ba23a46740238f9b137d240679a80d304263cec1f0821105aa169c063890121563cf40db8f231e4e03347fd911d0eaa012493c887b1e6542ae79a80d3042211e485581451e4524060da8900a17f11e479a50ab8332034c10982110b4e0b5479a813f07c21d5493c83cc92af1d443e9434b88f63cd219cc011079e169c8ed40cd9d0e0394798819901a603346bc8d7506723cfc1a5895704563ca479781cf122a472c17682e305aa169c2da8f350d220f948558f3d03663c94872871723aa1d548978f3324f21c9473f806d098e002440083c91e7211cc8894957a17e3a1c072819912ae3ca401b908d00d5255e74380e51e623cd41f290ab00e63cf438f81b3069b479c38b8f2486970ce479f8e8701ca3cc40cc80d31e5a08b41a082d523ea0a4c3c98d8306960c3c124895686833a1c1168f3106d209c407289151e5200dc1a0824903ae1a241208f350b4e18046c98f368673429474380e506723c940d98f3d1e620d341158f2921563cd21a6c34d217f0b54678434d9e623cf4072819923ea0a4c1a650ab81ca066406380d307ca11e42c782711e5a424e12b82ac8673424c0cc8e8701063cd42d4847b07ca2d1419c822b039e3ca219cc105010606640698338a127034c74380b104f209cc7988f2d03ae06d40d88f231e4a424c79480370456214484bc2d50421424e37d8359231d01c62d483e500e20f3281ec3ed207a3cc273cc1d719e2410c08343ed84e209e47968f3f01f6120c741410781ee09f4109810722390fa684b87d2820f1acc7918f2721260084018804700923e6c1f68f331e720fa479380f71e6a11b41c38e790f9e1f4c39e8751075210e47ec92af21b610d479e8521020d0fb60248f330b4e3c9c16a8d0f1e760fb479a8ffb226221ea854c46d0fda484c95050a58c9a3cb2105c1a900b60b6441d921724724914009820a90770034007883aa12f44bc09f5093833a067c179cf2305e63cc2848d04b1e71423e8da806ea11b46dc95d507983423c9a83ac2891af235d4014811720ea1a4442e86b1043141d601482890b6a40dc10c50738bd2091a562c7ed0fd247bc562507180c203dc06c506d87be0f8c79c85771e754196187817502d541760cf82710c55366e1378d9b1e59416679782eb1e5539fe1c78e7ea0af3cbc1758f229cf30f2473c85a70b5a3cfc79586870ff141561e98f3300920f448c250538b5a0f22827c64f1e5941361ba8f2ea0971954796504981d201ba821c2eb1e5d40f6678903785ce3cba817c2d51cef39dc79240ef81de09dc11083df11f1348e2288d22a04f11447994d458006003c6a250198656065a807c4e907c23cea3fdcf2703361fec792500d843e01ec794500b8b660e1c23d83ce8fa30cc404b81968f7b432c3de90648a0743243e885030a0a28ea5a1cb43243d3ece650833b18e5) (ReplayFast.packedGroup 6 0x3cac16a805d0a8e015c792811900523aa410a418b80ba3c8c0c582d906c63cc20c5c2db1e5a3cd40c58f3f0b6609ec02e8f23035602ec07f81c7107648e21b1c2db1e5a09ec06682d506c63cba13fc27f1e61062e16d8f2d0502062c0d1c0571e4a00ac014808503463cda0c5c2db1e5a0a0423b818a85b7017479181ab017603fc7cd8f2708363cfc7428029010a3cdc16d86012381106e7cd805d1e4606ac79a80bb062316cc111814c85b7015c792805d1e4603fc18783211e620b6461583111b05068e2438601048e05a421b418b80ba3c8c05d81ab01fe3a120a6c7d50e460f3a02bc41b1e5a3e6c16d80571e7e3cd40a6847317ee3cda0a6c18b1e62053401180cd00ba0524015801d03460b541b290a11d15068e041805d1e46068c20d8f2d1f36123a0c5c41b03163cb220dc0571e7e017479180831e6a02ec01180cd050211dc16d80d901f63ce42368ebc85b7015c79f805d1e46068c0418f3500b602ec234848709061d0479b8f3924f20e2c1ad83c6831705347cd818b1e56017479182db1e6a01747918023019a11a423680d91e7203e47438f971e4d05361a5805783163cac02e8f2300ae05347968f9b08360b641e2c2851e61053613d80579e6a062c79585b300ba3c8c07f8023019a0f1402b80db01a63e6c0e380d91e723cb416c848108fe3cc47978f3d1e6e0dd44c2814c80af3cd423d818b1e5616cc02e8f230346020c02d80bb25021d048d692790af63cb411180568af70174791818b1e56106c79782d91e620f140668362883717a479a43c59e6a11ec0c58f2b0b66017479181a3010602ec07f82d52472071e79a805d1e4603fc01180cd01b6034c06c8f39090211fc79e8d571e6d062e014841b038e3e6c0c58f2c838f052420d81c700520f142bd41c79e6a0174014847b1e7e0a2c0e38218883700a420d8289206e08422f4c47b0af7017479180830346123e07f80bb2471106e0a48f3500ba3c8c01180cd0af60a2c23b841b08d211b406c8f39091e03ec07c8f270e3e3cb48f3871705aa0d0220dc05d029215ec14584771e46068c041805b01761c24897841b0e2d15ee5ae8b790b721a2c08d436386ea0d8a2a2c19d1e4d106e0149096878b0b5410a41c7858a3a2a02ec05d038e0d2e1438f3e838f017432681a584f63cb202bd2bf00ad017679a805d1e7e0d2c01180cd038e036406d83c51e5604447928083017616cc23d8f2703361f54960405d838e190c0d286011e6e169c02e8f34834b071c320405d8696008c06681c701b2036c0d28f31078a3cac0888f25017603fc239805d1e7a106c0cd8f268837403c675405d80ba020c0d387db0e120b543ae857a86970f14795885d038f071c0d28f31078a3cac088811501a611dc79c848108fe15141a5841a883b430c743441b9e4a034c79c847f1e6e120479e85271e7e16ec7958f350b662cb21a5c2231e5a09fe13f8f2e838f069479881c71e5e0ba43fd41c788d2032c0d28f31078a3cac02e81111e4a020c05d801d0e124a0490b87410eba46b490981c706963cfc20d847f1e6a3ce42d9841d002e015c1118f2d209a0ac220ec46901960f24400841c883704447928083017611a41e28f2b00ba1c243ae8741038e0d2c79f92172426032c07f801d00523cdc20d8247061e353c79e84811e6a3ce42d9838b1ca20f2420ece8707a201e220dcf371e7e11a404180bb00ba1d040e39217242617a420e85271e7a120479a8f390b660e2c1e4849508351076234841d07163cd22a9c22500e50d2e23480ff005212242438f351e7a3cdc2938d4f07161c320d2c3c51e5601740888f250106044c05d8029066a06941a584770ebe11a424484870e823cd479e8f37038e149c1c5855308391d7e1a58111066a045408980291af235d43af880e90bb033411182251e5a41c4743475f8ebe17fc789480f8c860d2a23bc023019a036c06980d909063ce21a5c1111e4a0f147958023019a3cfc1a580db01a6036479c848108fe3cd479e8f370a4e11da2a9c5e90ebd11de23b89570aa50d2e79f81111e4a06941e28f2b00ba020c05d834b242e484c79a900b19a63ccc1e88b6d07ca3a1a3afc247254a09021e2d04307891c3620e830f20e5123e79c80fb01f23cb474383e51ad90bde0148212817702ec24783e9058a0bdc6bc8d7504f23cfc2ff885c891f02ec13683c58052084217bc0bb04da00a410880bb05ee3cfc13c83e886b70f7c82a8e868637355c79142f784da00a4123826d004602ec015801d005235e46ba90a10986084c153c5b516a90726952848e817709b479582771e7e02ec3208f2b04ea3cc40e483210056008c00e90a104ee3cfc0148d791aea17fc1538f3d09863a5c277811a854f3cac13b8f3f0c023cdc13a8f3103920c84792830f00463c9c1e28f39018202f407f856b0a4e353c470875e83933cac1378f2d019a09b405d82751e62008c06c82771e7e00a46bc8d75048e451c2ff82a70e060d6a05dc0231e560f1479c826f1e5a09d479882771e7e02c413680ff005203346bc8d7509123cf405d836506c2091c16a82c51e4e0d9c1ba85ff0ad6240c17b87b31e4502ee13b8f3f090e3cdc79a838b09123cf401183c51e7209bc79682751e62030405d80b701fe00ac00e830f21420c8418d8f250a4e353c3ad875f2426071c20e85e9101e3ca40e4870d006e)) (q (ReplayFast.packedGroup 6 0x194795826f00c23a1c1108f9b11f20d2a0acc0ef1e72015c0328f2b04de018474382211f363c8c0ac85a703163cfc16d8479000d062e02b80651e5609bc7cd818a82b3015c0328f2b04de3e6c0ac8f3f031711ec18841599e4603bc79c805700ca3cac0308e87044216b41f288af110a20a4003c0071e7903be02b80651e5609bc0308e8704423e6c06680ef03320f7c2368f3f0e26169c14380d900c63c8c0c5887902b1062e0d48f31035628ac79e415980b22aa2032c28300ca03340ac8f3923e23cdc79a81591e720194066818b1e7a1204625418b82b23ce4032805700c23a1c06680d909063cfc2d4827320f220aa0acc057051e412a02bc0571e59033e0448cf080af018474380cf0b4e09fc0c58f2b02b2472c1328f29006e3cd42d483e51e7e01bc243871f00ae3cda0c5d0cb019d034e1038037211d033e79780d30316033c8c3418b80c23a1c0328f2b044a018c8618f231e6206a497e40d380c23a1c01180cd1af235d4069822504563cac7948f2f1d061bec0e782ed08d20b8c8618e7f1e6635ec79a40d3843209dc2dd82770432018474380cd1d0611a479a8b7901a63ce423f8481207a3cdc79e818b0df63ca486182f283170184743808507ca062c8618b4481a7018474383e5004635e46ba80d305e63ca437d81cf0d6639fc79981a3007249e4394904884ef018474382771e5605648e58f2904ca0bcc79a42f5a2ea084a179c0611d0e0f9401b84691b1109de10c8f3f00c23a1c13b841d1e6a11ec16dc3e50e250996030841c8433018474380cd004e0a0479c80d901a60fdc2438f351e6e394493c872904ca09fc6c980371e52472c10c8f2a84ff0184743822504563cac8e58f2884cb03340138f3900c23a1c2438f371e6a394493c872909123cf41fb80d304323cac2db806d00c23a1c0118d791aea001401c80371e663ca437d81cf1cfe0b54178831a843301842a98e8680c308642d3826500c108661328f3504fe3cac2d6806184323cfc03080cd05b63cb432a8f3909061f8216dcf3504323cfc7938061019a009c14081c71e72036479b80d308da0f74244838b1e7a0f242b592130fda126c8a082a78092447213fc2191e7e075c3fc426581ee03e484842198c963ce48c08d0f1e76086479582651e52087c41a42658c963ce407c864d1e5a09ec84942199cf2429210ac273242d082e0e78d0a820f041c0b541a588da06741ed81a500223fba0d2c3db0349071e243828120e106960ce81b4834711b41e988e683333cd4795826f00be034c234864f1e7e121c2448f371e7a02141c5835b20f2473a0c5c1ab035a0bca0acc0cd01763a0a083c30f1b0502ee44e80fb1e72022679782d505d60b9c7918ffb1e61017601b868680af474c624402781f61dfa003cf271d0e001c0138f2d04fe02cc06080651e563cbc06780c51aea0b641bc8f29055a09946864007819a001c140874a804f015c05980bf004603340328f2b1e6a200c7cb822108e6009c16a8f311e6e01cc425872506ce01741b2873f21ca3c9418781c50aca0222003cf271d0e3cb405980bf000e3cac0838f3106d2062c16a80bb0aca1ecc0e280050ede48dc79a83e5041102ee16a8f271d0e015c05f8469019a35e46ba856301761ad429084bf21ca3c9495d91750e9a1d640ac830f048e17fc57882e31e5d062e74380570681041e7938e87000e3cac02b8107031602ee1f980ba8317033402b90e51e4a0224187903706c9041e09c8469019a15dc0aa8a2b0b6e3cd42398f371bc613da003c057016602fc06080cd10063e5c16a8f3110960d941b3830f020e439479280890aca0714515873f0b4e001a044c0bf10ee1484044813c820f008c02e80bb9e6e11cc79a405d96a22c6202bc28b051a3cac7cb8f3080470334011802b00ba3c8c79a80571e4a02ec234847b08f211cc2368f3f1e7a3cdc79c8539085e0fcc793815509420a2c140828d1e563cb479881991f2e3a1a05dcf27034a041c79f81a303163cf40e3805d1e4602ec07f8946820f062c79e81a5038e015c7928f3500ba3c8c00e8023020e3cb40f78f391e4e2e0c89e8e86820f3cd40838f2b0b66062c79e81a5038e017479180bb044615140a641a5820e3cac79a805d1e4602ec0d282871e7e16cc10583c4834b3e6c0d241078506062c79e80571e4a046408b805d1e4602ec07f80291af235d40e381071e7e0a9c0d1821905aa48e40d490751e61041e10a8f3500ba3c8c07f8029020e3a1c1ef82f70b4e0f343e9912f04220b5493e83e8820f01740148211020e413a10ac18b1e7a071c02e8f230046033479c84811e4e03640ce80f91d0e062c79e80571e4a3cd402e8f23017603fc742858f010a0f6479b8f330a72441a0e3c023019a036c06980d909023ce20c5c02903163cac10a8289212e062c79582150512017479181ab1e6a015c7928119022e02ec07f80291af235d4615875524f2071c91c808500223cdc1e783210b4e4aa410c860305ea1a420e3c029038d08560c58f2b0052085416d8f9b1e5a09f40e3c1c70b4e084a16dc2db1e6a03fc02e8f23042a30ac3aa927903163cac0d580571e4a045c05d8029247200441e782830b4e38ac10c42db9e6a03fc02e8f23042a30ac3aa927903163cac0d580bb05b60ce491c42db80ae3c9408c8d791aea3e6c796827d042e169c0e342158316) (q (ReplayFast.packedGroup 6 0x3b841df4205934628fc09089e48167141c3ff87cb23a61dbc1e380bf01660702101c4790ad20f1c75a850683e30cdc1a18c9283af0fbc61e92410411073e56e91b314d106ae08187448353064c02581908333042c0b6418b8096029a0acc55b1899053642c88568277187497641078da63fda077c6992205033e0678ec901de15ac96440efa0c2089477140cf9d9608ac10f8ef10ad63bb2066d1db060503161db84e081830cc40c840bd8056008409640bb88fe46ba05ac4a108cd02260d9817280df18842554069849a105c16640658762138a031c61d0c42047a030c69d0ddd015e3108622806f1a3433f82fa804703ac10a4017969a17bc19f834313f9004e197837e801f03b468a400781e609648c94005800a0b540078cf11e5500160078f2b002e3c8c0308e87000a015c06d8023000e3cb41388f311e6a075c1f28d6d00ca0d3438f400780263cc40078f2b000e005c79180611d0e015c06d802303ae01947928851006200dc794825703e1004e02b80fb1e72003c7958007002e3c8c0308e87000a030405e80db1f8e01ac38f8b8525e1003e7978057000a09bc79682751e620dd431980171e460184743805701b6003c79487910e3e479c00280bd1f6d003e00282751e6209bc0078f2c800f00140308e87000e3cac1378275043a3cb47988f291e5e003e1ba8062800f00140308e87019a001c798827107da3cb40678f38800f00140608068800b001479a80171e460184236847b08f23ce40038f3e800b003c0098f2b000a01a681b80171e46015c06d80611d0e462479482271e5a03ec79c8f2717063cd2002c0171e46151400780131e5601a400b8f2300ae036c0308e8700b2478c002803724723ca416a80ee80d3015c01180831e4a075c032d19f0fa239d2009c013002e3c8c02b80db00c23a1c02c8d731aee0194796806906ce01bc38f87250e4e1cfc3c98f27054a067480486150c56020c725406f8026015c06d80611d0e01ac044800300dd01a6009800f002e3c8c034854500dd022600b85451e4501be0328f2d002e3c8c030878f1d0d01a600b8f2300ae036c0308e87010602d4792806923710196009800f002e3c8c02b80db00c23a1c793819d23723cbc16a837500ca020c73b4065802e3c8c02b8f27033a036c0308e8700b22362009c00f002e3c8c02b80db00c23a1c02c8221043a3cb47948f2f01f60dd479c8f27033a0194315871f002600147424065802e3c8c793819d010640bc032401380ae036c0308fd91d0d003e00b8f2300ae036c0308e8700b23cc40d4800f1e5a03ec79c80bb1e560b641bc806f1e51003e04480611d0e003c1138221020e3ca40e78f2a801f015c06d80611d0e016400b8f231e6206a40079217248a47bc0628f2b05b204ec009927c818b02240308e87018a00dc79480ef839e015c0648210818b005c7918f3103520184743805900ae036c8f1800f81123cc400b8f2300ae0324001800f018a3ca40e8810701de1c7c8cd813b122a3caa09dc2d90405041e02b80c900c23a1c11082111e5503be02b80db00c201ac74340c58112005c7918f3100c23a1c11380bb1e560b6446b40bb99e2022600b8f231e6206a402b80db018a0184743802305aa02ec79580ef010a003479b81d7020e3ccc6618f2901123ce407d8f2d027646dc694410781de003400182d5002e3c8c0d4805701b6018474381071e5a03ec79c83eb239a01b2083c0ef01063c9400682d5002e3c8c0d480611d0e008c0668f2706d204ec8c5875302ea0a4c08340ef85aa005c79181a900ae036c0308e8700b218ac90b876b23de022400b8f230352015c06d80611d0e016401180cd1e7203ec7938f2d0e2e0da45c38f2520ca4022044c06100ae123407e806101123a1a05dc2d5002e3c8c79881a900ae036c0308e8700b24bf41bc82211e523cb407d8f3900df019431592390e3e00147ec406580ae03ec79c80171e46036c0308e87001a04ec306912f1e661c943bd406384ae0aaa02ec56b0aa1005e00b80ef1e55005e79a805d23a6015c00b80fb1e72018474383df08da334c62483cd1e7e3cdc2d3863e80bb015c00b80611d0e35e46ba80631e5602ec358805d1e7613948ba871500c6416202ec05700c23a1c00b80631e5602ec358871f01f63ce406d80c5004635e46ba83f500ba1dec7948f330df6073c1788e7e80c71c7c02b801701f63ce406d80611d0e018c10e8f290ef61834799406380ae005c79380fb1e72036c0308e87155e3cec2748f351e7a11b40d0814d04ea3cbc1338f30802f3cd479680ef1e5609bc0308e870442018c38f91d3233601942d68205002e0f2a032c0630e3e3cb40778f2b04de018474383e31e7616b427480651e79018e01180cd028e01847438f2d01de3cac110805701b603140118d791aea1ad40ac8f3d09da13a479d83e300ba01bc794803900c6449c73f8f3282b309bc0308e87044211e483c814d80ae036c0a640ef80460334821814680cb11e48e9805701b601847438059079e004483c862a80af015c79a4063804603340a382e51e5d015e02b80bf00c5015e0308e8700ae3e6c0328f2b04de08842d682da80c70564031818b08e611e479b80ef1e79062e02b80651e5609bc0308e8704423e6c0a6c5ad029903be0778f390902018474380cd23e2062c1e883d920da409c254418b80ae) (ReplayFast.packedGroup 6 0x15c431283e9065a0ca419880c303b60b7425f852103fe06f437d8bd1029214fc2a3828313211bee19883e9132211de3d387bb0f5e21d423b8ece83ff0ae429089f50506151c0d08de502922f8c3d487af229e1e8c43a82cf144e3b3c23e81fe8ae30cb419483310186076c16e862505720fa427e84bf0a420db43dd87bf0f2e1e9c3e382cf17a20524598853f0a8e15c437d812115a20a0c54546fb99f60a0c61346258c4a275220dc41b1bfd189619683290662030c0ed82dd09fa1bec31289ea8df7076c37d851513d11bee4f08331131e076c1f481bd065a0ca419880c305ba0cdc1ae830720750fa619683e913b11896354834310d2456c2a3884f1bca1e9c5e543e9865a0ca419880c303b60b7427e84bf07d20cb44f7832d06520cc406181db05ba1e443128515198e156c37d46258f2237940a4833101860cb419481db05ba0d743128ca5155a3a8c66f87e396ea105a312c331065a0d0c35487e50f5e21d437c862502620c1c3f18df88f230cc40618131065a0ca40ed82dd06ba1554183879106863eec3f1ce8d141d1e466528ea311b11bee19680c30662328c60a82b91bca05246d88d1a87d30fa45448f4b18110fa6352915b242a213c42683e90f4e43bc1a187e510b21f8a16ec88513fa0b7437d89d68e2b2a7463b8f59191d1bee506845d13da281475b899285bb0d7427e851506160b745c58bf5180213d622e8d8c85bb275c09882b708ba3e547dd82dd067e215c647445d932604845004283866e0af41418a5683b7030c309833106520cb437381da878b357c27a420f8a8e3c7a0edc6110c12076c1078c1f156e325c5df8cd902423adc71d8ce0841f083c1e284271aba30fc5698cfd02423adc71d8d20878b12fc29e85431aa2151c0a483c5172230a45468bfb10ee30ea1e2ca5710da1e5c3d387e5174231cc5e98a96841f12fc65083c5197231646078baf024207e40a48e1b0fc9076e6748cbd097e340456b8c8517ce310c69a812103f23c340a4879524662f8a061c4bf0662030c08dc51111cd030e19680c30652076422e86e10dd60cc447c8835128e1ad425f81db0df638740628885005e20f480182ff0236083c77446fb86520cc425f8de911f2109c4ab41db81860ca40ec86e10dd60cc447c86b5097e1bec442924f0636158476c81f912ad0766196830c81870cb418488f90c261bb419683290662256c1ae84bf002e030c40c906b207607647f88d5f0212329c29f41d998f2496477d83310dc2092407281d90e3e1c848f3872d027a19f407f8f71014204b20ecc9010f22426483e889d0e2a07640ed883a8187132425f8e1d09c2221422a80c292b70d7463c84c9097e37a42a184e11abe256c00b80c3216240ec7f890af1df6116c23980e5170642ca4add273188d030e1ae80171f7640ec7f88f710202030a4abc6110c12297a4a3c6b5097e0b0c8ba82ff110a1bea47cc6130dce2c7447c49158c2228c2481c6030d2123e65188a350bba26da473c6ad1b5a13da37dce39097e1ad427b81090df51fc65f492e883c307843f848e182ee27e246ec33b10d1236666f8fa291af26840de8b72910b13a46af8de490fb3034608487995a6279c6908d331eb233f243bcb2302422fac3d6485d8662330437d48598292386242bd21b174921461a187e28e1b066c386458f85e6163a425c19b16ad075e01c81d6834b03b40d2483b8d3a3f0a41ac4231e291d06014874090570cbc5b747238db21c8a38ec6cd0e3920a623991c4904703ec1f6480f88da2a52401c0fb190d1fee36a8d0483ab075466d47f981ba349a3f0c47f196d1f6e2438bf68faf05dc62047d588023f923d9c4b71b0d1e3e0d791988eff03d4726477b8d9a3f523afc32b166d1d4e25f8b488e8b1a5c78d4741803a2742391c6e112c11c7634c87d68e2f18644ad42538c32094a389c6d715e1025604a8e2683ff07fc2bc470f80a2459a386c0df10451bee096813100a63962343c32b06622baa1dec04f071a11541de468183624452320c539224918ce1eb8ffc8c471a0443e460da5ce42ea2f4c12b025215f21b7c6d306dd16de0de831c8b3b14440a386c88b1f163c08f42cd859a20922cbce6b2061163e3108fc88af7193c1b845538a36397a2a2c20f24c9141619880a309e32cec135448f8d6212dc27844778c920daa234c6211bb1107630a871088374a9c4fc4417824205fa1f6c483095d0fa6652812115590f163088aa6874b2d2421480d906f315844e643758d361ab46f1869086cb164c2cb824686c71814143864286b71364103434d80a62d021a5c4f70212195a1a0c7bb0b210ce6029896c85a30ae4168431b85fa0bfc14482f4862314448b542f78d2e380a0a3c4b71c3a136c02983bd00560e441c684f109ee06dc8d2814706fa01d46a642f38c3a3f22176c4bf1c290b8636683a485b71a64366873910423ef43dd856906d909de35082b90e1e09dc38c87950ad21c7216cc2b90d9a2372166c7c113f10a0e657886d10ea1e5c3d387c1050649ea149c6a9067e0adc34c86cd0e721b6c417909f0f421eec3d7854905c20a0e4fc89f115ed09fe63c8c5084ef481c6ff42758a0a37fa137c629249903f692c80fc84cf119c217426588da2e0a126c19d0381086605e859d229a4a2210ad16d10da08463d387a5165e0c520b8c16b02e206cc29e420780a6)))) (q (q (ReplayFast.packedGroup 6 0x3d042c1855b0be6083a258c6cd14ca165c2588f410ab617cc8cb44b1950612c42808a7a8b2f2ec48cb8501175511de04d81370d6211dc5ef84a38b962f6a23bc1370d6a0ca4251832d01360cc4061869f0d6205fc36684771ade2b3c56685d114e111de09b809b0d6233e467b85d1164905fe0bf8be115a2320c67d84a30da635ba0bfc1ff14ca05fc3698715174905fe0bf8aad176637d4652417f82fe2a147c18ac282ff06f435188530a023f3209bc32d06520cc4061817f026e11dc803859688ef2e945e786d30f2104de0bf84bf026e14fc2a3809b065a0ca419880c308ee189427e8cdf14b61a4c91386d31419189671c811d13d6165e75f8a0c89271b4c19b885288ef151c5718d2b17de331c64781bd0d320ae4369922706df13f43be8e3882ff04dc04d832d0652030c0bf836f143611dc25f8a0b05b227a223bc6cd097e14fc2a3809b065a0ca419880c3049211dc19d84930cb21a643cc8bdf0b2e2a0a249c6cd14b21ce440f9031134d0dbe36684bf0a7e026c1968331018609245328711229e0dbc224c62522310dbe19483310186026c2a3844914162994366833b21be269c53281bd22c6193c1b7444994ca1b34388914f19f22f7c6408b77159d09d68a7862482ff1b3425f81370a7e151c06186930d4209d439c8cb5065a05fc22482750a02283a224c17f065a0ca44fe80c30892047471c84fd232d11260bf832d13b20ae436680c3213d09d61968a1302ff05fc25f81370a7e151c19480c313ae0cec410417f897e04dc29f85470652030c410833b02fe178c582417f897e0ca409b853f01863ef42a3869301361b3439c87370f0a213c41086a123be103c13a8f8309fa0cec25f817f140231e426d839918da125c224417f867627fa09bc493026e030c36686a11a3a05fa2afd2e925162c8a249c329141a1b4c09b86930662124c2a3832d018605fc27e8cdf244e296a0bfc3290662357c439413786620ca424981370a8e052404d832d018605fc5718d2b17de331c64781bd0d321b4c913873b09fa1d9c71c84171a0d05fe1948331092604dc2a3814901360cb4061824902fd0b3619d86cd10b620bc919866715ed05fe366865f1c7213f423b817f0abe2ec20bfc17f17be2a0c81881bd059905fe19d86cd0d3205fa23bcc8122322a6c5d181bd08ed197e3668a650e721c4442d873b10da453c91987670cbe320488c8a9b1746411463a465f8c4a0cec5848af68c4b328c93d8bb083ff2b8c5f78c8f1a0e1b4c0ff455f8d321b3442d923314362c8c505452381be023a258ca83232e2a12249c4bf06620ca46af84fa878b2b643f24159878a30040ac8bd0878b0f143f28be3198d0f1664791191fbe2a6a107d1971c7e300a0c2c5d50a4505fe56c8bd081370cc4194809b0d5a12fc59885550a2a0f1204dc3290662026c31280c3065a12c40bf8b9914f22e945ce8b9f0d9a35c40de87bb06e20a84577417f865a0ca419880c3013612c43128993030a31dc34c83310652189406186cd0e761f1c36d87690f820cb46298c71037a1ab425f86eb0dc248fc5fa813108ba3e8c0bf820f213e052427e82b523be14fc34886030abd061637384b1132606146288c6118ae1b34249834f189d061637384b11326048434c86ad097e061439d8d6f0f6a19c426884d589fa1b0a0c2c121204a1b343358c6f19060b3c0de8dc10f3a1d140c281490f8e111c914853e89631b9c258420fa062083c6e044b18c4a12c44c786d309aa0d3c32f8d710f761c4c5e18bbb09262f82389cf8913f1197e3698bcf178e0cec0de89f910a61eec3dc86590cbe1e9c8778799041e2bda2bac1bd1f5227e41508afa89ab2ea45d68bab09260d3c5d344939ae2207c34b839d092613fc26a857502fa113a258c4b10c4b12fc08d44b185721a6436984b11ade1892258c99b0da61ea204dc6ad01860cc4194832d0dce076c58e86c30bda13f404d8b2109621c4c3c887a9857235bc34b92090db6427c3e08ea3132a49a44fc81e91dc91e466b887bb131e27844f5858313b11c4e4ee86990c4b3abc36d87c11336401c5078a3b0b0706f44fc44b19402275c34b845d1d7111de34c922685071a3418d409b8a2a144493a86ad097e0cc419486eb0dc238540fc85611db205ac00e8c45177212c404d84ae83ff048475741db8dce0d3a061c6e708ee0d3c2b886eb065a0ca419880c303b60a0c2aa85610b0612fc370862503f207fa312c6b50c49160e2c181fe8df7184453046259abe3b64186831a8abf1ad437586e121b6226494744778ae20a0c2af8555018612fc23b89568b0712fc2c981f91db21c4a2b8c613122911de1988329106a109c68b801d077e12c484a8bb887d30a8424c85b6869336cc591428383b60cc419480c30c260cb414142dd9f663402141c4bf0a7a37946af9001050614544ab84270c2233a46338c9724d22efc46b8ce0850713f414184270c2249a46738cd91b1a2efa141c4fd1aba184493486091ad2363467e41ff8c22182443c41db83b613f4061833106520cb416e83e90c4a07fc19b833b15263f340908d8d02b214540988cdf060e3e8a0ffc32d06520cc430980c303b60b7431283e906ba221427e86e70ae207fc2b28b311aa2155428a858302920c2c0988bd11fe23eec3d49007033a0d249418f711bfe11dc2298c2083ff15c4196833119be) (ReplayFast.packedGroup 6 0xb32209c33b13d2263c10a89de87231ecc71b812d02121ad47a2434586760a844448591040a279490e87ba83b317b40ec42b58baa1c1a12fc02b004204d20ecc1d9018613f43738e17018613f419886eb0dc2097c3d98e37025a2da422b425f86620ca404d816f02620d147cc83290662264c1a281311f4605e412f800484ff0e44216841306520cb4370843f04fe0ad415b8d4d17e109fe19683290662026c06184fd0826093c124843f223238dc08e842d163e427c62c85db0c2e09fc627443f865a0ca4198809b018613f42098e37023a1b84375824f085a0e443d982b924f61e54919843f089232b4663814f17a2156c22bc703025911262098e37023a0cb4194809b085a0ae458f909f089231e422b85dd0c2e2c3222bc613192d112622485dd0bce3242224cb0b162510fe04d8329163e0cc41968aab213e2a9c2ed8617153e31e45504391887e166c20980c309fa19fc8568d41072238dc3d9802f0212260a21fc43f08260cc410c8e36887f104c06184fd085a0cb419483310136093c71b82490b262c7c08e843f18b232e415c8609213d10fe34c811d0c221b6c3cf85d51b7110b61968331018613f4209824f176217545d74413818613f4209820e882f053c09087e28827026c1988329065a151c5088a0f132a27f425a814f0a5a202c8a78b7713b10c2e0a784b508ae49ea168c14f096a0b42121c2430edd0b466598d1a842b053c10a428996be0a2431142bb974a2a740908c7685272e5c5498121185d090e8f7886a820f037461140c38aca026c19883290dce092406182430d9a0b443d98e371a8204b408e80ff0212042c0838de71fc2016c2c28293220e46043bf854720563b1c7a89013010a0394019813d033a1d348f7872d0ede148c0e28443059a1b6c4eb8a030f3e104c15d870a820f0b4419880c3020e0cb4185436f896e482a185c6e71a8216143bf8e370f6604b408484b711ce3d1435a830b1ef50b6651c812113bd0b46168855d020e030c16c434588ba275a16cc32901360cc40b7813104be217a121c0c30dce16044f581070186026c19883290dce09242ae816f0b0a0b6415c834514a2053c1218d410262401c7cf4243963e441c8c0877f20563b1c121885f1ea2014c09680ff02123f8409e874d0e5a19f4221909e868b0b64061832901360cc42ae816f020e404c0a78a5085b30ca450641078662263c061809b06620ca419686e7020d0b4637380c30b010a4e25b84f282b33fa409b4107933a264c4d48995020e0564127c4b711cd056634c899b096a1b442c085850a8e093c3fa87a50e7205641af852b132e10fc2508998849f1eec2c882a1131905664cd87f506be0e844d04107932a269c5a788dc8187026c19883290a2a1434061810702b2093c14986a122b6213c4c987a71c850a4e563817f158204dc54d424f8d9a2a0c53c86a11fee456c19d88550f361f04324859082b3041c06185150a1a026c198832902b2277c4eb89e9029e1a8419d915b109e1e9c18b415982b205fc090845d0692053c51c415982b2290c5f68a0082b336345278a0b24020ae40a787f324662bda083c50d0a2a041c4f58a4502423634535410786622a1428a83310a1a026c1948ac3133a041c27a8a9a820f04dc083817e826f47f490041079d463632061c50d0a2a026c198832d018626542868bb3020e3d2c65241078a2a331a061c32d06620ca412489d9143626543668a650d4228444488a0f13fa053c25a812109a2380c3f987fd21de201c91987690f3e14c4296853317a245bc6ea82d10a9a0d14221803d01be10b204dc331065a0924061809b020e15540ac820f09fa1b9c09b8a1d0d9a2994388914f232e1122107c6e70b0107fe0909025082d0566083815909fa1b9c19481371662052419880c303fe093c107900706921172127c1ff02b213f40618661041f465c4f541ff8662026c3738329020e04dc5988d5f0aaa0cb406184bf03fe38b4098835d0616156c7dd817f9486269c09089e882b31b9c71d8106826f143471d4107865a0ca4198809b018612fc09b86b10d6a0d740ac817f05261b341b7810708ee083c16c824f150d0b6616c9196841f1a4c1ae820f17fa171443e44778d2611dc107833f06762e2a23bca810b8a29fa083c293065a0ca419880c3013604dc35a815902fe1a4c34f8107232e2e645c684fd068620bc71c854710b9041e36684bf020e093c5f8436f85260cb419483310186026c09b86b502b205fc34f836f065a0ca419880c3013604dc35a817f0d62128a1b7c6cd097e041c1278bf885270cb419483310186026c09b86b502b205fc34f829317c2041c6414293826e1ad41968329066212fc061809b02b205fc2f78292820f1b4c15c836f020d0b6e57a8ba485271a4c1ae8293150a083c5d9429385b631841498c1685b71a4c1ae820f153a2a4c149c6d3049d083e7a0830b1c8d05fe0bf8ae31a562fbc6638c8f189a06f434c849282ff29642ad86cd06ba05fc1078a1b0d9a3d04149420f95063d045d8417f861639120acc1370d6a1ac434f809b065a0ca419880c3049211dc0bf8a650962056416d8597041d0b6e555829395360a4c548420f8d9a083c28086a2841f0b6c55141598d9a1ce442d87bb2466083c2cb882f0a8e37940a4815917a21a8c2808c528b2f1b342ad85f30d45083e36687390f76)) (q (ReplayFast.packedGroup 6 0x6120e5c14f037a183c5ec86111a010616127818502b209fc198832d039609dc08e812115da283a13bc13705a2283a0e5c27f02b2093c0c2801706620cb40e5927b029e1e543ce92330ece2c8c66f916e839705640c28017023a04845768a3b023a2bb40c28159024209fc34c86d10dce0d3c0e58a20849f06140ac827f002e0ca419686e7049e0a4c50286990da20d3c4ff81cb8396126413b4293869e313c2eb8c58849f1ac437384d4830b0564358801706520cb4373824f173e13545cc81bd069e2e6c0c28aee849f1b9c1a789db065a0cc400b815904fe278c3688293049e0af434a861123d61eec2ba42bd8d2a2bcc3088b7d06762f82127c4fd175a13fc1278baa8527053c15e8bad02362eac1d0829322ad0af615e82d18a2236b41b742bd8d2a1b4415e8bc7096a0e8496b42bd87d226b213fc09b065a284400b809b02b2277c52389bb037a29241948a03057207a438c833b14a1056604d8331133a005c198899f0dce0ca419880c3131e1b440ac834f15362b543088ec12411056619880c302b2269a0ecc27b1a7505661988329131e05644cd8331023712dc08d4159899207640ac881f0fea0d7c9008997074249a20acc15903b313fc4cb415983b215240ac8a9c83b315bc24c8996830b0a8424c831c8187178413f81d905721b4c0c2809b06620af406182d105b2265c63c909f1332185c4d042d9a4f61e5c3dd879d0ece0ae436985831f8a427c3088d1285a309fc0c281d9018649ec3ce8767057a026c19882d91f8a0b4216cc18504fe0af41988f2103b20ae4369909f0c222afa168cf2124f61e5c3dd8abb0b0633ca061c2bd04fe076415c86d3030a0cb484f8f2105b20b4406142d98c223242168c27f030a076404d832d06620ae4369909f0dd61b8445683b5106631e416c82d1142a185c30585c5193632642c9845685b349ec3ce87670f2a201c15c86d3213e0cc419686a5243618445538ca9192e053c8b781830ad2110c29742d1981e185c60342bd84fe07640c2801701360cc419682bd19622b2c684814f24f61e549198b231a490af6308827f03b2061475f42bb92e23192149c549176509fe10a801701360cb40c2832913ae277c4f089d9029e37043b387bf0b0627aa13bc6530b6d0856198898e841f143c0984185830a083c04d833104ee085416c8a7c84ef083c0c289dc842b005c10789e103b21adc1968d6313b208544f541858d6e0474107883304ee06145da42778bb6278a107c20f065a175450a420f83b2047404d820f106609dc090827f0c1e053c4ac8cee84ff09dc08e820f106618449304277823a005c198827f09fa387413b8ad10a022b0a13bc11d09fa38740ec809b06620cec149850104ee29bc15d854915750aee97488750f8208a42c84293802e0cc453885dd159509fe0ec82b9002e0cc4149827f15a10a4e198809b03b20a4c10a8a7515ad0a4e15c8ac904ff0cec6ff8315109d08562a488dc841f047435b8017041e13f470e8502841f0cc410789a10662176c4cb420f841e07640de841b0baa298a0e5c4990395083e0ec801701360cc4523899f029e0d2452d41d98652175450340c38c22328200bc09b06620ca4061827f085a2c7c00b81d9041e047471b8a65042a0a4c27e82bb0dce1ce42c085470ca62232149c11d1c6e08541498fe915850a4e08e8e3705260cdc15e830b02421e843dd82df16550a4e19b84fd0dce0a4c5428bd7179e2d3c168429389fa0aec3d390e6842b047471b817e841f005c13f81d9057a1b9c06184fd085a026c198820f042a0b3c3ca923321cd08565f78bd51506053c3f287af10ea2d3c52b420f802e09fc0ec809b06521b9c0618b1f06621a4c1078215066e13f42c0854705264ba215dc6e710da2d3c9744215866e2a145eb814f1a361ebc3d386db0f760852149c2bd087d083e19b82bd059e1e54919831283b3005c04d83290dce030c27e81d9163e10b413f820f05b60a4c15d8ba5056e427c18285e118c90c1663c8c850c2e31ba15dc5810a8e0cfc8b6886d0f2e17547868ba0852709fc00b86e706520cc406184fd085a0cb40ec820f05b6026c53282bb02620a4a16dcc8f1746483c3ca858121de0d5215dc6a5163e0cfc16d8fcd18fa2a7415b84b5241e35bc3ca86730b3e21f2149c42d0652083c19681d906ba0c247dd420f865209fc061842d002e026c58f8331023a38dc15d8a65067e1aa410786f910da21d439c87c10ca60c12107c20f0a8e1934446401784fe0764194832d0662026c061842d002e300419485e315f90856329836a802f005c19d820f0a8e085414987f1152230dc0a7841316450a4e19d8215023a38dc1494215971e29dc10a8b94852711240908293185a05dc2af444985720cec54892e9087f21b418ac7a706250a4e0908c25029e2f6200bcc3915262e5c149814f057249ec3ca9233002e0c52149c11d1c6e0a4a185c2bd0f2e1e9c1678d1b023a053c71b830a885b0764196913488271eb43d787b710ea3be42964391854229ca185ccf302422f5a0ecc1d9018613f404d83310dce0e44209842d0b02151c4d48a51148a0c2c4f5442d8662401a209c33104fe07642f68391082605fc2168547067645b443a87c10b22194c410442d8186083e27e820e8827076413f83310136030c2f684fd0dce2d3c20986990fe2293c37d89a7029e) (q (ReplayFast.packedGroup 6 0x1a962148d668d4709ac30f90be8d43120425545518daa164c5818551005d1a7e36a859310751a4e01583be8d03332424b8cce8a97287c24b8a22839b07342a5467d8932125451743df87be3b9a339c6730b5616b48604673a10216a4845454ba17a152c78143dfa1020f7c842466d80a60efa333c0df239116ee1f685ba8c1b183433392f51e0107360e68f0107b63bfa0e6c3e30399199e85a83d31df90bfe52082fe8cbf12dc41986ad0695194e73e855b0a59193e59188e124f519269398ee68c7b182486c4411882209aa31cd2691f4518de97584f300ad18960768dae8be726847858a148aa7154c77945838d06160a2eec5151c7902de05680b680bb11bc02e45db81da177226bc0ed0bb50996072826486ef135c1bb45f180561d02182c083060917be36791f28bdb01648f1459d8d5a16722f4c05b158901c623d80708bcf069c40a43a5897e0e922f1c4bf1bd102de05b8d448bc303ac82e400f8342003a02ec1a100b9034e10e80d28bbb11b463545db8342372a2e9c6d3241116568e085ba873f0e841cf8a2c856703542ca426384c60aca2e8c6291a610ec61d884668b97059c2e585410d1e2bfa2e5c1670a85102669184088b931ac428784b7069620ca09bc2b702420e8c09b45c7866205840c8431f8efe09aa030c62100c109a6134831e8b8b218478083e52175158625b853d0a8616142b08ed8822b045417e45b7809a01440cb4377821e16321b9c37306ed0fb673d83ec8393042408581c88b3f268c0de8a54842f09f410b459b875a13522cbcb5f05e90de625f8378847f00b411f45959c6a34442df44df896e137a247c50f091d137e28784de8b0b1a7436b84b90d210d6693f840686af0d5c1ac80d88b071a3c17884fa8afb17542f189be8aa313042a843c58a1a350219bc3310607028c0c9414f829e0f1215dc6370c7203620f8c2bb180a0aec0f88c4e85770aec19b8971183907260e483028aeb449c740436b86d61f9a15cc36b057109fe1b5827e85b30dac16c456f86d61c3a0e5c36b0395157e1b585e8874b0dac1d2455d86d61a022adc36b0af915461b585948a9b0dac8f8453586d639fa013c36b004d14ce1b58eee8a5b0dac3c1452b86d63c12291c36b19a914061b5875e89ff0dac3a944f586d625f2279c36b15c113561b5866c82ab0dac0aa42c786d60b1a24ec36b093912c61b58c88894b0dac88a44a386d630d20f7c36b03dd124e1b5874a81b30dac06c402f86d600ba245c36b21d111de1d18a1e88bb1c448a7920f023a39b2179c46905e6006a22bc6211de911261978866887f1844307442d86d60cac0b28bb70856429a16bc48905ad106e1b5827f19a200ba20bc69108270dac24543e98c3e1bba1c8c36b1c1a08cc13f4371875e136a1b5c36b0bda0dac35f8547178a225a1b7c387074d0dae44088a90bba22d21afc32b25c90d7623683c686ab14840ab418f8322230c0c743498662028c310826a868b06840e0431d89b2163218ac05322950b3e3a282cf0cd619c47594313832e0c2e376846686130c240bd81791f4d0c2600281771eb90ad615a863d0e0e176458d41b59fde00440da4305810202147a642df8a6a12141c942db8c5217c2047c46b087a126c959808e85b32cd45b042d1899a080a15ec4cd00820eaa15cc6d70d2209fe26384c5005d02d631080b484ef34ec06b815884eb1a640908f6c849f121c5ee4211818e035425741e790de2bec0f381e916a5076e02483c083970d748508e5a830b44c4435415981f612ba09bc745059d046e7098dc08187028c3108f088137026c673861b1701026e30c861716cd005e1988329018605640c2811b002e2a6c36982b901362b0409b861115a904de56a8adb0efa20cc2e38ab28137046c0618331099205fc06183310236005c0c283291536084493d87970f760e442c88ae2802f005c061811b14b2030c08d83291416046c061809b149e0614108814f037a030c127811b8422061419883290dce046c09b81db04ea09dc50086e706520cc40c28211023604dc0ed8275039609de0de841702421ab413b879d0f6a1354900427782420b4c4d881e9140d09d610883290662056408d898d13260d144d441db81360cc44ce83310236026c51c81370422026c1948159030a076c13a8a4b0ba626ea13ac121037a318c5b98ccc826f026c00b8331065208440c28249148e046c09b8215960a176463f41378d5a1b9c10a8abd1bb604da10aca3b029e12d4090841716ee06ec3ca879d100e48cc3b387b51b4a14b45918dd509a611d4220803f0a461544409872a826f1b0c27e81368423026c1968159042232ac65485c91621084619680c314360cb419882110236283a108c6e7042213f40ef84c90186005c04d8331065a092488c8aab029e09fc8c68275101508461968329066206144fe8e8d026d061619689d90652056400b8215135a0a844eb89e113ca06f41b887b921de117c4f541598186005c04d818504ee2f7c5ea81590a922fba0acc0c3030a0ca413b8ba302b2026c5ea814f065a2ec400b8bdf037a0af410890a2857b2e8c5d8833b17dd09fe2528cc684ef0cb40618185049209dc88c8159013632b40a7827f0c2232ea149d1591c0d09fe19682490c1e446213bc1590136030c0c28a4f0652282c0a7801714b206f4127cbd914d5061635886e709aa) (ReplayFast.packedGroup 6 0x3ec83b827301f23b9c02c80f51ece00cc040903301b63884712908108f60b6484383e304121c7c39087270bc218ac396879320fa06840cd819d2112405c7f382eb20b6054412581bb04360a92175c111194e1ad417784ed0a690b6681982d90342067484484e91fcd0b66840847b01f641dc13980f91dce03d47b380330102036c2f680f91dce03ec116907683f328ec0de899a82771a5473240e78ed6039c2b682a1038902d6051862107621e4405a405781462ee416c84270dae04ec11a868b0d1a19dc33f823103f2015c29a86a285b3058c26381f8859f187c198826b013a166a15dd1ed03df18242f7405780ae07bc29e429d8db21ccc8be428f8d3203bc36d828f0f3e39b46ee834884cf39b408e927b0f2a48cc5ff41e18676028c0f087bb0f2e1e9c93d8ec317a107862c8828f06060d240a481e084c71a5c167423b8c4212741d9863683cf127402b41e38d520d0c81a417f8d321b3c2f7866f213d05a63668fd082cf010c3c0910f1186128493941558a72335a04dc731088611d404280df172606fc0f1829d21ed025604a83e507ba3b4a04ad05107ee3b42018cc69079a42e42d9907e8027149c2f34007800e48bc59c40078afa48bc0b38713012a164c35982c1046e3d7c36a80070dca1b8c3488013023a0ddc018818708ca026c57c81551079024e095848a8063353409840139ebe0b0436a85930d66001c3718691245e059c389823700263aec4ae8b890e1e1c443fb8d4d096605fc27c84fd09a2098a009cf5f05821b542c986e3012a1b946bf823d064e057415d819701260b62003c5930d66001c92f85fb0b71001e917823715f2055415a83d103e60c9c1a88f5f0b260d9c34e8e0b000e042c0988ced02662d1c0ba8d551bda00c41758d391b6d001e34e8d9d02fe004c003819682ab40143f94095847608dc1a88327012a0ab41bf840f02ce164c3598f5f02920b0411b922f0daa1b8c34884b302aa15f42c986d5107605fc52785311016453c4e989e91f2627120aacf5f0d6608ec04a815d2536036204ac5fd02ce164c359823b058208dc7af8351245e1b5406380cb02aa1b8c348928f072643b43be80950569055606580c70fb63d7c1a88327245e1bbc33c869d03ce3aec0b681690056158c217851302aa1a4c1bf800708cd079e065832702c2004c00380fb032e3b842c6826682d3031c0cc857d03e61a740bf81e682cf164c35982c1046e3d7c1a8922f0daa3a7c2c2816902ce1f6c58c853b0d2207cc2be817f0262079e6ce8da303ce1fca0b3c4bf1ebe059c35982c10b26161474f823b046e0d44193922f0daa14f434886e90dc607cc098837f000e124c231857d02fe36746d48dab000a1fcc21e85568fe72cf45f28b8085371fcc589829b16b5193e3e0879f0f5e193a426c3070d5e0c32423c0e500e5172e02f808508e6485a2d2c6e508cd127e24f819685af0154027841081330b5c19586d70c3a109c2d288d10b9619e4345910f013120f634c8f6c876312841d84159802e056413544ed89da13bc893483588d610ec413482fa3ce474c23c8fed0c89208614d82a1139518c6318893e903f035c95b4693803a1a4a40cd28f085d20560648c7a8ffb49cc24fc49f19d9190e24186428feb420423c908885f74474105918305f51fce150829f15d11fc64d5829f13651f9e242856289e30cc42784309861240441848f4f1f391c5638a8ab088af1b5c22b4115822a1a423f2c79125d51f8e2138d168e0f18bc69a45978e0e129a17cc6af0d36165c17c43a3936e0e8c4dc466d8cda26ac0f489c88f6b4a3c21a45238a1e1ea4291431582560c5427047a982560ed427044f59bde13d23d2c2c909aa0edc09584e28cdb07ac8f044c18daa13022dec6b31066143c095855f0b7a0834291459b846a106a1f4c6d507d1148e2cd8522877f0efc3368a18813f027c718479181460cc4736879103251e862c982bb055d0ece04f83b281331874231860501320daa1b1c3630c091096212802e8f3b028c198861d069239b40c98231046a34ec08582b108c64a1c23342d78656169434582d6883708e420d479b8b320e5a3ccc12b14311e46085858c8f070594770858d1e11169621385a485af1b54213813b11a205942e582d6805b00b4734477d847a1402216c165085a04ac18a8e348ebf1f0c43244d38746134a2d1c12105a6168c6c544c18b2614b209bc617026d12ee366871088ef28c451e839d14490e7e1cf847686e31a6c26042c989760dc20a7c6d3029d072616481c88a27144c905432f865e36d2047c0e3011d0a0e34586850505171e26a802f09b2171a1d2c23107491d4e07b826a8e97184c30a8b628e8b1ad434884f705d201d220bc6d5082d1d0624b89b684c72ca42ec8cfe809b013413147198c26338200fc01f01491c5624c8495156919f636986cf1915152e33e854a8a7f3ba45a5853e86c712241b147138d9a1b4468f4595a5521652387c6150c222e02375c6eb134d11de510847714491a8630a8611139d160635085808b1721f41d0858a8e17119c383cf0f08c90ace81c8cdd05662542381c27f0a7d1bee0b284c50856150a260c4c11ba11be606480cb0c851bb636688468b173f342c5833b067e2fd2340cce30d011bae52c81bd14351b8636a88628b3f167c50b46bf8d061a3c8d546b196b2064a2e8c6270ba1))))) (q (q (q (ReplayFast.packedGroup 6 0x39422190170832100c38f87c3222e129c3f090892106420421c8b64880705e483f83cd0faa3b9c01c840300d910660bc907f079a1f54773803902ea1062221c17920fe0f343ea8ee7007205d40c384199ece1064046872f246e100c3fc4419800210e42208ae7102a153484144098fea31a2201c17924750f3607f83cd0a06421a1e6c3cd0d6e421c0bc907f0002445c84283e708063b9c72087250e9e0dbc28543cd8d6e00041e68b7f1dcd0f36844908702f241fc01c83ef206615a489b82088333152c8424179833205e2153c45b08a23d9c1539082833303fc34941798b1a03fe0cc908502f2421c07f83cd14460664842817906de421a201c00116fd0f3600083e707ea41fc773805300f10ece132903281ff05e40cc840b02f2066407f840286df15b481941798a1e05e216cc8451dcd05e60cc908502f2144416c41798332421426c907f06a213240008b7f1dce00e40bc8e4086a30f4c84042d989b241fc27e811d088e11147b392731dce0fac4ed8661145106660cc84a705b222b219ec00106790b660cc800105b20cf623f84ac85b30b641e881990002420426c90870992420c19e9089090212b219ec38b040640ca181ceb50a110b662538199a10206646a08199210e116c2288f672106460416c42ef90d6405a16cc2a71dcd066621c84c909b241fc3ea8ee7033240ca153c3e305230e2c23992e10ff1066691d80e5007201b40bcd0810e421cf41b7416b8b1a41fa086c50d026103fe00082a681cf10f473140e182120c72047c249011d036e1d987c48123000488e403d82120c7491a40018606039c844903301c242142b5846f05b2036c040810d09361fac3f487ef0e5a1cfc07f84d7011a000401e8033001e416c773807b20ee0a4404840ff82d63ec481980ff018e05d40bc8198821b03848428447021a41fa0b5c0e1210a039c84490330ad611bc16c80db007605f4122907f021a2dec046410d81fe038484280cb087210f494b908281ff1484177816b202e03fc7b38179206503fe07380ff0a4205ac2df901705de05d481981771f6204347fc416b85de05d407f80c7022e0c8c0b542efa066038484280e7211211bc06d856b0342153c3bb8773038109162238b7b15c9044e02f908081e30ffc92c40e781c24214073907f01e23b9c720871f01ef474c407908081e34204073907f01e23d9c01f80e1210a111c40787cf1a861cb420440e781c242141a880e1210a039c843919d1dce0ec481940e781ce13f407f86830d1e13dc07f86830d1e0bbc089865681cf40cc83e833d1dce03dc12280e706ff467484340e7867a3b9c07b907706d209c40cf80e71ece0384842856d01022244333433d833e039c7b3808101fe0b64070908501b6016401983b1210e15b41bf82090e3e1c948f3862b0e7e0cf43868d59027e405c0ba8fe70646357a073c2d901c2421406d80f101e63b9c83b903306d2067c1d890870a520dfc00180e687630f34840437f8ada38a4104435188da420207fc0ff06070dfc7b340e780b2067c2f080e6828311ac84140ffa06603fc773803306a2421c1d882d901c242142b682090e421c94394872d0e7e1dc43869017060641fc0a08439087a110a0a0c2d901c2421406d80c7162e023424d8fb108d60502181c0ff1dce0d44843803305b2082439487710e421cb407090850ada0ec4063844715ca20d458b83028387420c290846b0ebe106207fd08101e23d9c040903301ee41dc1a890870762038484280db1c42122c83f804909a210e421e9083071a0b7c66e8d3d02aa148480b81790336070c0ab80ff020a105c2778fe6838711b402f856d0eba01dc384876b052e070a268c0e1210a11b48198351210e0ec416c85db0fda1fac9098d430e5a2a94204c0f11ece40cc58b8fb101b6031c046840902ea05e429081998332405a245d03301e23d9c0709085088e42a42ed435186a2122a259c4b30935122e84083b1091640ca249c4930e5d12ce3f68493a426203a245cee701c20f348424467a02e110e6a490828813036c0638b17011a20a418143cd89d209947f343b3a3a6203a1d8c0e1210a42241d8856b20650ec6844837f1ece40cc1d88ee706a303dc1a843b183420384842846f05b2036c06583b10fda205c24d8439087a111c841907f10f64a5a1d8c2d9246e1fe21bfc0f306a341dc070865521090d0e0bc9016864f0f6c84043039f6205060a0908285d705f464a87cc85b30f44070908507be42041e9810796da41fa070c0fb01ea03e483b8f671dce0384116810681c303e4070824f9dce0f94840415187c64202070c15101c2422c07c82d905d6093a0a0c17502f2405c085814085d71804204424f81f603e412742d9a1060a965049080849f07f44da4151a1021c7c8f380e12116054423987f5210615dc2748fe710d606ee1f9901682a31c7c8e983c718d231241c2907f2106114412740e181f23b9c07a8f670066036c0a8923b00da420423d80e1211203ec83b827301f23b9c02c80f51ece020481980db0e3e06ec315819b202d038681981a101ea3d9c07c8ee708fa03ec83b815100b2038491b923b0ff23b9a0ddc7210e5a1c7c0a8907f01f641dc13980f91dce016407a8f670066020481980db03761784315907d033a3f9c08882a50882420c29c83210f1d0a960468175233d06ee23d908082a3) (ReplayFast.packedGroup 6 0x474c3f68c49210615fc2aa848519ae4a6421c8f6701c6126a01ec05d021a00c602e856502ea00c47b3804b030e40cc80b819b007a41fc05f908501da07043b792371c82024477340bf807a41fc0188f672066061c80b819b00ba05d42b280bf1dce00e407281c10ede48dc078d23b00d902fe0188f670096017400090811a8e00f483f87d5210e00c47b39033030e405c0cd818d009605d402e8001015246842b28e211c4a41dc07581c10ede484c62f908904c2443a01ec0311ece40cc0c3901703360634025817500ba00f405f80e1a3023b9a05fd0810aca388471280e503821dbc91b80bf20b6359448083e320ee421c3c080d0817f09742d8403d80623d9c8198187202e066c041817500ba159484280ed03821dbc3b992370ee2420402f846d151e00f477383df108e3594019829520b6013483b403da10a4204236903300ba15940ba80ed000203c484383db01c100ce21c84550282126a018c05d02ea1594018907f007a3b9c8198033202e042c05f908501fe0fd418e908681ff03743fc813f0e4a422439f8344817f00cc80b8189206600f4773803120fe01747108e25017e421c26c83fb01a211641dc40bf81ba05d42b2800121020f8c3fc87250e7e070461e819f211241f4240855c806740cc01e8ee700660374018907f010e01740ba85650002052438681930ede1db437392370e5a1fe404683d108720f7c19c8580807b40cc05f908500ba00c483f803d000203c484381750aca42041ed846d01c301cc3ec8fe680e7067412680730ed502fe018803fa30241fa01ec0e323024212018c13302ea01742b280010062421c01e8fe7007e1f545bf908521020f442368244807f0e640ba85651dce40cc126876f246e48ec3fc403d8062421c02e81750aca000427490890fb23b9c81981a103821dbc91b803d0ff100c600080e11fce00c407f901700ba15941f787f90e4a1cfc3869032806303847f3839902ea01742b280011c4238940c4903321020f5401f8439088e110484290830fb23b9c0eb87f921121c7c392910f0a72474c39f9169038217e405f8030807f00fc000812f01ff1f6477340e181fe1f4c070908081ff05d402e85650e7e093481940e1870e0f541e583c71892169c23d90830c7e422a02ec00102f20f4402e80e120fe03fc1588175020a10e42298f67007e04bc77387d921023f9c09c808d0e5e1cac8f7882f10d606ec844413980ba041407f84531ece04ce06f9032825f1fe406e8848820b017419e80ff81c241fc0bc83d101fe0004841813302121f647738105025e012c02881391ecd0416070907f000204cc3ec8ee70072420c0bc83d102ea04147b387f901ba110442441058266041484384e92112420c840847300021f6477380e120fe061c81990170a8203942938d7b0b9e26ea082c00102661f64773908302f20f448408105210605e402e908108e6038483f800102661f64773803900b202141e8815302ea061c819901701ca08240eb819b0e3e42243158481036e05ae13680d882a7012c07f911b0267420c070907f02f20f44099804b008a01447b38ee70273416c76d85a1111504ce7f3908301c241fc0bc83d1210231243e787d30e5a44bc4359017026605d40c390331ece00fc06f883e826705e41e8908118921f4c897886b202e03fc6de40e180ba05e41e883fb07fa3b9c84080e11fce04cc841829118923d9c3e9877f225e061c17741339dce420484382a7067904161488f6681c303fc082405da10a0384843836f00b904160298109026501760709087210a05e41e88001206603b402e87d921023f9c23681a5033a09b4039876b261a19541b3884320ed01ce8e991e7078e005491e405da10a40cc02e907f00a605e41e88ee7020a04e40398f66827303b40009191031610e422a908308d6126c3f692371aca097482d41059dce421481981052112017483f817907a205d409f81391ecd04fe07680330ff21c84392872d0e7e0234891870d0872119a09cc1751dce03848439085030e405c0cd8add0e7e054c840410581fe04147f3810900ba05aa082c0e10272151c27c407381fe36f41a1899e80bb0384843908502f20f4400081852112159c237903300ba3f9c3ec8ee71c82075c39481750ee20994413405d834203b4237856700e601742a78521027e405c082886b15321d540ba877104ca126a09fc10b038609940b6849b03621fb42f4907d23de0d1c09f41c382ea061c1228f6680e703b43a887770fde1dcc24d807304990616819839901c205e400081851fce1f642024185a10a0384843856d01da05e41e8824304ca061480b810b03662c640e1816c830b42140c290808487067484280e1210e05d456e876d0e5a2b947b381870486405a039c17504c900267739213246e1fe403680731ece00240fe8edb100219cc14092a281c3421400080e105b106160c2880e81c303841584265800210e4223818b1ecd0386070907f1c821c9439f903301da05d465f8f67030e405c0cd81c10ad60ec484440e1a06609940708fe684cb05e484083ff04ca3b9a0bcd03302f20ac607f813082f300045bf8ee702f241fc0ba83cd210a0ac465f8f6685630d440ba80010096061c80b8083033601e407680011dce016401c8e41179a1c7c39283670e7e0704248862b04da0a5c1589076879b0f3400087d51dce)) (q (ReplayFast.packedGroup 6 0x422980712112023c0ba86351dce01ac0729032811f023c29d800100b63d9c038908908a6421c05d89cd0c6a1dfc8198ee703ae41fa05dc0010a9a000402d8f6700e24224229847f210e103c81980a9086202cc77380e500d502ce1188b58815315a40188fb1070a0e3483f9081099a0f54059408f8002016c7b380712112114c23f908700623ec494c842f20fe42041c29033099a0f54101407188a614e40d98155017600ac0108173046e02a202dd08700623ec4043803b2066037c0be8071002a422404790170a72441c83f84cd00b63f9c6d7856507e5016e29c805b1861023e8198071211200c47d8817d002a421c081819b027206dc011874714d204cc83f876d220e1d641aa40238ede008a038c40f00e200c47d8908701be06840be8569002a0704086876f20fe02369098c5f210101c677380dd00d7421c84180311f623b9c01a806b210a0fd42b3806d0e4a1d3c0458071221241fa045d083090e01fe325908a80e3421c03590850ace3b9c1fa846f00623ec401a806d0e521dc424d8439252e38e420583b880d7421c773800108fe01ac25680311f6200d421c845308a23d9c83f83ef025e05f4819406ba10e00c47d88ee700d6128422884e320fe0fbc2668a2080d7159484380311f623b9c01a807f00d61c7c39291e710261d3c6468fe700e2442c83f40718aca3b9c88385210a8e00c47d88035000242043fa80710a9e422c0d685eb20f901fe0fe8edb009a42047b3810501ce405a03bca0900d9005600a83df002a3b9c0a980311f6201dc0819017210a00ec0978439087a420c1c6815501fd00560a9801500aa00c47d8807702023f9c0819017035e421401d800100f20f441ff9033210e15b43258655211641dc0e382812106023c15640158002416c00a82490496464c83b4015a10a038c0188fb10076022c397921302a601fc0248077002a000403c83d107fe40cc84390810ada315423683c9033e0684339907d0946422203fc07f1dce0f7c40e407780623ec401d908502a6055c843832700ee3b9c3fc872123620494264881d049204bc21c814b00ff09240009193028101de842815302ae421c03f832700623ec401d808d087205b409287430e9201dc3ba81792112159c2834179871a00c47d881551a7a405c29087d7206505b603f8153071a023421c84c903b50236842908102ae421c07180311f6200ec04687350ee2176c819407f82ae421c0a9908500623ec401d8001210610f40b68ee702f20f4403f417980623ec401d908521063924840416d87ea04ba0abd08500623ec401d81571dce05b4841843d07be04ba0b6c09b02a5055e8ce8153a10a41fc840849315c90506773905b20ee086c2384123824600c470e8455071a013c1e0412388aa013c1c68e6f02463a6c0cc4123809e11541c6850f0781026e04d83d107fe0fec8408ee70282421204dc09b210a114409f90328137026c0918ee68137026c840814187663f9c27480ffa11240cc0188fb102fa15ac07f4123800201fa04dc48d21020f6c1bf83de80b740643c74019833a00c47d8810100b605f406f803b010a000470f8e230f9a0bac3a691ef225e159439691b10ede2c5c092812308721104264907f00920ff41dd8831070a422404d8018827f11fc000813f1dce1004255413f827e42040188fb100ce03940a0871f0e4a474c39f815302ea05f47b38bf30efe14e483f923b0811054e23f8001095a15942bb81c1034242220a0c0e500623ec401a847f000201b41e884aa827f42040188fb1202e040c0bb819b02823b9c01a80e502a61dbc3b692370eb201b40ab813f2475054e84081411dce03940188fb1006a405c0cd817708fe00040e0856509520f441fd806d20fe1c7c91b91d323ce008c4358c691fce06dc3fa4141a02e11fc018800108023064254908901ce3d9c021818f014d04ce0188fb102ee040c843814114d204cc7734023800211fc01184b120ed008e0cd80010a9a054c84590810336020c02f847b0045054e140828d20ee04d483e414180623ec40cd8add210a03940d5907f220e420429083e3109504e60cd80311f62040c7f381391dce039462e81ab0eb641fc0ab813f8a42441a09cc0311fce3ec4081918120fe29a45998742826b03ac3c641058aca04148194133a0fe04361c6910708a238e40ed4105810211e402f80311f6200040d080df02fa2a3c0e0826d0ede15348f781af0af23f9a073c0311f6200ec040847900be159408181a702f640cc06f870d18aa2a3c3b6824904da1d640ab85af0a420c3c11f9104817f00c47d8810308f2179c290910720fe024662f915f14d1012e0188fb1036e06cc7f39033202e05dc126403d9c82302c41a4031807a00c402e83c5026100e601c8208807b012c8429081007a421c8c08ee707c6012c84291811dce00c43bf8f6700a61fe438f872523ce1d3c04884c9026a042408582ef1fcd024601e908700ba1594283404ba10200f4843803100020f6c02587ed246e024484180bf1ece1fe416c40bf88aa062a025d081009602fc01e908707b611b4029805d0aca039c77380e9093610e41e040e78002211205fc03104bd024601e908707b63e92025d081007a421c1ed846d006201742b2800100960e3416490831b2e3d9c07180e680971324840803d210e0f6c236848d00ba159428387ff0f96) (q (ReplayFast.packedGroup 6 0x6bc2b2901702ee004a011c00104e209cc83e85eb211500660059083003e41fc0188fb1001e1f3401d8ee700323d9c93980311f620404005908308ea0f440119080807744bc39280b100623ec400f907f0082019c078401f803e46041274035800209b406c8483211609e4190907c803f0384005908300623ec401a80e5054a01b2007c00b2106003c2399080801f003c843801f02a23b9c01d801500b63d9a01dc00f210e007c0a88ee7007e003c843801f00730f54840401f8072422c00f907d033e003c84390890016420c04280311f6200040218ee7006a0394104807f0e421c94138872d0e7e41dc1b5803b009606cc7b3856d202e09648428177035616c483f40438072422c00f907d001e421c844800b210600c47d8800100ca044c021827120ee0dac03d81b320b6405c081817700de460483f85a1071229a415e80718eae1d22037c0311f62422401c908b000201941b581b3202e05dc0db8fe7001e421c842856d00e64202032d0890912003c84380311f62388471280ed01be03ac8428f6720ee009c0d98d3f2302059c82d927320fe46fc2d08065099a28f2021d0890072422c244801f20fa067c00790870016420c04280311f62000490b8a4d0c561f24396876b00763d9c021806f02ea05dc0539017087206cc06c828120ee0da40e2856d00f242141fe9081183641fa037c19f0016420c0428a4d0e5a18ac3b5803b1ece485c3e48a8f026a2b742b29077210a208c1fe808d20fd00ee0cf80311f6205f400a8b93026a06fc124907706ce200a01cc01f20fa067c0059083010a00c47d88279007241fc0378f670076037c00a807101c201fe02c807e80e3003c843807102a23b9a038c3d10072041a037c00f210e01bc0a8807080df007c83e8279033e002c841808500623ec40378ee700b200d4072807fa32a0822037c03920fe007c83e8279001e421c84480011c423894840805f00fe421424085b10efe116c1fe833100de443c254407f833e002c8418085000203b42b68d85151e1dc4019c1750066365a01cc1130016420c042800f210e007c83e819f04f200e477380311f6201fc02d8f6701be110474a8a4c80ff003c843801f20fa01fc06f80eb1ece41dc04687c523a618cc840408d8016420c1c480311f62133402082bd074e168421c804d20b501fe0059083010a067c13c80391dce0e240188fb1099a010490b8d990f921dac1d3843908823d9c021863502ea04d48d09076807301641f780e5232a00e200fd089000206e400f84810949007e84280012112128c03f400fa112007c007808f002a02341ef408fa112007c000848114d902369398f66801f003c844401580623ec40be80148117037c07286491ecd003e840800b210600c40078fb0803f4204005908300623ec41e8800f89d231240468fe68017007c7b3903300623ec40be8015001e41fc020800b027e10e46878ee7247604ba038cee700b70f44939401fa10240cc02d8453210a10e40188fb1001e41fc04790170106066c04d80a9011601c4000826d01b206e483e827904e2422c83b860104b2007c12040a980623ec4819808f202e066c041808b00e2016c22990850872003c83f800125d60644195809b04da03640dc907d04f2422c30090fc81370f4c236838700be03b4020862b242e1f1490983a90b86068a047c08b00e2016c2299085001e41fc1e9846d206603b400580010366036413684e91fce06740da408b80b6114c842800f20fe0f4c236903301da10e4844856b096501c602d8453210a003c83f83d308da40cc076843900623ec4242841f2112022c0d0856b0382126c0ba81770fd2405c4178ebb1fcd016e03890852066003c83f800b00623ec402d84e921023f9c23683d318d2023689887cc80b740cc038908501da003c83f9089034215ac04581c102ea18d47738e4100b61c7a045c05b0ed501c6819813f001501ae290843680b7003c07b907e804719143aa927918d1003e005812301363d9a005c05b1ece01ac021908700623ec400090810016029c21c845308aa4214007907e8017008c8449087210200c47d8800b202e040c02d8f6702ea0244091907e80d7008c844800b202e016c7b39087081e0004773806b210a11fc229908107c601c40ba8e71017d01c60188fb10efe15f483f84cd0606317a011c02300b63d9c22a907f08a6421421c908700623ec40079080804700c47d8807120fe1214005901700b63d9c84380230042010c2178ee70a420fbc4259032804701c483f805b1ece00040538175206600c47d890870016405c0818a690e8e066c0e79085004606dc09c407180b6048c7b3400f81b6306a005c05b1ece000400590890a7206cc0078175163205bc00e802b014a08dc320400f80e24214843805b1ece002c84484850a724a6483f80311f621334020800f1fce40cc2b68624801f002c8448539090a0004088878f194e0b041ab8300801701c4842805b1ece421c20780311f62159c035808d2066068405480ed03821dbc8f78c8d1fce06bc005907f08aa022c00080d9016610c2005c0ed0ace06840e0876f0e8e1dac20780311f620004534800b001a022c0b5800e811b016c7b3840f00e2421403590870ace11bc0ba86350872115483f83e7011e126c04687ec811f01c484280ed206501ae77380e900d501c602d8f67081e) (ReplayFast.packedGroup 6 0x25426c83ad028e491c27b812d091205141b58097017a129c05d8079039a00f205dc61f0d1a18141b58257017502f62aa82c68177129c07e4095809200cc16182c50d1a0e5c0174089884a00bc05e83af178101260238053115a408c15a4047811212dc0628e370092015402384df007a129c1344049811212dc024804f09c1012625b8089018a38dc00b869d1066138401e8049012a187c13586d506f6129c2e240959c6e2bb405d408980660b1416184b70a3e13cc11880950fa213fc06082c5058202242738172812b00cc16182c5002e187c05f802f0a3e2bb434684f30c0a036471b857d01b600f4375809481b700cc16182c5005e036418882b4812b187c06d80790129036e411831e80f349cc3a9807881b30eb426f40cd8c1a00f205fc033058607da05dc0170d3a1c141f440338d3e00cc2878511029900ce35a8033096e1a74697841680671b546a6814313061a7c288869d096e00cc0a1861f0d6a033436a8373063500ae0a186b50056332a019c143058a00a435a80331fe500ae107814300561ad41a68cca816b13ac71540b3813205943584015802a3a3c1128f60802b08ac00a40b1843e3392053c0a7026102a60649290814f18b424f40a58e02077a04dd28d2241024622c84a6811f0a8450a408da0ce087c83d408b896e0d2a043c1f9141d01fe19883e880f701cc5034077873a00f2039c5d9003500e601c8022807b006c2ec8a24807307a400dc9bf0116006c4df8039074626e44db86170046098c01c8ff5023a26fc00d89b70c2e1a5403d84fd138e1b341d186ad00e61b0c4de8741089e021c580403980f613f401189bf00fe263403b85c313821aac03986c3138e1c0401e86cd007226ca03fc9bf00fe022e2ea89c480ff26fc00d89b70c2e008c34a88830b86270403f89b3138e012c4d785d70b7a26d203fc9bf0036170c4e087010d96167203dc077137e006c4db86170d2a271c366873b0f8e1ab42eb8073136a26f422585470a92411c4dd404b8d9a1ce443687bb0e221e8c19f816906da0a8c025403d937a2634380807a803701dc00d89b3004626fc34a869b007a26f437f89c70d9a01fc23489b10676099c4c6864f066501fe4e386cd007a26f437f869b004626fc34a89ab001618643bd85d30e2226bc4d8914f0d5e0bcc28c8ff505a500f600d89b3004626fc4e386cd007a263403f8039807226aa03fc01b007a263403dc9c70d9a26cc4df86950c223d0419d89b1046e270c2c382ba807b26fc30889c70d9a006c4d98023137e1a5439b885b070201ec4d8807f007a0a3c4d7833506be4aac11b89bb0292270c8f6866480ff26cc4d5800b21c101ee36680230676174c147800a8037271c366857d138a008c4df8695003626ac30c86db0f3e48bc7bf89ae80371b342be89c50e02006c4c689bf0d2a0cb422b89bb00f6270c30585870e2201fc91789ae80ff008c4df8695029e1c744d884b50db201844dc407b8afa271419688668037006c22480778afa271200dc023137e270c30580770016006c2e989b080ef26fc03b89bd016a175c4da40778c4226fc4e1860b0d2a15f44e2922f08ae01944d789c71376078c4d840738bae14744da406f8dae0a72036c32b0859017e33f805e80cb1b647b4405f8cee0a0a02dc61504a1016634c841d03ca3a92025c2b71d9e295c3bd914308fa068415f4043896e148a020c6110e3100fe3688e60807b1a6422e403b8d32185439d4039807218640f5829f04aa1a6489482d302fa0aa201cc1eb0c3222e201ac8210fe100ce18682fe80630a846fb402393c617644d6401f8242098a00ccadf158e105455c4015843e3a42005c66d0015004e0a483352555003e67a85d91649002e4e789e303ca26fa000c0012065002619091f88003004c00a8f670012000402c86488003003c009908501da002c8418475034202140008019242d000600080198012004c00a8f672102006493983de8033002c841838b2426004c1ae90848003004c00a8f67003241fc027800f210a15ac07681a100021dbc0e081c502ea0a5c052825920ed00660048013002a3d9c00790850ad6002c841803d0c91002684083d1002600547b3800f210a15ac07681a10016420c000838b003241fc004908706ba1f4c909873f0fda00cc56e40198016420c1c5800f002642142b580ed08ea10ec24d87ed24260d72004c3d1002600547b3800f210a15ac07681a100020ffc004876f0fda00cc0e04013801e0684005908300623ec400f907f0082004c00c802307a21004773908101ca01b491b85ca8047007c83f800b210600c47d880351ece110458b872d0046420201ac019003e420401a863b247500d6009800f0342002c841808b1f4a172a011c0130016420c00784750342021402f808b1499006600f907f00623ec484384cd0032138c01c8a208033002c841801f20fe003c0188fb1099a0e241e882032101004e05880311f62007c83f80410016420c0098ee7210248ec03b40138016420c00f907f0712003c0188fb100260f44200908105a2421a009c0191fce003c2a3800b00623ec40098103202e06bc01a8d610f1d004e00c8fe7004641dc00f907f001e002c84180311f62004c845908100760244843863b1ece110458b8d950c6500ee0188fb102ea05f476e8f668027002c841800f08ea00c47d880271046)))) (q (q (ReplayFast.packedGroup 6 0x13147e780d9126e250c04a894481b303644aa86131312246471786cf0d32210206cc08501b2254c48d86a9067e384206cce2f012a1f7c739892080df010404e80a30d36021449e894f12f2184c03780d9046e0e441ca897505be18a42fa8fcf0f16247c4388ece81b325e4037893d0706020c04282151c661eac3d7878b10ea17d422f8975115e10ac2c982350e0609fc2a3852d10a2247a037c93d010602146ef85430a82131c262854700660b3410a40418106021403786e5008203640b2815f02c6039406e893d12ea25e410a85f523ee38ca06ec15f02c603940b280a301b9039604b809d0826181411a836b083503660208187014605d40418085010203643c780e501d21f7c6f9893712aa03ae494894d052638ca074c0832466039c49d896f1c6624b2073d233100e020c0428e070a62380449a40e5815a000c0418085127a253c4bc8965042a184c01f86971bfa37146d78da681b308dc041808501b225d44bc896501c717d441b87b71b4a013c00740d98146020c042808101b2013c06d896f12c637cc6e18da481b7036c04a896881b7020c0428e07101a1e14717404180de1b7405183f30082036a067c16501b90106020806f07e61b7404e80a3019e08e420d84290826074c1ba40cf80de0fcc05180cf0dba0fcc06fc78f0d361ab47ff84fb103203541fc40cf846a02740ae81611d4200ba020c0a30106037c11b80cf127a25e40208973042a1b3434a8e60819f01bc06f83f30fc2025c04e80cf01c61f841c68e88819f037c1f987e1077a03942cc87db1d5649cc8ed8269019d039603780df07e61f84071c6dd013a0cc434d823504b208c4301802f1dd243cc08b86910d5e1aac35e86bb0d1235f43188d0281bf01bc1f986dd0146036e06f80d901b605740b280e19d4210d206fc69b0106021449e897512f217d441c878b0f5e21c47199145042a247c0b286af05821ed206ec0d901b7020c04280811be61f7c91980db1262250c719898881b702140408df30fbe1de49198613010602542fb8319126903660418085126e25544a985f51aa620e44a687af02ca38cc49440cf819e26d2037c3310d3601fc03780ab0ddd024604883310ff601bc03b40758e663bac0b9406f810a020436c86d7070601d40378d9080eb0e0c53386d70db2028c004824700ea035c2194091812249c41c14091800e22840488076818b020402d409186560242060c081017f016c30a90f48123020444a8887111e22ac3d5838100b501be775806e80ef02ac76a4065934a0e0a003c00701221454052400780ca01dc4c58065114e01dc48b896b010602147038549101620448a787af115624cc05f8987000e248c11b89051eea23aa05fc0851a9501de05288a300ee144444f4077804602140418da510221ebc05284fd099e3814380869b024222ac447887f0b1e01da044ce1b1155019604880890156019203bc51700ee226a044c0a50e021a6c04489350d9a02fc060851112550306485808301023604055832f118102fe30a861311e6115c49440898e021a6c05f80ab065e008c041808111561eac3d687850ece37544648e2f0c1e185404440bf814a02fc288800e817f029405f88ab0f561e147178511115648cc36980831296183c09d84570c2a23fa05fc0a50a22244205ece5d0f5502ee3d891e8812b02140408df31c1e17d2048c91713161b3434c8095120a02ec36d8789012102ee30a8904812b1a644c586cd010a02546e78986812b020c11b89330c1e18444bf409181021c5c4bf4089918e115c45f407986620b3c2db841a80c3008c93d807a80ab028c2cb92ea809f006425b85110d5a0d2c5764043802e01842ce80190b92010a024c1d104d5010e59c850f0032197a019c233005d006625b80330032010c0278c790a1e22b41d680490dae10d403a86b509ee015435a814300f20ba417d404980861a7402788ad0d6a12dc2ba40479fae07da021c04923b612dc027850f248e010c02380190d6a1564019804f18f202244568cdd096e1ea41d68833025200bc021850f0d6a1a740ee86d900f201d445887d88113013c419850f096e136c697802a8087013c00c80330d6a12dc34e80490112353402180d90cf5010e0198049003202246a6804f0d6a12dc34e821903ba010a044c04f0a1e00cc35a84b70dbe137426d8d2f005604a441584f70fb201e2024c04f0a1e31e400c8033096e1a74905848f0286022434286d709ba45e43a280750092460c3ec4089809e143c25b920b0286006434e8d2f0ca501e636b8049071a3312027c047056901260f691a500e9011e5768511096e34bc8118019006600ac02386dd0d0a1b5c364804901461c8a024c4b70d3a40e43a2404795da408c28884b71a5e006401586b50d3a0e3c0ee84d4805700ac09640198032011c45682b4808f006416284b70a22011c94e84e280331ad425b80190a2213dc172881a8033006416182c5005e0eb40198049029900661cc82c505860b0434680330d6a005c25b87b300f2014c1da804f05ae011c2888091032e2e24159857d0ac205c433e868106122ae456780190fb901e600b84b70c4202840628051082101264498b790a8a160a023c4b71a5d00ce0248033058a011c161807909e604b48118043056901e6019868d05860b14023804901120b0430f86b5002e12dc3028231005e) (ReplayFast.packedGroup 6 0x25dc01d403391f624744898033056e1ef446f403b810200ec020890712321a6405f403b8106021449288f100762422020c33f01060214703880916e100ce48e833f12dd00960198aed0012009408f823d008207d464f8045010a0204027830506423e047ad836905563dba027c11d010602140c38a330c5a406c7629015044e0142020c009004a047c11e86031f9e024c019c009002a25dc3508c5b110e002c01a90f6802b0094004811f0d3600cc357835f009e0b9c11e92d303ea015c44180811dae010400a4057823e0cac05940518102234c46a825311c900ce0128009023e026402280510066003c4bc88fd123e1a5c3a5829f02d100ce019890711de23dc3668699017501460b286fb065612e4036831506f2072a019c085010200cc30a805b0f0e1ec46f98955121e1a6461940458012009408f88f5127a011449d8099126e186c4868699128a02747174045927a002402288f4809f0b041958083010a059480f823d0c0606a415c4045921a1b440418085128a00ee01d87b71c0d010613d8a32804b00240208025110d010600488f5124e020c0224025804a01044474045921a36fc0f288da80830cec04183170f5600ce1c080c4804f17dc32d86da804b002448389350106246441688ec801301440138009004a0114182878f008202140408f8f0d5a013c27c84fb0a2e130c0b98ae71eb63e2c2b5803312f101460288085008a0204012802700120c143c780410c42118c5e080571f220a1c32186ab010a02046c8869b009e13e47ff83fb22ca056202bc331004a0214040804500122cfc7c080411f1e363c01386f500ad01460138009004a01140208081010a035c18280d502e600a4123811921c6364434d8ee91f0201442ff8dd080a302140408f8f1f221bd445d404580820024013804501ae0354243836100a201d436a842101bd015e4bc896f01ce04ec4c040458d5a00240138bbd0d3601146fd805121c60fe403a86d5120501460208009004e0094041808501023d4c7aa8f470dea013c04b4045808200240138bbd004a0cc404180810e661b5402b8b3f00a23d4c7aa81951e8e1bd408e804480a30cc41cd8235004a056c0cb802f00a21e7202bc0410012009c34d8393252e206406f80410012009404180811e92020c040804f0d7e139c7568f470b1607c2020c025066201040d981928083009c00480250fce1ab434d808501023644182817321c614dc01486910ac6020404280d709120d9402e88ae8013009c01280410012018c3f3805680c70cc40048063018e03540ae8195046e10dc770838d0aa6015202bc041066e08cc0b08025004e010434d858f00ae4bac31b80531601015e0048451046e3a84061400980c602140408463060a08dc119822f02ba002493381e71f023e448868f8f0dea25242eb8980808300940208331032d01060138025010a020402b8305064208dc0ae8f8100f2020404292050ac63e447c786f5008101e636c8025060a0c840b0822f046608dc19180790a0204ac055881f09e101e6040808500420dc42ad88af040201766b582131ed5015e013805701aa121411b80e080af08dc2194027804a0cc401381650325009e0278026808b24d4016c0891231009e02280250662316c03c815f02c6009c03f805c804f188419884271772015c2318287004e08d411d826b005a0efa03fc07f010625ec498843f13cd01fe0428dea80f3020c0408305084e1f6c59f8f551e8e017437a86f10c52020c498871b1285017604289811b922622022c0250662064c042804f01ba01e402280250102057c6fd8f8100ba3d6a03cc083129e25e410a800f0c261b34719869715b1017606e805d12f20cec10a405d866203741b48163009e009434d8085010201147bb8f6f04b636d435e805c808b0fcc02280ce80bb12fc19881970dae0214040853d1ede0774609827b1d32091c04280811eb608c427f8235097e187c36b805d1f0a1e6c2b784f11eca03ec7c583eb00f222bc37c91db1f2216ac7b54079815a021404085a70b261a4416582d501a63ddc1718f6a80bb0044006800301720214040805308260d8c2d38f87079e1f4c93c912f0e5204f47a184e91f1a0f8c1044045874a3584012815f1bf608d430187d10d4a358436b83750856058c01784bf01921a6c03f815f00a201140298079059603ec06d85a71ffe02041be82f100ba3a4c7bc8f731ec608741f580b681b702048ed80db06fa3df402e8e931ef23d5c7b1821d0ad6238a06dd0010d820be205dc0bb1c5d02763c28c32812f24d44b789631b4a20443d7806f9156246201fc92711562432019c083010a24f44b28215001e374c71940258146020c0428025008200cc037893d129e259410a86131c6600fc3d6865d1b9901be0418085010203a43ef8df301d624da020c083010a25e44b789551c5e013c3ef8dc712c500ce01280a3010602140198965046e038c4ba4033846e021406d894d1aa6254a012c04100de039404b809d0146020c042803301ba03b407890292042097412c82851bf62d2c29f80d5059e0092078c083010a125c4aa89291c661eac3d7878b10ea17d46f08953115e0de43d040ed814603b424b8955067624a2076c083010a40a412c87db203a193481640e58fc2477a06ec083126e249c30980d98c1e2432019c237072217c41ca85470066)) (q (ReplayFast.packedGroup 6 0x6403190b700e202547804071a4e60c4c05a406386b64964066401796da49640314015814201cc05c8d011792005416e8017046e33f4304862924d205fa00bcbc91a021b345b5926900b10056050800918b62f2400a82a11a021b3494287bb0f721efc3e090ef0f8e02ec67e86d501de3efc3038b6b002e3b5400781bd00e2020205dc63d0cb2399a040c0810dfa191c2b940719a021b340388cd918b60d4a05cc073164d02de020926881631ae400440a58dbe07b47279273230203e42cb40478162011a050c0a10112006a050d2310011022e04a80971e2d00ae0158eff009f00ac05090ba808b000402281fd04ee00aa01ec5a90b5a3c1c000828b0c8500ae04f803d1e0100a6753809f1fa500660048aed0d5a14440458073016e0024811802b0252014c28880a5003212dc027855f03aa104c155829b040200a40059068809f1ad440d86c30dba013a05bcaed0011015602a833104661e640fb40b5873e11da059c6b500a100f61ee803c815b0f6401e40ab87c600f2050c3f70079027e1f2803c813b0f8401e40998bbe00f204bc3d7007902561f8803c8127126401e409187aa00f2044c5e50079021629081728077109c01d407f82ca00ea02acc7900a900ae029802a80ef0b1403b40718a8e01c2009c11b00263d0202bc5d70079011e74e82251f5500b602b8046805300b401440518db20b040284005888e0012038c54905da00ea02ec6d500ba01c2031ce35007501561a4862106521b6411987a500fe4bac03180fb00a901fe1d7807e810705843c140818d9a0db44298b150f71012605180170c420124135809f251a18da03fc3b70b8d01e670480b480ef382408a40759c120bd2038ce09098101be70486e080db382410b40699c12356a032ce091e31018e70480d080bb382473e405b9c120e3a02bce09224d01467048690809f382435a88990d21012e35786c4808b089477f40438b9a00f201dc03b003501061d0803c807f3824234403b8bb22922019c00f1bb6008a016c6270e0d00a62e88d2c804f0d6c73640038d320b8400140258662078200acca10bb22c3a008d09f0ce20bda001c0030095003636380098afa29842ec89c4800f042c18e40038afa001c44a80090006221a004c883001a0024011400d83ca008a004c699053e0204034866b0181000e001800901060214040801112de233c00689631b4a20443b48024801b22dc006801112f21bfc00480650085004600688a70022005c45b86ff0d360fa2008c8b70dfe000c4bb8083010a004441b87b7002a009c30488e8804f000c0428dc912cd004645b86ff0006021400885f5002b020c04289691b4a14bc4af85471bad004604288070bea04ec4bd400d801221fc45d8083010a00340c08761100e381c3b4800312ee00544b3400d800e2252001c0031232009c00188b7000e251400686ff12f206040de87670f7e4b54476400d8006003449a8329000e25140138083005225e40c081bd00221d8c4b1914f0fee07fc2d18980805300340018935065222dc004806500ed009e0018009119d00460558dba801b000c00488cf000622dc006801112f2394c08e802c8023000c041808112c600443d68767004b375448c4011800601ba006c003001a06043b0923300dd00360038944800722dc34d8009000e000c008800d046e109c25f85e323be38543f18e57022e151c014801d1272154434b88af128218bc35386110dd900360088007001a1b3449b8e2f0c261e1401240118106003400881810ec248cc719876900061b3400a8237125d005634a83328023002443f400d8006187c45b869b0012001c0418081001a231449e86ff1bb2249c48688ab0f5a1d9c6ea89391fd6394a006c003046e22dc00685dd042900360418e330f4e1eec19d88b70bba4a14471400380060024042800d0022233405e80148023020c042801103021d943b0878b246617d471989308023001c04189271286182406c400d8006004400640158012001c04188c11c662312008c0850bea20e43d78011000e00fa008c0850bea20e43d780831c6601ea006c8b70bba25d2001c8b70012019419480150066009c001807712e9000e3668009010a17d441c88370f161da43d8889b0006232c2ec88bc80071824008800d0006020c0428081089a39546f883c31b92060c24a83ab00e2049a013c6cd0076182404a8027118d00ee46689530302367c7174027810a06043b287690f16009a019c015000e250c49b8007116e02542ee893c802b1b340038085002a250c30485f50f1600961e1890c802b12fc19480150cc6196445b800900ca188476a86cd010a3ac40124015802a151c45b800900ca0ca43108ed500120214020826f0be9005645b800900ca0ca43108ed51e3a14f4019803b002a01064668975037a06043b087690ece43bc41287bf0dee15ec2b9403b8012019419488b70c423b5436686590cc6009431481ee804b0024466897503021da401240338012019419488b70c423b5404280330de60b6c4668975037a3f8c0c040338a7a3c7400a88b2804b1b6c308897a802b108c45b800900ca0ca43108ed5010a18242fa8e110ef20cd429980150d9a316c42d4015814218842a98fdd076e14ac3854009916e001c0488025008a002400a897911fa247c011833f056e1ef447140158012011400a80250066) (q (ReplayFast.packedGroup 6 0x298c012823700f5001e00280190002188400180a3004639b408e809b1d7e030c19b808300f5001600c8c5b0d420014003807314c5001e36686db00164832002c073139d000600d80450032006c04c80010ae2000c62d8023000a1764531400580321b3415080ef10b600c42ec8335100e01ec51e808900fe02ec52940038032003401180090242000c0988c5b0036001c2ec89cf14c6018c04786cd000a03047d0903f0112033c4ab86510462127401740098012006a001c00d004615c4008800f00ba264400189a8801f00642b88c5b0046003c00f4011803215c40068c5b0046027400d80070012048400f8ebf016a01ec2ec80bb14c6018c52989cf0d9a004a007c121001e132c00886cd0976435c3fb89f709a627ca008c9fb14c604dc51b400f802219a433591fe801b006404340098bb22682000c08d0001001600a81310012000406780d300a6035400d8023001a15c400f85d901ae12c4518802901e60012004c001002a04c406a8da10012006c011800d0ae209d400f8039016a02e42e78a5c801b02ac01f807b00c202443cb834114c5002609881f300163eb2003c0230492020400d8007053204c40298da100b1001e040801b0046016c3668058800302c400c801b000217640074001802e001c0f6800100120034010801d019a014c027854b00321f9200ec01d0056013c253802d041a0bc4019868b0b26009c2ca4033803a01e4068402d803a027401b85c08057123401640218012005c000801d013a2de417e400981a200ac00480b70002007400381ed002e0084241809d01a20fb425784a70422164c07a806f0c3a01dc5808193063a021401d84648013007437380088057001c06880b70055008600e809d01a20b0445285b500f1005e06880b70002007401084a7015208440348017041a0334013868b055e008406680a9042201a41f682370069009e00e80b300ca164c27a806b023d005e000802101520844034801d002e02cc2c985ba8043001c0154017803a03442728622800f001c00b927301a2467468792590042013a00bc01d01a201b40238008800f034405b8006801f04c402a400781a2001c3ea801700ae0152003c04f003204c40498023001e00cc02080268003000406880b7003a010c77f800900561b9c04b84a7007a3bf476680d908b62c0400381928087034405b92730032007400486e700e2034405b80190262010c02440018002034405b80670055000600d80af01a202dc00e80a904220334000805f00a201f2000c0af00ce034405b8019003a027427280750002086c1108b07009501f603391db0435014600e809d00fa0314028806880fb007414491c30c450126102804880ab030431c404981b23e8a013c0c11f45007606880b700390086189854a803b0084058801d01a20124029808b004e4baa024c021009e02c400e802d806a01242a540218162008404a801d091a129c0668211014a00d431080a306920cdc2788055097a00b2035c6210a09011e31680471601013600d80458bb2018a010c0d1016e006c05880210d120112025d09d015a426a010c62d003a008458080be8043034405b9258803b0064026401781a201b4939925900fa46748c28d0f002e031c065801d0042013c69b8b430096118418585a500de01aa01ac1f3001600d4831408b8a96013a026c0b100990106020861104c501360268081a4d217647fa404d82623e8c05e85d90181012e0498714805f00bc0148207005e00a492c808b1e22027c86a402f805e006a023c6e7014d00be00c8029009e00bc67680d50212012a017c02f0052011c04d80811dbd012e05b8cca805f00a4017884501920064676915d021e084c08480b7241500be014804700320134678804b23b23b7c098800b0662013c17382e30cea00bc203404b84fa4574109404581420112004c04b00110366050859e811f028404740d78142076201ac0a100690356050884c81a7028440f40d190360022067c0a1256903360508276818b0be400440c381421e72060c0a10be502fe96d8008817b028477240bb8a3a002205cc589001102de28b800881571bfc004409d8d5e002204cc6ad00110256355800880db146c004406981420d82031c0a114290176050899480b7028450e405381420aaa026d1d91dbe08a477b40478052019c0578047003601340508009009e213404d80690a360ddc206404d8102089482f40478012013405780670052013c04a827d008e01b4109837722ba146c20640478052013404a8063041a011c00486e70d961a1c09840478052013404a8063009e02bc033800905ce0b8c023802f8012028413e81fb05560834357805306ee016c017805d251a07241ac8c9d0821025600d822b23b2419a026c22d0035011e28b840c805300240508029009e006c04a8fb9109a14747d3834f256a207c15585d90be62c0473688050a4a01340234095844608b41148fb51d4e082c7d740299fa600a404e80971fb646747e540918012147404c408d81420c1a043c015133501fe16083250292434403f4081843e08ac1148eed18260232031c0a1060e013e00486c7009e431403190ba80e31ff45804063815602447808b6d216d013e00486b90142410400c80631f82013c0438071016e42da038c0190142006c0118b070be607a4837404f80e246740278f0080e3) (ReplayFast.packedGroup 0 0x13400180010046001400389570c22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h56 h64 h76 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3727,Z7268,(R u1 Z3 1)⟩,⟨Z928,(R (R Z4816 u12 12) u76 76),Z928,Z928⟩,⟨Z1862,Z5429,Z1862,Z1862⟩,⟨(R u85 Z2761 85),(R Z6332 u80 80),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4947 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5570,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4237,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5101 u84 84) u127 127),Z1392,Z1392⟩,⟨Z2254,(R (R Z5778 u114 114) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z6843 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4691 u114 114) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u80 80),(R Z5301 u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6048,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3527,Z7003,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,Z7365,(R u65 Z23 65)⟩,⟨Z976,(R (R Z4839 u12 12) u76 76),Z976,Z976⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨(R u126 Z2818 126),(R Z6410 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R (R Z4018 u12 12) u76 76),(R Z7705 u99 99),Z292⟩,⟨(R u56 Z1200 56),Z4980,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2067,(R Z5611 u114 114),Z2067,Z2067⟩,⟨(R u57 Z3019 57),(R Z6738 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,Z4355,Z459,Z459⟩,⟨(R u85 Z1487 85),(R (R Z5147 u84 84) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2295,(R Z5839 u114 114),Z2295,Z2295⟩,⟨Z3352,Z6877,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5334 u90 90) u114 114),Z1726,Z1726⟩,⟨(R u52 Z2576 52),Z6127,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3574,(R Z7071 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R (R Z7448 u28 28) u80 80),(R u1 Z44 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z4864 u12 12) u76 76),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1931,(R Z5497 u114 114),Z1931,Z1931⟩,⟨(R (R Z2875 u120 120) u127 127),Z6524,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4067,(R (R Z7753 u28 28) u99 99),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z5019,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5646 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3116,Z6771,Z3116,Z3116⟩⟩,⟨⟨(R Z519 u43 43),(R Z4447 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1564,(R Z5183 u84 84),Z1564,Z1564⟩,⟨(R Z2345 u110 110),Z5910,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,(R Z6907 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1763 u114 114),(R Z5371 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2665 u99 99),(R Z6206 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3619,(R Z7132 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,Z7498,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1112 85),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1972 u110 110),(R Z5520 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2938 57),Z6600,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5053 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u110 110),(R Z5732 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3199 126),Z6802,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z631,Z4582,Z631,Z631⟩,⟨(R Z1603 u127 127),Z5256,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2440 107),Z5996,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3451,Z6946,Z3451,Z3451⟩⟩,⟨⟨Z864,(R (R (R Z4792 u12 12) u76 76) u90 90),Z864,Z864⟩,⟨(R u52 Z1826 52),(R (R Z5402 u90 90) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6271,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3674,Z7184,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7283,(R u1 Z7 1)⟩,⟨Z942,(R (R Z4822 u12 12) u76 76),Z942,Z942⟩,⟨(R (R Z1868 u99 99) u116 116),Z5433,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6360,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z267,(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7594 u28 28),Z267⟩,⟨(R u71 Z1172 71),Z4953,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5580 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6714,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4255 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5114 u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5817 u114 114),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3318,(R Z6849 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z684,(R Z4719 u127 127),Z684,Z684⟩,⟨(R u1 Z1666 1),(R Z5312 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6068,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3534,(R Z7017 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7383,(R u65 Z31 65)⟩,⟨(R u52 Z983 52),(R (R Z4847 u12 12) u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1911,(R Z5467 u114 114),Z1911,Z1911⟩,⟨(R u56 Z2827 56),Z6420,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z7715 u99 99),(R Z296 u69 69)⟩,⟨(R Z1229 u84 84),Z4987,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2078,(R Z5626 u114 114),Z2078,Z2078⟩,⟨(R u57 Z3031 57),Z6744,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,Z4379,Z473,Z473⟩,⟨(R u126 Z1535 126),(R Z5155 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2313,Z5848,Z2313,Z2313⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5341 u90 90),Z1735,Z1735⟩,⟨(R u52 Z2619 52),Z6146,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3593,(R Z7078 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R Z7456 u80 80),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z4877 u12 12) u76 76) u114 114),Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z5504,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2882 56),(R Z6538 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4095,(R Z7769 u99 99),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z5035 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R Z3121 u116 116),(R Z6779 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z599,(R Z4511 u127 127),Z599,Z599⟩,⟨Z1574,(R (R Z5189 u84 84) u127 127),Z1574,Z1574⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3420,Z6924,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5376 u90 90) u114 114),Z1788,Z1788⟩,⟨(R u52 Z2670 52),Z6224,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3635,(R Z7145 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z7521,Z160⟩,⟨Z1118,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1118,Z1118⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z6620,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4175 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R (R Z5067 u84 84) u114 114),Z1373,Z1373⟩,⟨(R u107 Z2222 107),(R (R Z5742 u114 114) u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3204 126),Z6810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,Z4635,Z644,Z644⟩,⟨Z1614,(R Z5267 u127 127),Z1614,Z1614⟩,⟨Z2461,Z6008,Z2461,Z2461⟩,⟨Z3458,(R Z6964 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z879,(R (R (R Z4797 u12 12) u76 76) u90 90),Z879,Z879⟩,⟨(R u52 Z1830 52),(R Z5410 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2719,Z6284,Z2719,Z2719⟩,⟨Z3689,(R Z7220 u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7302 u80 80),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z4830 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6374 u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z271,(R (R Z3997 u12 12) u76 76),(R Z7614 u99 99),Z271⟩,⟨Z1184,Z4964,Z1184,Z1184⟩,⟨(R u56 Z2038 56),(R Z5592 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2964 121),Z6718,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4275 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z5119 u84 84),Z1459,Z1459⟩,⟨(R u107 Z2271 107),(R Z5826 u114 114),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,Z6858,Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4736 u12 12) u76 76),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5321 u90 90) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,Z6080,Z2530,Z2530⟩,⟨Z3548,Z7026,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R (R Z7404 u80 80) u99 99),Z35⟩,⟨(R u85 Z1053 85),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1920 u69 69),(R Z5482 u114 114),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u56 Z2831 56),Z6436,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4034 u12 12) u76 76),(R Z7735 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4995,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5632 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6753,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4407,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z5170 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2320 u46 46),(R (R Z5856 u114 114) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,(R Z5350 u90 90),Z1749,Z1749⟩,⟨Z2631,Z6166,Z2631,Z2631⟩,⟨Z3609,(R Z7097 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R (R Z7469 u80 80) u99 99),(R u65 Z69 65)⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨Z1951,Z5510,Z1951,Z1951⟩,⟨(R u56 (R u52 Z2890 52) 56),(R Z6560 u28 28),(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4122 u84 84),Z7788,(R u71 Z329 71)⟩,⟨(R Z1312 u28 28),(R Z5041 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2159 u46 46),(R Z5696 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6786 u80 80) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z612,(R Z4531 u114 114),Z612,Z612⟩,⟨Z1580,(R Z5206 u90 90),Z1580,Z1580⟩,⟨(R Z2426 u43 43),Z5968,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3427,Z6928,Z3427,Z3427⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z4780 u12 12) u76 76),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1818,(R (R Z5391 u90 90) u114 114),Z1818,Z1818⟩,⟨(R u52 Z2675 52),Z6244,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3645,(R Z7152 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3884,(R Z7548 u99 99),(R Z165 u12 12)⟩,⟨(R u7 Z1137 7),(R Z4914 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5544,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6640 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4195,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R (R Z5080 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5766,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3229,Z6815,Z3229,Z3229⟩⟩,⟨⟨(R Z650 u69 69),(R Z4650 u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5276 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6028,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,(R Z6992 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4801 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),Z5418,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2740,(R Z6300 u80 80),Z2740,Z2740⟩,⟨Z3696,(R Z7248 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7346 u99 99),(R u1 Z18 1)⟩,⟨Z969,(R (R Z4834 u12 12) u76 76),Z969,Z969⟩,⟨Z1893,Z5450,Z1893,Z1893⟩,⟨(R u62 Z2790 62),Z6392,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z288,(R (R Z4006 u12 12) u76 76),(R Z7688 u28 28),Z288⟩,⟨Z1193,Z4975,Z1193,Z1193⟩,⟨(R u56 Z2047 56),Z5603,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6725,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4311 u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5133 u84 84),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2280,(R Z5831 u127 127),Z2280,Z2280⟩,⟨Z3333,(R Z6865 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R Z4740 u12 12) u76 76),Z705,Z705⟩,⟨Z1712,(R Z5327 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6108,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R Z7058 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R (R Z7437 u80 80) u99 99),(R u1 Z39 1)⟩,⟨(R u85 Z1060 85),(R (R Z4860 u12 12) u76 76),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1924,(R Z5487 u127 127),Z1924,Z1924⟩,⟨Z2864,Z6504,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7747 u28 28),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),Z5010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5639 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6759,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4431,Z493,Z493⟩,⟨Z1555,(R (R Z5178 u84 84) u114 114),Z1555,Z1555⟩,⟨Z2336,(R Z5871 u127 127),Z2336,Z2336⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u114 114),(R Z5361 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6180,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3614,Z7123,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,Z7490,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1105 85),(R (R Z4887 u12 12) u76 76),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1962,(R Z5515 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2933 57),Z6580,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4138 u84 84),Z7812,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1358,Z5047,Z1358,Z1358⟩,⟨Z2177,(R Z5711 u114 114),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6795,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z625,Z4562,Z625,Z625⟩,⟨Z1591,Z5220,Z1591,Z1591⟩,⟨Z2431,Z5980,Z2431,Z2431⟩,⟨Z3443,(R (R Z6939 u80 80) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5397 u90 90) u114 114),Z1822,Z1822⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6264,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3903 u84 84),(R Z7581 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z4938 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5559,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,(R (R Z5086 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5772,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R Z3233 u64 64),Z6835,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z654,(R Z4671 u127 127),Z654,Z654⟩,⟨Z1643,(R Z5292 u114 114),Z1643,Z1643⟩,⟨Z2486,Z6032,Z2486,Z2486⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4809 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u52 Z1838 52),Z5424,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2748,(R (R Z6322 u80 80) u99 99),Z2748,Z2748⟩,⟨Z3712,(R Z7253 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7273 u99 99),(R u1 Z4 1)⟩,⟨Z938,(R (R Z4818 u12 12) u76 76),Z938,Z938⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5430 u127 127),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u85 Z2764 85),(R Z6340 u80 80),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z4950 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2013 71),(R Z5571 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6700,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5102 u84 84),Z1393,Z1393⟩,⟨Z2256,Z5784,Z2256,Z2256⟩,⟨(R u126 Z3306 126),(R Z6844 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1658 u80 80),(R (R Z5302 u114 114) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6052,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3530,(R Z7009 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7370 u99 99),(R u65 Z25 65)⟩,⟨(R u52 Z977 52),(R (R Z4842 u12 12) u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1902,(R Z5463 u127 127),Z1902,Z1902⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6411 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z293,(R (R Z4019 u12 12) u76 76),Z7708,Z293⟩,⟨(R u56 Z1202 56),Z4981,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2069,Z5615,Z2069,Z2069⟩,⟨(R u57 Z3020 57),Z6740,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4363,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u85 Z1490 85),(R Z5149 u84 84),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2306,(R Z5841 u114 114),Z2306,Z2306⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4746 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5338 u90 90),Z1729,Z1729⟩,⟨Z2579,Z6134,Z2579,Z2579⟩,⟨Z3575,(R (R Z7072 u28 28) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R (R Z7449 u28 28) u80 80),(R u65 Z62 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z4866 u12 12) u76 76),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1934,(R (R Z5498 u114 114) u127 127),Z1934,Z1934⟩,⟨(R (R Z2876 u120 120) u127 127),Z6532,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4069,(R Z7755 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5020 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5648,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u116 116),(R Z6772 u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4455,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,(R Z5185 u84 84),Z1566,Z1566⟩,⟨(R Z2346 u110 110),(R Z5926 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,Z6911,Z3412,Z3412⟩⟩,⟨⟨Z782,(R (R (R Z4764 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨(R Z1764 u114 114),(R (R Z5372 u90 90) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6208 u99 99),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3620,(R Z7134 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7512 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),Z1114,Z1114⟩,⟨(R Z1974 u110 110),Z5524,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2939 57),(R Z6602 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4163 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R Z5056 u127 127),Z1369,Z1369⟩,⟨(R Z2188 u110 110),Z5736,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3200 126),Z6803,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z632,(R Z4587 u127 127),Z632,Z632⟩,⟨(R Z1604 u127 127),Z5261,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z5998,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R Z6949 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z869,(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),Z869,Z869⟩,⟨Z1827,(R (R Z5404 u90 90) u114 114),Z1827,Z1827⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6272,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3675,(R (R Z7192 u28 28) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7287,(R u1 Z9 1)⟩,⟨Z943,(R (R Z4824 u12 12) u76 76),Z943,Z943⟩,⟨(R (R Z1869 u99 99) u116 116),Z5435,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u62 Z2777 62),(R Z6362 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R (R Z3990 u12 12) u76 76),(R Z7596 u28 28),Z268⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2024 u99 99),Z5582,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2961 121),Z6715,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4259 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5115 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5819,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩,⟨⟨Z686,(R Z4731 u127 127),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5313 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R Z6074 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7384,(R u65 Z32 65)⟩,⟨(R u52 Z986 52),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1914,Z5469,Z1914,Z1914⟩,⟨(R u56 Z2828 56),(R Z6424 u99 99),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4027 u12 12) u76 76) u114 114),Z7723,(R Z297 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4989,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z5627,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4383,Z484,Z484⟩,⟨(R u126 Z1536 126),(R (R Z5156 u84 84) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2316 u46 46),(R Z5852 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5342 u90 90),Z1736,Z1736⟩,⟨(R u52 Z2620 52),Z6150,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3594,Z7082,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7457 u80 80),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z4878 u12 12) u76 76),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R Z5505 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u52 Z2884 52) 56),(R (R Z6544 u28 28) u99 99),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4099 u114 114),(R Z7777 u99 99),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R Z5036 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2138,Z5685,Z2138,Z2138⟩,⟨Z3124,(R Z6780 u80 80),Z3124,Z3124⟩⟩,⟨⟨Z603,Z4515,Z603,Z603⟩,⟨Z1577,(R (R Z5192 u84 84) u127 127),Z1577,Z1577⟩,⟨Z2415,Z5958,Z2415,Z2415⟩,⟨Z3422,(R Z6925 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4771 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1789 u43 43),(R Z5378 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6232,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3641,Z7147,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3881,(R Z7522 u28 28),(R Z162 u12 12)⟩,⟨Z1128,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z5538,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z6628,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4183 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2225 107),Z5748,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3206 126),(R Z6811 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4643,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5271 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6012,Z2463,Z2463⟩,⟨Z3469,Z6965,Z3469,Z3469⟩⟩,⟨⟨Z882,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z882,Z882⟩,⟨Z1831,(R Z5413 u90 90),Z1831,Z1831⟩,⟨Z2722,Z6292,Z2722,Z2722⟩,⟨Z3690,Z7223,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R Z7303 u80 80),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z4831 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z5439,Z1876,Z1876⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6376 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z284,(R (R Z3998 u12 12) u76 76),(R Z7615 u99 99),Z284⟩,⟨Z1187,(R Z4965 u127 127),Z1187,Z1187⟩,⟨Z2041,(R Z5597 u127 127),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5121 u84 84) u114 114),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u107 Z2273 107),(R (R Z5827 u114 114) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4737 u12 12) u76 76),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5323 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6084,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z7031,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R (R Z7413 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u85 Z1054 85),(R (R Z4855 u12 12) u76 76),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1921 u69 69),Z5483,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2836,Z6440,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4035 u12 12) u76 76),(R Z7736 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5000,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6754 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4415,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1547 u90 90),(R (R Z5171 u84 84) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2321,(R Z5858 u114 114),Z2321,Z2321⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,(R (R Z5351 u90 90) u127 127),Z1751,Z1751⟩,⟨Z2632,Z6172,Z2632,Z2632⟩,⟨Z3610,(R Z7100 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7470 u80 80) u99 99),(R u65 Z70 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R (R Z4883 u12 12) u76 76) u114 114),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z1954,Z5511,Z1954,Z1954⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z6568 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),Z7791,(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5043 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z5700,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6788 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z615,Z4539,Z615,Z615⟩,⟨Z1581,(R (R Z5207 u90 90) u127 127),Z1581,Z1581⟩,⟨(R Z2427 u43 43),(R Z5972 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3428,Z6929,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4782 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5393 u90 90),Z1819,Z1819⟩,⟨(R u52 Z2676 52),Z6252,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3647,(R Z7153 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3885,Z7561,(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),(R Z4919 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5545 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z6644 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5081 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5767 u127 127),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3230,(R Z6829 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R Z651 u69 69),(R Z4651 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1633,(R Z5286 u114 114),Z1633,Z1633⟩,⟨(R (R Z2478 u46 46) u64 64),Z6029,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3475,(R Z6993 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4802 u12 12) u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u52 Z1835 52),Z5419,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2741 u21 21),(R Z6308 u80 80),(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3707,(R Z7249 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7347,(R u65 Z19 65)⟩,⟨Z971,(R (R Z4836 u12 12) u76 76),Z971,Z971⟩,⟨Z1894,Z5452,Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6400,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R (R Z4007 u12 12) u76 76),(R Z7689 u28 28),Z289⟩,⟨(R u56 Z1195 56),Z4977,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2052,Z5604,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6727,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,Z4327,Z436,Z436⟩,⟨(R u85 Z1475 85),(R Z5136 u84 84),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2282,Z5833,Z2282,Z2282⟩,⟨Z3335,(R Z6866 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4741 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1713,(R Z5328 u90 90),Z1713,Z1713⟩,⟨(R u121 Z2551 121),(R Z6112 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,(R Z7061 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7444 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R u85 Z1064 85),(R (R Z4861 u12 12) u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1925,(R Z5488 u114 114),Z1925,Z1925⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6508 u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7749 u28 28) u99 99),(R u7 Z312 7)⟩,⟨(R u57 Z1244 57),Z5013,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z5641 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3103,Z6760,Z3103,Z3103⟩⟩,⟨⟨(R Z514 u12 12),Z4439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1557,(R (R Z5179 u84 84) u114 114),Z1557,Z1557⟩,⟨Z2339,Z5878,Z2339,Z2339⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨Z761,(R (R (R Z4760 u12 12) u76 76) u84 84),Z761,Z761⟩,⟨Z1760,(R (R Z5362 u90 90) u127 127),Z1760,Z1760⟩,⟨(R (R Z2662 u99 99) u116 116),Z6184,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3615,(R Z7128 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1106 85),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u57 Z2935 57),Z6584,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,(R Z4139 u84 84),(R Z7823 u99 99),Z334⟩,⟨Z1359,Z5049,Z1359,Z1359⟩,⟨(R Z2183 u110 110),Z5715,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6796 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z626,Z4563,Z626,Z626⟩,⟨Z1600,(R Z5241 u114 114),Z1600,Z1600⟩,⟨(R u107 Z2432 107),Z5988,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,(R Z6940 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R Z5398 u90 90),Z1823,Z1823⟩,⟨(R u52 Z2680 52),(R Z6266 u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3663,Z7163,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3947,Z7583,(R (R Z191 u76 76) u84 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z4942 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1996 7),Z5561,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1389,Z1389⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5773 u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R Z3234 u64 64),(R Z6839 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,(R Z4679 u114 114),Z657,Z657⟩,⟨Z1650,Z5294,Z1650,Z1650⟩,⟨Z2488,Z6036,Z2488,Z2488⟩,⟨Z3503,(R Z6997 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1855,(R Z5425 u114 114),Z1855,Z1855⟩,⟨(R u85 Z2749 85),(R (R Z6324 u80 80) u99 99),(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨Z3713,(R Z7254 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7274 u99 99),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4819 u12 12) u76 76),Z940,Z940⟩,⟨(R Z1866 u99 99),Z5431,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2766,(R Z6348 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3982 u12 12) u76 76),(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z4951 u90 90) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2018 71),(R (R Z5576 u114 114) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z5108 u84 84),Z1427,Z1427⟩,⟨Z2259,(R Z5785 u127 127),Z2259,Z2259⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6845 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4707 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨(R (R Z2506 u80 80) u110 110),Z6060,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3531,Z7010,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7378 u99 99),(R u65 Z26 65)⟩,⟨(R u52 Z980 52),(R (R (R Z4843 u12 12) u76 76) u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1903,Z5465,Z1903,Z1903⟩,⟨Z2825,(R Z6412 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4022 u12 12) u76 76),(R Z7713 u99 99),(R Z294 u69 69)⟩,⟨Z1203,Z4983,Z1203,Z1203⟩,⟨Z2071,(R Z5616 u127 127),Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z6741 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4367 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1496,(R Z5150 u84 84),Z1496,Z1496⟩,⟨Z2308,(R (R Z5842 u114 114) u127 127),Z2308,Z2308⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4747 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R Z5339 u90 90) u127 127),Z1732,Z1732⟩,⟨Z2585,Z6136,Z2585,Z2585⟩,⟨Z3589,(R (R Z7075 u80 80) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R (R Z7450 u28 28) u80 80),(R u65 Z63 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1936,Z5499,Z1936,Z1936⟩,⟨(R Z2877 u127 127),(R Z6533 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R Z7759 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5031,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5649 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),Z6773,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4467 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1568,(R (R Z5186 u84 84) u127 127),Z1568,Z1568⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨Z3413,(R Z6922 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1771,(R Z5374 u90 90),Z1771,Z1771⟩,⟨(R u52 Z2668 52),Z6209,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3632,(R Z7136 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7515 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z4894 u12 12) u76 76),Z1115,Z1115⟩,⟨(R Z1975 u110 110),(R Z5531 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2940 57),(R Z6604 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4167 u84 84) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R Z5065 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2219 107),(R Z5739 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3201 126),Z6807,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z635,Z4623,Z635,Z635⟩,⟨(R Z1605 u127 127),Z5264,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,(R Z6002 u99 99),Z2454,Z2454⟩,⟨Z3455,Z6953,Z3455,Z3455⟩⟩,⟨⟨Z875,(R (R (R Z4794 u12 12) u76 76) u90 90),Z875,Z875⟩,⟨(R u52 Z1828 52),(R (R Z5406 u90 90) u114 114),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6276,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨Z3677,(R (R Z7195 u80 80) u99 99),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7297 u28 28) u80 80),(R u1 Z12 1)⟩,⟨Z958,(R (R (R Z4825 u12 12) u76 76) u127 127),Z958,Z958⟩,⟨(R Z1870 u116 116),Z5436,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 Z2780 62),(R Z6364 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R (R Z3994 u12 12) u76 76),(R Z7605 u99 99),Z269⟩,⟨(R u71 Z1175 71),(R Z4960 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5583 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z6716 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5116 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2269 107),(R Z5822 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z6856 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z695,(R (R (R Z4733 u12 12) u76 76) u84 84),Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5314 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6076 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7023,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z7391,(R u65 Z33 65)⟩,⟨(R u52 Z989 52),(R (R Z4849 u12 12) u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1918,Z5471,Z1918,Z1918⟩,⟨(R u56 Z2829 56),Z6428,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4030 u12 12) u76 76),Z7727,(R u7 Z302 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4990 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z5630,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6749 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4391,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5167 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2318 u46 46),(R Z5853 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5345 u90 90),Z1740,Z1740⟩,⟨(R u52 Z2623 52),Z6158,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3595,Z7084,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7458 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z1097 u21 21) u30 30),(R (R Z4879 u12 12) u76 76),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R Z1949 u46 46),(R Z5508 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z6548 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4107,(R Z7778 u99 99),(R u71 Z327 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5037,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2151,(R Z5686 u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z606,Z4523,Z606,Z606⟩,⟨Z1578,(R (R Z5202 u90 90) u114 114),Z1578,Z1578⟩,⟨Z2417,Z5962,Z2417,Z2417⟩,⟨Z3424,Z6926,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4777 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1790 u43 43),(R Z5380 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z6236 u80 80),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3882,(R Z7523 u28 28),(R Z163 u12 12)⟩,⟨Z1129,(R Z4910 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z6632 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4187 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R (R Z5072 u84 84) u127 127),Z1376,Z1376⟩,⟨(R u107 Z2228 107),(R Z5752 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),Z6813,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4646 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5273,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6014,Z2472,Z2472⟩,⟨Z3470,(R Z6985 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z885,(R (R Z4799 u12 12) u76 76),Z885,Z885⟩,⟨(R u52 Z1832 52),(R (R Z5414 u90 90) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2725,(R Z6294 u80 80),Z2725,Z2725⟩,⟨Z3691,(R Z7241 u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,Z7314,(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4832 u12 12) u76 76) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6380,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z286,(R (R Z3999 u12 12) u76 76),Z7623,Z286⟩,⟨(R u56 Z1189 56),Z4966,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2042 56),Z5601,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6723,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4291 u90 90) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5126 u84 84) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2274 107),Z5828,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4738 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5325 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7043 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R (R Z7416 u80 80) u99 99),(R u1 Z37 1)⟩,⟨(R u85 Z1056 85),(R (R Z4857 u12 12) u76 76),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1922 u69 69),Z5484,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2839,Z6448,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4042 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),(R u7 Z308 7)⟩,⟨Z1235,Z5005,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6756,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4419 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,(R (R Z5172 u84 84) u114 114),Z1553,Z1553⟩,⟨Z2332,(R (R Z5859 u114 114) u127 127),Z2332,Z2332⟩,⟨Z3380,(R Z6894 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R (R Z5357 u90 90) u114 114),Z1753,Z1753⟩,⟨Z2652,(R Z6176 u80 80),Z2652,Z2652⟩,⟨Z3611,Z7102,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R Z7479 u80 80),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R (R Z4884 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,Z5513,Z1957,Z1957⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6572,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4127 u84 84) u90 90),(R Z7798 u99 99),(R u71 Z331 71)⟩,⟨Z1341,(R Z5045 u114 114),Z1341,Z1341⟩,⟨(R Z2162 u46 46),Z5703,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z620,(R Z4551 u127 127),Z620,Z620⟩,⟨Z1582,(R Z5216 u114 114),Z1582,Z1582⟩,⟨(R u107 Z2428 107),Z5974,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3430,Z6931,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5395 u90 90),Z1820,Z1820⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6256 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3649,(R Z7154 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3886,Z7565,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z4920 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5549,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z6652 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4203,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1385,Z1385⟩,⟨(R u107 Z2238 107),(R Z5768 u114 114),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,(R Z6832 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z652,Z4659,Z652,Z652⟩,⟨Z1637,Z5288,Z1637,Z1637⟩,⟨(R (R Z2480 u46 46) u64 64),Z6030,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3488,(R (R Z6994 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4806 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1836,Z5421,Z1836,Z1836⟩,⟨(R Z2743 u21 21),(R (R Z6312 u28 28) u80 80),(R Z2743 u21 21),(R Z2743 u21 21)⟩,⟨Z3708,(R (R Z7250 u28 28) u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7348,(R u65 Z21 65)⟩,⟨Z973,(R (R (R Z4837 u12 12) u76 76) u127 127),Z973,Z973⟩,⟨Z1897,(R Z5453 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6408,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,(R (R Z4010 u12 12) u76 76),(R (R Z7690 u28 28) u99 99),Z290⟩,⟨Z1196,(R Z4978 u127 127),Z1196,Z1196⟩,⟨Z2057,Z5606,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6734,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4339,Z440,Z440⟩,⟨Z1476,(R Z5140 u84 84),Z1476,Z1476⟩,⟨Z2285,(R Z5834 u127 127),Z2285,Z2285⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4743 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5330 u90 90),Z1723,Z1723⟩,⟨(R Z2556 u114 114),Z6114,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3569,Z7063,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R (R Z7445 u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R u85 Z1067 85),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1928,Z5490,Z1928,Z1928⟩,⟨(R (R Z2873 u120 120) u127 127),Z6512,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4051 u84 84),(R (R Z7750 u28 28) u99 99),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R (R Z5642 u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3104,(R Z6764 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4443,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1558,(R (R Z5181 u84 84) u114 114),Z1558,Z1558⟩,⟨(R Z2342 u110 110),(R Z5894 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨Z774,(R (R (R Z4761 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R Z1761 u114 114),(R Z5363 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6192,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3616,(R (R Z7130 u28 28) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R Z7494 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1108 85),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1966,Z5517,Z1966,Z1966⟩,⟨(R u57 Z2936 57),Z6588,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4147 u84 84),Z7837,(R u7 Z335 7)⟩,⟨Z1360,(R Z5050 u127 127),Z1360,Z1360⟩,⟨(R Z2185 u110 110),(R Z5726 u114 114),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3195 126),(R Z6799 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z628,(R Z4567 u114 114),Z628,Z628⟩,⟨(R Z1601 u127 127),Z5245,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2434 107),(R Z5990 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R Z6941 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u52 Z1824 52),(R Z5399 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2681 52),(R Z6268 u99 99),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3670,(R Z7178 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3974 u12 12) u76 76),(R Z7588 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z4944 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5565 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4227,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1390,(R Z5088 u84 84),Z1390,Z1390⟩,⟨Z2242,(R Z5775 u114 114),Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z6840 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z663,(R Z4686 u114 114),Z663,Z663⟩,⟨(R Z1653 u80 80),(R Z5297 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2497,Z6040,Z2497,Z2497⟩,⟨Z3505,(R Z6998 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z919,(R (R Z4813 u12 12) u76 76),Z919,Z919⟩,⟨Z1857,Z5426,Z1857,Z1857⟩,⟨(R u85 Z2755 85),(R Z6325 u80 80),(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3715,(R Z7258 u99 99),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7275 u99 99),(R u1 Z6 1)⟩,⟨Z941,(R (R (R Z4820 u12 12) u76 76) u114 114),Z941,Z941⟩,⟨(R (R Z1867 u99 99) u116 116),Z5432,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2772,Z6352,Z2772,Z2772⟩⟩,⟨⟨Z247,(R (R Z3983 u12 12) u76 76),(R Z7593 u28 28),Z247⟩,⟨(R u85 (R u71 Z1171 71) 85),Z4952,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2019 71),Z5577,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4251 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5110 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5788 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5309 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,(R Z7016 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3769,(R Z7379 u99 99),(R u65 Z27 65)⟩,⟨Z982,(R (R Z4845 u12 12) u76 76),Z982,Z982⟩,⟨Z1905,Z5466,Z1905,Z1905⟩,⟨(R u56 Z2826 56),Z6416,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4023 u12 12) u76 76),(R Z7714 u99 99),(R Z295 u69 69)⟩,⟨Z1222,(R Z4985 u114 114),Z1222,Z1222⟩,⟨(R Z2077 u120 120),Z5625,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3029 57),Z6743,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4371,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5151 u84 84) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3357,(R Z6886 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4749 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z5340 u90 90),Z1734,Z1734⟩,⟨Z2613,Z6145,Z2613,Z2613⟩,⟨Z3591,(R Z7077 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R (R Z7454 u80 80) u99 99),(R u65 Z64 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z4876 u12 12) u76 76),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1937,(R Z5502 u127 127),Z1937,Z1937⟩,⟨(R u56 Z2881 56),(R Z6535 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4079,(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5652 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,Z6775,Z3120,Z3120⟩⟩,⟨⟨(R Z540 u76 76),Z4506,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1571,(R Z5188 u84 84),Z1571,Z1571⟩,⟨Z2401,Z5942,Z2401,Z2401⟩,⟨Z3415,Z6923,Z3415,Z3415⟩⟩,⟨⟨Z811,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z811,Z811⟩,⟨(R Z1787 u43 43),(R Z5375 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2669 52),Z6212,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3633,(R Z7138 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7517,Z141⟩,⟨Z1116,(R (R Z4899 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1976 u110 110),(R Z5536 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2941 57),Z6616,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4171 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5066 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2221 107),(R Z5741 u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),(R Z6808 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z641,(R Z4627 u114 114),Z641,Z641⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨Z2459,(R Z6004 u99 99),Z2459,Z2459⟩,⟨Z3456,(R Z6961 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z877,(R (R (R Z4795 u12 12) u76 76) u90 90),Z877,Z877⟩,⟨Z1829,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1829,Z1829⟩,⟨(R u52 Z2686 52),Z6277,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3679,(R Z7217 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R (R Z7300 u80 80) u99 99),(R u1 Z13 1)⟩,⟨Z961,(R (R Z4828 u12 12) u76 76),Z961,Z961⟩,⟨Z1871,(R Z5437 u114 114),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6368,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R (R Z3995 u12 12) u76 76),(R Z7613 u99 99),Z270⟩,⟨Z1182,Z4961,Z1182,Z1182⟩,⟨(R u56 Z2036 56),(R Z5586 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2963 121),Z6717,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4271 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5117 u84 84),Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R Z5824 u114 114),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z4735 u12 12) u76 76) u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5319 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z6079,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R Z7398 u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1051 85),(R (R Z4852 u12 12) u76 76),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1919 u69 69),(R Z5472 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2830 56),Z6432,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4031 u12 12) u76 76),(R (R Z7734 u28 28) u99 99),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),Z4994,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R Z5631 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3048 121),Z6750,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4399 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1542 126),(R Z5168 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2319 u46 46),(R Z5855 u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R Z5346 u90 90) u114 114),Z1743,Z1743⟩,⟨Z2626,Z6160,Z2626,Z2626⟩,⟨Z3596,Z7090,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R (R Z7461 u80 80) u99 99),(R u65 Z68 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z4881 u12 12) u76 76),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z1950 u46 46),Z5509,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2888 56),(R Z6552 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4119 u127 127),Z7787,(R u71 Z328 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5040,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),Z5691,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6785 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,Z4527,Z609,Z609⟩,⟨Z1579,(R Z5204 u90 90),Z1579,Z1579⟩,⟨(R Z2423 u43 43),Z5964,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,Z6927,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R (R Z5381 u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6240,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3644,Z7149,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z3883,(R Z7526 u28 28),Z164⟩,⟨(R u7 Z1135 7),(R Z4911 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5541 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6636 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4191 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R (R Z5074 u84 84) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2234 107),(R Z5762 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6814,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4647 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5275,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩,⟨⟨Z887,(R (R Z4800 u12 12) u76 76),Z887,Z887⟩,⟨Z1833,(R (R Z5417 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2731,(R Z6296 u80 80),Z2731,Z2731⟩,⟨Z3692,Z7244,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R Z4833 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1885,(R Z5442 u127 127),Z1885,Z1885⟩,⟨(R u62 Z2789 62),Z6384,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z287,(R (R Z4002 u12 12) u76 76),Z7627,Z287⟩,⟨(R u56 Z1191 56),(R Z4973 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2044 56),(R Z5602 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6724 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4307 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R Z5132 u84 84) u114 114),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R u107 Z2276 107),Z5830,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3331,(R Z6864 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4739 u12 12) u76 76),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1706 u99 99),(R (R Z5326 u90 90) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7046 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R Z7419 u80 80),(R u1 Z38 1)⟩,⟨(R u85 Z1058 85),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1923 u69 69),Z5486,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2863,Z6500,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4043 u12 12) u76 76),(R Z7743 u28 28),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R Z5006 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5638 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,(R Z6757 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4427,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1554,(R Z5174 u84 84),Z1554,Z1554⟩,⟨Z2334,(R (R Z5862 u114 114) u127 127),Z2334,Z2334⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5359 u90 90),Z1756,Z1756⟩,⟨Z2657,Z6178,Z2657,Z2657⟩,⟨Z3613,(R Z7121 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7483 u80 80),Z88⟩,⟨(R u85 Z1103 85),(R (R Z4885 u12 12) u76 76),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1960,Z5514,Z1960,Z1960⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6576 u99 99),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),Z7808,(R u71 Z332 71)⟩,⟨Z1353,(R (R Z5046 u114 114) u127 127),Z1353,Z1353⟩,⟨Z2171,(R Z5707 u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6793,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z621,Z4559,Z621,Z621⟩,⟨Z1590,Z5218,Z1590,Z1590⟩,⟨Z2429,Z5976,Z2429,Z2429⟩,⟨Z3441,(R (R Z6936 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u52 Z1821 52),(R (R Z5396 u90 90) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6260,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3651,(R Z7155 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3895 u12 12) u76 76),(R Z7578 u28 28),(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),(R Z4937 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z5550 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R (R Z5084 u84 84) u90 90),Z1386,Z1386⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5769,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R Z3232 u64 64),Z6834,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨Z1639,Z5290,Z1639,Z1639⟩,⟨Z2485,Z6031,Z2485,Z2485⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4807 u12 12) u76 76) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u52 Z1837 52),Z5423,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2744 u21 21),(R Z6316 u80 80),(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3710,(R Z7252 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7356 u28 28),(R u65 Z22 65)⟩,⟨(R u52 Z974 52),(R (R Z4838 u12 12) u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1899,(R Z5458 u114 114),Z1899,Z1899⟩,⟨(R u126 Z2807 126),(R Z6409 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z291,(R (R Z4011 u12 12) u76 76),(R Z7698 u99 99),Z291⟩,⟨(R u56 Z1197 56),Z4979,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2058,(R Z5607 u127 127),Z2058,Z2058⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨Z450,Z4343,Z450,Z450⟩,⟨(R u85 Z1481 85),(R Z5146 u84 84),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2294 u76 76),(R Z5837 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3351,Z6874,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4744 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5333 u90 90),Z1724,Z1724⟩,⟨(R u52 Z2561 52),Z6120,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3570,Z7064,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z42 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z4863 u12 12) u76 76),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1930,(R Z5495 u114 114),Z1930,Z1930⟩,⟨(R Z2874 u120 120),Z6516,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4055,(R (R Z7751 u28 28) u99 99),(R u7 Z315 7)⟩,⟨(R u57 Z1253 57),(R Z5015 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5643,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3107,(R Z6769 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4446 u114 114),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1560,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1560,Z1560⟩,⟨(R Z2344 u110 110),Z5902,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1762 u114 114),(R (R Z5367 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6200,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3618,(R Z7131 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,Z7496,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1110 85),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z1971 u110 110),Z5519,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2937 57),Z6592,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4159 u84 84),Z7843,(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5052,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2186,Z5730,Z2186,Z2186⟩,⟨(R u126 Z3197 126),Z6801,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z629,Z4575,Z629,Z629⟩,⟨(R Z1602 u127 127),Z5254,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2438 107),(R Z5992 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3449,(R Z6942 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1825,(R Z5401 u90 90),Z1825,Z1825⟩,⟨(R u52 Z2682 52),Z6269,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3671,(R Z7181 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3975 u12 12) u76 76),(R Z7589 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z5566 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4231 u114 114),Z387,Z387⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨Z2253,(R Z5777 u114 114),Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4687 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1656 u80 80),(R Z5299 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6044 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3506,(R Z7002 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z922,(R (R Z4814 u12 12) u76 76),Z922,Z922⟩,⟨Z1859,Z5427,Z1859,Z1859⟩,⟨(R u85 Z2758 85),(R Z6328 u80 80),(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3725,(R Z7265 u99 99),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
