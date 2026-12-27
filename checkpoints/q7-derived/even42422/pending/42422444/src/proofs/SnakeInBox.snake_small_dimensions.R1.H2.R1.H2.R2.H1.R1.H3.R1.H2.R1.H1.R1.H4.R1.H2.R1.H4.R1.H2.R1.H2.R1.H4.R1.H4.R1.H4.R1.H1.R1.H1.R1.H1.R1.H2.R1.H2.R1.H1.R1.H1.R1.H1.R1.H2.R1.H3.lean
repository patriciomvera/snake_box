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
private def s27860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214919222) (lf 57349) (lf 57349)) (node (lf 10920940892388331913224) (lf 109957874253864) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 747672307484590088) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 8560199067492894195748) (lf 1007699) (lf 1007699))) (node (node (lf 109960357789828) (lf 1116992772206690358) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 100062269456436) (lf 12282388627) (lf 12282388627)) (node (lf 122060287918230) (lf 666609712812425228) (lf 122060287918230) (lf 122060287918230)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 13690830888) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 954865384040333370) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 936830091722489876) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522871)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1117015860944076896) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 7969930271034297679894) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 123152013983784) (lf 11879686309) (lf 11879686309)) (node (lf 6510223437) (lf 7674584199774221926408) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 1071957877524906022) (lf 958517) (lf 958517))) (node (node (lf 918828892453732493) (lf 981896874993221643) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015777091763) (lf 1053958868151468084) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 6051225687487578062860) (lf 16711950553) (lf 16711950553)) (lf 3195157)) (node (node (lf 116558232961156) (lf 126455380754476) (lf 116558232961156) (lf 116558232961156)) (node (lf 6644359235) (lf 105561572802624) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 6494001592850987663380) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 6644097059) (lf 15436071014) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035209) (lf 666609718516678668) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772442827) (lf 936833390257684506) (lf 15772442827) (lf 15772442827)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 1433767) (lf 94566456131628) (lf 1433767) (lf 1433767)) (node (lf 5704933395) (lf 7969786148149640167432) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988264583272) (lf 936845484885590064) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 1117021358502264884) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 936825693675978764) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 85232590831888008332066826) (lf 1032244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115941660810297348) (lf 9150566957436944203852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 882786895523250196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)) (node (node (lf 55528894341157) (lf 900805695837372444) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053955576194228418) (lf 7453115184498247565320) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449927759) (lf 909818389160312864) (lf 7449927759) (lf 7449927759)) (lf 3424633))) (node (node (node (lf 188423) (lf 94564711235595) (lf 188423) (lf 188423)) (node (lf 4362477585) (lf 8634058105779951190060) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486509076) (lf 7969876220142187741192) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529118) (lf 972888582535184458) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 102265050841116) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244535) (lf 981884781036519478) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 8191264172823892541452) (lf 69825498701915) (lf 69825498701915)) (lf 3522857)) (node (node (lf 1279039888305635340) (lf 112163608428616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027736546106338197510) (lf 116556689080404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 82468069965846) (lf 7047274597) (lf 7047274597)) (lf 3277145)) (node (node (lf 819750800901554310) (lf 981879282806915112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432139) (lf 8559955857719852957704) (lf 14027432139) (lf 14027432139)) (node (lf 7449747505) (lf 127550328717344) (lf 7449747505) (lf 7449747505)) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 12885426187) (lf 548869) (lf 548869)) (node (lf 15772115117) (lf 1117004865827602472) (lf 15772115117) (lf 15772115117)) (node (lf 7449862223) (lf 882780298318970888) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 8781695104366632828964) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 954865381221548043) (lf 221195) (lf 221195)) (node (lf 1387172460461703188) (lf 1008908577555300404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 828743704692031500) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 999917870841004102) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 819240) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 1008908579568877626) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101272273) (lf 6125057704176870785044) (lf 15101272273) (lf 15101272273)) (lf 3522875)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 1053965466563592288) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638249672) (lf 101165404782618) (lf 15638249672) (lf 15638249672)) (lf 3391845))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 96768634421388) (lf 128649974808616) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085573325) (lf 6494001586253917896712) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 936839987327451174) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 981901273039798283) (lf 385035) (lf 385035)) (node (lf 105015777091735) (lf 1053962166686400564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 7231817308207136849932) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 12214255668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 9150539933640156676168) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 747678906701889556) (lf 59930162274341) (lf 59930162274341)) (lf 3211591)) (node (node (lf 15235063971) (lf 774704900767809564) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249731208) (lf 792723702625468452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 855774093314916384) (lf 7315742797) (lf 7315742797)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 123154362794024) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 837764095402262572) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 101164197134344) (lf 1794259) (lf 1794259)) (node (lf 136905775325369) (lf 909834889216999492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927837191354318982) (lf 128649974808587) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 136352328261814) (lf 7822257256844736544822) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794261) (lf 882806691430170636) (lf 1794261) (lf 1794261)) (lf 3178785)) (node (node (lf 120409073868947) (lf 12214632502) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 1117004865827799116) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726957799) (lf 8191237155624174780436) (lf 135805726957799) (lf 135805726957799)) (lf 3211601)) (node (node (lf 94569074278532) (lf 954848891365916700) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 5682263782215928414216) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 107764488110112) (lf 61030076833839) (lf 61030076833839)) (lf 3539321))) (node (node (node (lf 1237127) (lf 102258474123275) (lf 1237127) (lf 1237127)) (node (lf 864788446912544912) (lf 8634085127377715462188) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368581) (lf 936823494653034504) (lf 14564368581) (lf 14564368581)) (node (lf 3187075) (lf 1071971072872398928) (lf 3187075) (lf 3187075))) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705591) (lf 1008906380545622070) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 6051225691885624573972) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522861)) (node (node (lf 10537361549) (lf 136352864600136) (lf 10537361549) (lf 10537361549)) (node (lf 57729259987013) (lf 1053958869493825620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 792716002487304214) (lf 7047274569) (lf 7047274569)) (lf 3440987)) (node (node (lf 8486322024707295297670) (lf 94566456066088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 675614715594063880) (lf 13758980237) (lf 13758980237)) (node (lf 1657385143260479536) (lf 828753601907441700) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 1105931)))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 548875) (lf 548875)) (node (lf 128655344124066) (lf 116554944118824) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972619) (lf 972852292208558088) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 102263037575179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 109957874253876) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 7453151215494289850380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 8781695128555888640080) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 1032232) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953567408) (lf 918839883811356736) (lf 12953567408) (lf 12953567408)) (node (lf 7181475939) (lf 7231862348601457147924) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (node (lf 119311039013061) (lf 126452293746788) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 6125057707475405668378) (lf 1925227) (lf 1925227)) (lf 3539301))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 1117021358502264872) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 7453232278088559411208) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 8191291208715307974694) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 1117009264881107028) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 1053965465221333044) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 8191048000041778364428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326231)) (node (node (lf 100615985488019) (lf 13690830900) (lf 100615985488019) (lf 100615985488019)) (node (lf 42336097181763) (lf 9150620998433449492552) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076771388835266596) (lf 7231916391796985692180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663)) (node (node (lf 1466531) (lf 774704901304713244) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 936839990213214246) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 936838887815544864) (lf 892973) (lf 892973)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 8633995055385167888428) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 999900281473581064) (lf 1744981) (lf 1744981)) (node (lf 136905708208312) (lf 1044942878038360132) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3288473613) (lf 1117021358502264843) (lf 3288473613) (lf 3288473613)) (node (lf 1414197357364863002) (lf 864791190724673590) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 1843405) (lf 1044936278015803404) (lf 1843405) (lf 1843405)) (lf 3326241)) (node (node (lf 981886983818403986) (lf 116560715481146) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 954873085387358340) (lf 1053954471447314508) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 999880487445512212) (lf 135805726941351) (lf 135805726941351)) (lf 3375445)) (node (node (lf 56628540153895) (lf 1035913683048103964) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 6493920521460625080328) (lf 59928551710733) (lf 59928551710733)) (node (lf 1076488969238724782) (lf 118759604551712) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 6711312395) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105564995944592) (lf 1053936877919043628) (lf 105564995944592) (lf 105564995944592)) (node (lf 972894631594852500) (lf 7969903241739952013320) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 8560226103384309628990) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405495) (lf 1035927978309894198) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 693635711173345300) (lf 15101321375) (lf 15101321375)) (lf 3375413)) (node (node (lf 2214846491) (lf 13691027532) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1053962166686482522) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032805) (lf 972878684648833046) (lf 8121032805) (lf 8121032805)) (lf 3162463)) (node (node (lf 26940786663433) (lf 136347495333928) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 693629111553441800) (lf 13758931085) (lf 13758931085)) (node (lf 974965) (lf 828759099465662500) (lf 974965) (lf 974965)) (lf 10469212167)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265060642852) (lf 1035947767908483112) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 5436465225) (lf 6493992579054663139336) (lf 5436465225) (lf 5436465225)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112711552966797) (lf 105559827677195) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 112158642372660) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 8559955859918876213260) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 117108525670533) (lf 112161729380396) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 981890278594658368) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 7969732111551181389844) (lf 6913024035) (lf 6913024035)) (lf 3506497)) (node (node (lf 87046201075363972919820304) (lf 16643981412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502109321) (lf 1117019159881777254) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355992209000642732106) (lf 882806692369694746) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 1053928081825431563) (lf 4630585349) (lf 4630585349)) (node (lf 1450159) (lf 981879282806980652) (lf 1450159) (lf 1450159)) (node (lf 1008921229322158224) (lf 8781397851398063046664) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 972878686393663536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 119853479051275) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 128649974808628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569883) (lf 101164465258508) (lf 14698569883) (lf 14698569883)) (lf 3277083)) (node (node (lf 819742003734659206) (lf 819252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 101165002440724) (lf 61029942616103) (lf 61029942616103)) (lf 3195211)) (node (node (lf 55528894275619) (lf 837755296490618908) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 6124949611188743929864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 792724797103849504) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 954857685714108460) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063486623812) (lf 7969849198544423469064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 122058139484230) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 10469310492) (lf 5435957257) (lf 5435957257)) (node (lf 12819325083) (lf 8265096208204882935862) (lf 12819325083) (lf 12819325083)) (node (lf 1679517) (lf 972854491232124940) (lf 1679517) (lf 1679517)) (lf 3309863)) (node (node (lf 18143888236557) (lf 12885721152) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027628456416746422278) (lf 9150593983432754987092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108013067185963174) (lf 8191291198819703324692) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3490133)) (node (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 666607516339306504) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976913) (lf 936856480001851424) (lf 7449976913) (lf 7449976913)) (lf 3506557))) (node (node (node (lf 9740205152083120300038) (lf 136347495333899) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 9150638997438796218412) (lf 3959873587) (lf 3959873587)) (node (lf 14967054487) (lf 8560262102494514708488) (lf 14967054487) (lf 14967054487)) (node (lf 3547567) (lf 1044942872669372484) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 12214255656) (lf 10134659219) (lf 10134659219)) (node (lf 7084410014100092207262) (lf 7822284280641524072506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018337) (lf 792714901499150356) (lf 53332690018337) (lf 53332690018337)) (lf 3506485)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1053962168028708954) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738601) (lf 7969876227838769135638) (lf 66527500738601) (lf 66527500738601)) (lf 3318163)) (node (node (lf 57727649128485) (lf 1008908577555300392) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 828747002958528520) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1044936279626416164) (lf 974947) (lf 974947)) (lf 1105960))))) (node (node (node (node (node (lf 90117) (lf 12483354682) (lf 90117) (lf 90117)) (node (lf 15772016813) (lf 1035937872303685672) (lf 15772016813) (lf 15772016813)) (node (lf 7449731147) (lf 792708304429383688) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 7969930278730879074340) (lf 1007667) (lf 1007667))) (node (node (lf 109960827576454) (lf 1116992771199516683) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550824099) (lf 1053942375476805684) (lf 12550824099) (lf 12550824099)) (node (lf 135254427451542) (lf 6051198665889813790732) (lf 135254427451542) (lf 135254427451542)) (node (lf 3260681) (lf 972891874627551302) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 14227767336) (lf 12013723795) (lf 12013723795)) (node (lf 35738356162593) (lf 981886980059775034) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 972858889278324756) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359035)) (node (node (lf 6375858207) (lf 14228111444) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 123153758847072) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 8560226081394077073430) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 1053965465221333032) (lf 11879686285) (lf 11879686285)) (node (lf 6510223433) (lf 7969732104954111623176) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 882796791127900198) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 1008918473160097803) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 1117009263874179124) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 6125012663782550487052) (lf 16711885001) (lf 16711885001)) (lf 3227925)) (node (node (lf 954848892909928580) (lf 128654404042796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 1053947874377547840) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3227973)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906121) (lf 666609718919331852) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857656139978) (lf 747687700647411744) (lf 130857656139978) (lf 130857656139978)) (lf 3506539))) (node (node (node (lf 4630683653) (lf 102258474024971) (lf 4630683653) (lf 4630683653)) (node (lf 1564847) (lf 819749696892747820) (lf 1564847) (lf 1564847)) (node (lf 1745107) (lf 8560081958509419560968) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 8560226095687728234544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 1053965465221333003) (lf 1433759) (lf 1433759)) (node (lf 12886417590) (lf 128651317035060) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 8560027917512914272268) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)) (node (node (lf 85232590957989897410068490) (lf 112162400469046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 1008918473428697164) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214755541699262988326) (lf 7453367392674450538516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457357)) (node (node (lf 55528894275589) (lf 9150503880653881835548) (lf 55528894275589) (lf 55528894275589)) (node (lf 1053962173398221003) (lf 7674476113383164837896) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449927727) (lf 936839987327189024) (lf 7449927727) (lf 7449927727)) (lf 3449251))) (node (node (node (lf 319495) (lf 1053936877918584839) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 9150566939844758159404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 8191237149027105013768) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529086) (lf 972891881070067792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 9150566945342316298294) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932669026382) (lf 8781559983183671934988) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3391789)) (node (node (lf 1279038238836817932) (lf 116561655005256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 8560027923010472411158) (lf 57731273498697) (lf 57731273498697)) (lf 3342681)) (node (node (lf 1035923583015338118) (lf 1008900880973791272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8781316786604770230280) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315726417) (lf 972891874627551264) (lf 7315726417) (lf 7315726417)) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 13422878792) (lf 155655) (lf 155655)) (node (lf 15772115119) (lf 112158642372648) (lf 15772115119) (lf 15772115119)) (node (lf 14027448523) (lf 74771488571400) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 828759099599880230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 981886979388424203) (lf 614411) (lf 614411)) (node (lf 11363716796102272647188) (lf 102263037575220) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 7010429357724455305228) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 1044953867785797702) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 15435874344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 1035930175722520634) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 6493992585651732906004) (lf 123709958062288) (lf 123709958062288)) (lf 3244351)) (node (node (lf 12819095703) (lf 14630764634) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1117015861346893920) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093896) (lf 882790193923620890) (lf 136355080093896) (lf 136355080093896)) (lf 3424613))) (node (node (node (lf 1597587) (lf 1106046) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 136347495727144) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 828753600028393480) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 972868784883286054) (lf 8523800679) (lf 8523800679))) (node (node (lf 385031) (lf 1008922873824018516) (lf 385031) (lf 385031)) (node (lf 101717107859607) (lf 1117012562409111604) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 693631313126834188) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 12482723892) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235375299) (lf 9150593976835685220424) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 7674593213570546450452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975)) (node (node (lf 1368227) (lf 85765396955164) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 101166210785318) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742765) (lf 882795691481792544) (lf 7315742765) (lf 7315742765)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 123151745089547) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 864785693166534700) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 909828288926007304) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 936856486981271620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187857) (lf 136347495727115) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 837769592960401462) (lf 16644571321) (lf 16644571321)) (node (lf 1794253) (lf 101164465569804) (lf 1794253) (lf 1794253)) (lf 3211553)) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 954875284611965122) (lf 112158642569292) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777063) (lf 8560172037099036901396) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 11074289796) (lf 981870487385358364) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921925) (lf 666607513789169672) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 12348604448) (lf 131407411994831) (lf 131407411994831)) (lf 3187075))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 1368199) (lf 1368199)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564368533) (lf 972852292208869384) (lf 14564368533) (lf 14564368533)) (node (lf 3195139) (lf 1071984267011932264) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 10469802012) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672815) (lf 1035927976699265078) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357382577569822) (lf 6125012668180596998164) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244337)) (node (node (lf 10537312397) (lf 13422805064) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 1117009264277127252) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 882806692101259286) (lf 7047274537) (lf 7047274537)) (lf 3473755)) (node (node (lf 26940786663461) (lf 123151745187880) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432133) (lf 7674521149379438624776) (lf 14027432133) (lf 14027432133)) (node (lf 1657385143260282928) (lf 7674593222366639472676) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 9060024331)))) (node (node (node (node (lf 286739) (lf 14227767307) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1053958868151468072) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1044909887320227848) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 918839882200645643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 30239992635415) (lf 954875276826345524) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054346960968) (lf 7674512144379207122956) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3162383)) (node (node (lf 10182836931262867980292) (lf 11543150636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115624272048) (lf 918839885556187200) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806339) (lf 738671707447132180) (lf 6778806339) (lf 6778806339)) (lf 3375425)) (node (node (lf 53330676293661) (lf 15033417824) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035269) (lf 1117021358502264932) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076801099) (lf 6493992588950267789338) (lf 61030076801099) (lf 61030076801099)) (lf 3359079))) (node (node (node (lf 872488965) (lf 837755296490422283) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 128651317035048) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 7674593206973476683784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 8560226090190170095654) (lf 2040055) (lf 2040055))) (node (node (lf 81605370723245044590002182) (lf 1117009263874179083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1117015860944044084) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 8781343810401557757964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162395)) (node (node (lf 10671546515) (lf 14227767348) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 1035937873914544200) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 7674638249566820237332) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457353)) (node (node (lf 1859747) (lf 774704904525938716) (lf 1859747) (lf 1859747)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 972867685371379744) (lf 7315693645) (lf 7315693645)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 9150503889449974857772) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 1044936277747367944) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 111063023042630) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 128651317035019) (lf 5435957261) (lf 5435957261)) (node (lf 1414197357163462682) (lf 900819989488533558) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1843357) (lf 7453340366678639755276) (lf 1843357) (lf 1843357)) (lf 3162407)) (node (node (lf 981886983952621714) (lf 12483067962) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 954875284410613892) (lf 981901273710936148) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365787996386) (lf 1044916484390305812) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3391829)) (node (node (lf 30239724199971) (lf 1116978477548732444) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928820162629) (lf 828743704423596040) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344681134) (lf 127555697704992) (lf 131407344681134) (lf 131407344681134)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 128649974415367) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 1116987273641754668) (lf 1466419) (lf 1466419)) (node (lf 14967054547) (lf 7969930263337716285448) (lf 14967054547) (lf 14967054547)) (node (lf 3318163) (lf 936856480001867844) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 10470015004) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 9150639002936354357302) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 7674539170375017906196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391797)) (node (node (lf 2214846487) (lf 126457528238156) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 1117012562409193562) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 1044936278686892054) (lf 7047258185) (lf 7047258185)) (lf 3211615)) (node (node (lf 57727649128487) (lf 8456142888) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 6051225685288554807304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958563) (lf 7674638258362913259556) (lf 958563) (lf 958563)) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 15033171979) (lf 1106053) (lf 1106053)) (node (lf 1351139265060642828) (lf 1053962166686400552) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 6510223439) (lf 828752500516749320) (lf 6510223439) (lf 6510223439)) (node (lf 991349) (lf 972878685722574886) (lf 991349) (lf 991349))) (node (node (lf 774704907479523460) (lf 1053947873035026443) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11437512784544503578662) (lf 981901273039798324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 8781316788803793485836) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 981890280339488832) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 8191093040436098662420) (lf 15772475619) (lf 15772475619)) (lf 3522881)) (node (node (lf 10625756967207516225552) (lf 1032292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595131529) (lf 1117021358905032810) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355992207901063921738) (lf 101165405093914) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1008900880973856812) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 828759097586614280) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023607) (lf 1044936280431722544) (lf 2023607) (lf 2023607))) (node (node (lf 1695889) (lf 1053962166686400523) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 136347495727156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698504347) (lf 882782497342226444) (lf 14698504347) (lf 14698504347)) (lf 3326235)) (node (node (lf 1269787) (lf 15435874356) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 954875279644983372) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 909828289731313684) (lf 57731273252903) (lf 57731273252903)) (lf 3244363)) (node (node (lf 29140078370853) (lf 85768618278940) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 828739306377019400) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960551) (lf 101166210138144) (lf 7449960551) (lf 7449960551)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 8634031084182186917932) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623764) (lf 882780298453483528) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007725) (lf 127555697705030) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 12550824091) (lf 954863183272247350) (lf 12550824091) (lf 12550824091)) (node (lf 1008926177527169180) (lf 1044912086343794700) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3326247)) (node (node (lf 15944730714125) (lf 128655746220096) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1008922873220038740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 8560226080294565445652) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 1053928083168247836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124496039062568972) (lf 7674512142180183867400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976881) (lf 972885277557686304) (lf 7449976881) (lf 7449976881)) (lf 3539325))) (node (node (node (lf 79174032212100) (lf 8456142859) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959840803) (lf 1053936879261270060) (lf 3959840803) (lf 3959840803)) (node (lf 14967005335) (lf 8781695088973470040072) (lf 14967005335) (lf 14967005335)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 12482723880) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 864793389747929146) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 101165002129428) (lf 53332689952801) (lf 53332689952801)) (lf 3522869)) (node (node (lf 4228112411) (lf 14227898452) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 1117012562812010586) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 936831191234428950) (lf 8121032777) (lf 8121032777)) (lf 3342687)) (node (node (lf 57727112224777) (lf 954868679756480552) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 7231817306008113594376) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7674728330355460833316) (lf 974931) (lf 974931)) (lf 327691))))) (node (node (node (node (node (lf 155653) (lf 12885426183) (lf 155653) (lf 155653)) (node (lf 12550774947) (lf 1117002666804314152) (lf 12550774947) (lf 12550774947)) (node (lf 6375989319) (lf 101164196823048) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8191291207615796346916) (lf 811091) (lf 811091))) (node (node (lf 109960827576452) (lf 864793387331960843) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824083) (lf 1116992771199516724) (lf 12550824083) (lf 12550824083)) (node (lf 135254830153878) (lf 6124985642184786214924) (lf 135254830153878) (lf 135254830153878)) (node (lf 3293449) (lf 999913472794427462) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 14630469672) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 9150566947541339553850) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 1044916484389994516) (lf 15101321425) (lf 15101321425)) (lf 3391803)) (node (node (lf 10671579287) (lf 14630551642) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 9150621011627589025888) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 738675003700281370) (lf 136355080093896) (lf 136355080093896)) (lf 3514795))) (node (node (node (lf 1335431) (lf 15704342539) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 123153758814248) (lf 11611185293) (lf 11611185293)) (node (lf 101553310987325458780586000) (lf 8560027915313891016712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7674728331454972461094) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1053954470104891403) (lf 647185) (lf 647185)) (node (lf 101717107957911) (lf 116556688949300) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 828747003226963980) (lf 136903762026697) (lf 136903762026697)) (lf 3326229)) (node (node (lf 116558702747780) (lf 136350985551916) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161584323) (lf 1116998269160849472) (lf 14161584323) (lf 14161584323)) (node (lf 1053968771877191842) (lf 7010510426915794632724) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3342661)) (node (node (lf 1351843) (lf 15704506474) (lf 1351843) (lf 1351843)) (node (lf 1044953874766045380) (lf 792714906532446228) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 893035) (lf 792723697592205344) (lf 893035) (lf 893035)) (lf 3539307))) (node (node (node (lf 4630814725) (lf 112159246352424) (lf 4630814725) (lf 4630814725)) (node (lf 1958063) (lf 8633895976193365557292) (lf 1958063) (lf 1958063)) (node (lf 14295916739) (lf 855785093397463048) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 936853188446388286) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 136347898544180) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 828753600296828940) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)) (node (node (lf 102815008792731) (lf 116560447045686) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777123) (lf 7674728321559367811092) (lf 131407277777123) (lf 131407277777123)) (lf 3490125)) (node (node (lf 94569074278532) (lf 918820094346887196) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173263995074) (lf 7969624018563054534664) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523735087) (lf 972868784883023904) (lf 8523735087) (lf 8523735087)) (lf 3473785))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 981879285223211052) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 8560172030501967134728) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902398014) (lf 999913478834339920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14026940557) (lf 112160655638556) (lf 14026940557) (lf 14026940557)) (node (lf 35738356211759) (lf 1008906378800791606) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 8560226075896518934540) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440941)) (node (node (lf 86322065875085) (lf 123158724870216) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 1035944470984310868) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 828753600967917590) (lf 57731273498665) (lf 57731273498665)) (lf 3359067)) (node (node (lf 1035927981061849222) (lf 94564711235624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 828744803935240200) (lf 13758980293) (lf 13758980293)) (node (lf 7047094321) (lf 1044949469739221024) (lf 7047094321) (lf 7047094321)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 102266259734690) (lf 981901273039798312) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966989007) (lf 909801896485847048) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7674638259462424887334) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 102261292744715) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460461588500) (lf 954868679756480564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 8560226109981379395658) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 15704342568) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 102263037919290) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 828752501322055700) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 14966579351) (lf 15033204832) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527527676485877828) (lf 1053968763756265572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355080093896) (lf 84667093221402) (lf 136355080093896) (lf 136355080093896)) (lf 3457381))) (node (node (node (lf 1597603) (lf 1032203) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 8456536104) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 7231871349203642138632) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800631) (lf 1044926379994955814) (lf 8523800631) (lf 8523800631))) (node (node (lf 385055) (lf 116554944118795) (lf 385055) (lf 385055)) (node (lf 135802102669479) (lf 119855223881780) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 1252030385236402182) (lf 12885426228) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1017928978064244931) (lf 1117002666804543560) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076773038304280612) (lf 7969741118750436147220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 12013854883) (lf 85768618180636) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045320) (lf 101166210834470) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 893029) (lf 90164651393056) (lf 893029) (lf 893029)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 6711214091) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 936849886690279432) (lf 1728659) (lf 1728659)) (node (lf 136905708339416) (lf 972885284000301124) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1140957193) (lf 8456536075) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 1794205) (lf 909828289194442764) (lf 1794205) (lf 1794205)) (lf 3244321)) (node (node (lf 981871590655615122) (lf 128655075131446) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7822338331541218279556) (lf 9150621000632472748108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288167) (lf 936830091722801172) (lf 135805324288167) (lf 135805324288167)) (lf 3260753)) (node (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 6051198663690790535176) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877774) (lf 111063023042592) (lf 131407344877774) (lf 131407344877774)) (lf 3219847))) (node (node (node (lf 1122313) (lf 112155286732811) (lf 1122313) (lf 1122313)) (node (lf 97318457409680) (lf 1008900882987483180) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 1044909887320539144) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 882809985267433534) (lf 3227907) (lf 3227907))) (node (node (lf 936845489248239752) (lf 126454307012636) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96111964126363120197550110) (lf 1053942375477182518) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 828747003763834900) (lf 15101321435) (lf 15101321435)) (lf 3260721)) (node (node (lf 86321998758028) (lf 116561923440716) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852103) (lf 1008926170010091610) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 101165136658454) (lf 66527500755017) (lf 66527500755017)) (lf 3490139)) (node (node (lf 22542605918217) (lf 6711312424) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385142991847472) (lf 8560036937906308562980) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 100064618266635)))) (node (node (node (node (lf 548883) (lf 14630838362) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1117009263874179112) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1071931485487104008) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 101166210400294) (lf 1859763) (lf 1859763))) (node (node (lf 95117487743109) (lf 981890277923356683) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307581975) (lf 112156897542196) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486494280) (lf 7969660049559096819724) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 100067101294636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953518256) (lf 954868680830386240) (lf 12953518256) (lf 12953518256)) (node (lf 6778806307) (lf 7453223277486374420500) (lf 6778806307) (lf 6778806307)) (lf 3408193)) (node (node (lf 10625612834976808796176) (lf 15435874404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455598217) (lf 128651317035108) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609034) (lf 7969732114849716273178) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 136347898544168) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 7969741112153366380552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 8781695105466144456742) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 116556688949259) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 123153758814260) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696388194831515674) (lf 738667307118886924) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195163)) (node (node (lf 12282159251) (lf 14630469684) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 1053952272424058952) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7969786154746709934100) (lf 1892455) (lf 1892455)) (lf 3490121)) (node (node (lf 1351717) (lf 774704906270769180) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1044925280483049504) (lf 7315693613) (lf 7315693613)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 8456044555) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 918828890439909420) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 1071957875511640072) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 114361557975110) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 136348502573176) (lf 2214731785) (lf 2214731785)) (node (lf 12819325107) (lf 918834386253217846) (lf 12819325107) (lf 12819325107)) (node (lf 1745101) (lf 909804095509413900) (lf 1745101) (lf 1745101)) (lf 3227943)) (node (node (lf 1286173) (lf 12483280954) (lf 1286173) (lf 1286173)) (node (lf 954875284611965060) (lf 8634058127770183745620) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394278) (lf 7674755343157132083220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 85770363502620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 7010429355525432049672) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 104458302767136) (lf 131407076245678) (lf 131407076245678)) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 128649974415371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 94566456524844) (lf 3691421747) (lf 3691421747)) (node (lf 14564352151) (lf 8560226073697495678984) (lf 14564352151) (lf 14564352151)) (node (lf 3350935) (lf 972885277557702724) (lf 3350935) (lf 3350935))) (node (node (lf 3422724115) (lf 11543085096) (lf 3422724115) (lf 3422724115)) (node (lf 105015911309487) (lf 1053942376819408950) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 738671705165398036) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 4228128799) (lf 13691240524) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 119855223963738) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258153) (lf 882787995034877974) (lf 7047258153) (lf 7047258153)) (lf 3244383)) (node (node (lf 57727112241161) (lf 100064014286888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 6125012661583527231496) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 8560081973902582349860) (lf 958547) (lf 958547)) (lf 10469212171)))) (node (node (node (node (lf 1204357) (lf 819207) (lf 1204357) (lf 1204357)) (node (lf 1351139264859242508) (lf 1117012562409111592) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53331750395977) (lf 738665110377365512) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 999900283486847014) (lf 958565) (lf 958565))) (node (node (lf 918820095555379332) (lf 105561572507659) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512784544503578646) (lf 1008922871206674484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 5682272791614206427148) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 954848892909928580) (lf 123156845821996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 8634085138372831739968) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 8560027921910960783380) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (node (lf 128107668971721) (lf 666607519493423112) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943843) (lf 1044936278955327514) (lf 16040943843) (lf 16040943843)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 85770362912779) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 94564711301164) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 792708305905909768) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 855780690921766960) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1117012562409111563) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 8456536116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 76970511826956) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 50031738724379) (lf 15704342580) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 981896875664425036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 936849887495585812) (lf 65428391780423) (lf 65428391780423)) (lf 3342667)) (node (node (lf 55528357437477) (lf 1035913683047710748) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 7231754255613330292744) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523735147) (lf 882796790993436704) (lf 8523735147) (lf 8523735147)) (lf 3375481))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 1105927) (lf 1105927)) (node (lf 4362477609) (lf 954857687458938924) (lf 4362477609) (lf 4362477609)) (node (lf 102762974708232082422267924) (lf 7453367386077380771848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208915397509228) (lf 130854232637510) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 5436088337) (lf 10469408796) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 8634031089679745056822) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 7674755338759085572108) (lf 1826911) (lf 1826911)) (lf 3408169)) (node (node (lf 18143888187405) (lf 136352327729216) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736542807803314182) (lf 1053958868151599188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846502) (lf 8191327227616722354196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178841)) (node (node (lf 127005875298467) (lf 1116978477951549468) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531337228) (lf 7969660047360073564168) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944145) (lf 114354578571296) (lf 7449944145) (lf 7449944145)) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 837769590141796363) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 1116987274044571692) (lf 12550856883) (lf 12550856883)) (node (lf 16577716375) (lf 5534689831825006821388) (lf 16577716375) (lf 16577716375)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 12885426216) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 900822188511789114) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 882786895388737556) (lf 53332287299617) (lf 53332287299617)) (lf 3359031)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1035951066443448416) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 972859988790263830) (lf 8121032745) (lf 8121032745)) (lf 3375457)) (node (node (lf 57727649128457) (lf 105559827677224) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 693629114103578632) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 8560172045895129923620) (lf 974899) (lf 974899)) (lf 11543085067))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 286725) (lf 286725)) (node (lf 15772000419) (lf 981896874993221672) (lf 15772000419) (lf 15772000419)) (node (lf 7449731143) (lf 855758700152094728) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 8560226089090658467876) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 918836583665713163) (lf 106507) (lf 106507)) (node (lf 1387172460461703204) (lf 100064014286900) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254830104726) (lf 6493920523659648335884) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326217) (lf 1044949469739221062) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 1008908577824047162) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 1071938082556870676) (lf 123710025179345) (lf 123710025179345)) (lf 3506491)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 9150639026026098540640) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644907238) (lf 747682203089240090) (lf 16644907238) (lf 16644907238)) (lf 3375461))) (node (node (node (lf 1597575) (lf 16644104312) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 126450683117608) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 8781388844198808289288) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 7969876236634862157862) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 112158642372619) (lf 253963) (lf 253963)) (node (lf 105015777091751) (lf 119853479051316) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 7010456379322219577356) (lf 136904298930377) (lf 136904298930377)) (lf 3162391)) (node (node (lf 1237015) (lf 11543756844) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 7231871355800711905300) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 12013838499) (lf 16644030584) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211803272) (lf 1044916485665652756) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742821) (lf 101166075904032) (lf 7315742821) (lf 7315742821)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 116553870016523) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 819749698637578284) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 882806691161735176) (lf 14295916691) (lf 14295916691)) (node (lf 136905775456441) (lf 107764488126532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 123153758814219) (lf 1695919) (lf 1695919)) (node (lf 16644513974) (lf 7379535399074901999670) (lf 16644513974) (lf 16644513974)) (node (lf 1843419) (lf 7453232280287582666764) (lf 1843419) (lf 1843419)) (lf 3522845)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 1053954470105088076) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 7969876226739257507860) (lf 128108608643239) (lf 128108608643239)) (lf 3178833)) (node (node (lf 11544076450) (lf 954848889621086236) (lf 11544076450) (lf 11544076450)) (node (lf 1053962173398212802) (lf 5534689829625983565832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438324327) (lf 96761721258016) (lf 69826438324327) (lf 69826438324327)) (lf 3506553))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 106114751766673) (lf 1008900881242652716) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 8781532959386884407304) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 1044949475108126800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 8634085132875273601078) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 6051207677487115059220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457325)) (node (node (lf 10537361557) (lf 13422592072) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964805) (lf 9150639019429028773972) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 747680006213517334) (lf 8121032807) (lf 8121032807)) (lf 3391835)) (node (node (lf 1035927981531652230) (lf 1116987273641295912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479568) (lf 6494001601647080685604) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 286731) (lf 286731)) (node (lf 128654538801314) (lf 1008922871206674472) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040730831) (lf 936823494652723208) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 1116994970222805003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 105559827677236) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 666609715362562060) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 8560262142076933308496) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 16643981352) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953567416) (lf 900825487046672448) (lf 12953567416) (lf 12953567416)) (node (lf 6913040483) (lf 7010501419716539875348) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485861384) (lf 1117019159478976612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16644907208) (lf 936833390257373210) (lf 16644907208) (lf 16644907208)) (lf 3506533))) (node (node (node (lf 873787397950718084) (lf 85764591550475) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 1117019159478976552) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 747672309632122888) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7969930279830390702118) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 1053958868151468043) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 123152013983796) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 7674539165976971395084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 13422362676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 8634112164368642523208) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 8191102047635353419796) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293511)) (node (node (lf 15235080355) (lf 85770363011100) (lf 15235080355) (lf 15235080355)) (node (lf 8560262142083443753096) (lf 936839989810561062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 893005) (lf 909817289648668704) (lf 893005) (lf 893005)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 128649974317067) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 918828888695078956) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (node (lf 136905708339384) (lf 999906881764573252) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214731789) (lf 1117019160485757030) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 7822284278442500816950) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843413) (lf 936849886958714892) (lf 1843413) (lf 1843413)) (lf 3277089)) (node (node (lf 981886983952629915) (lf 12214845494) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 918844288368394372) (lf 1035940072937799756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 972858889278636052) (lf 131407143526567) (lf 131407143526567)) (lf 3342673)) (node (node (lf 11544076420) (lf 1008892085149630492) (lf 11544076420) (lf 11544076420)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 114361557975072) (lf 131407344877742) (lf 131407344877742)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 116553870114827) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564995960976) (lf 1035922479141126188) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295802005) (lf 7674755336560062316552) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 936853181466984510) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 128653330300956) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608588390430) (lf 100064014663734) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321423) (lf 7231817312605183361044) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 1302559) (lf 123158993305676) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 8634085152666482901082) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 936849887629803542) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 57727112241189) (lf 128649974415400) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 8559964864919107715080) (lf 14027432077) (lf 14027432077)) (node (lf 1657384043480219696) (lf 8781397866791225835556) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 123154362793995)))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 548899) (lf 548899)) (node (lf 1351106279510409228) (lf 116556688949288) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 1117004865827602484) (lf 65425170161703) (lf 65425170161703)) (node (lf 1549304248956297288) (lf 8191020978444014092300) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3244303)) (node (node (lf 10182981059645083369476) (lf 105564659515436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1597507) (lf 954868682575216704) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7674584206371291693076) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 10625756950164884652048) (lf 15704342628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107668906181) (lf 136347898544228) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355992209000642732130) (lf 828753601236353050) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 85768618082315) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 8560036922513145774088) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 936849889374634032) (lf 2023655) (lf 2023655))) (node (node (lf 1302673) (lf 1008926169741606923) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 126450683117620) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070923) (lf 747674506507845644) (lf 14967070923) (lf 14967070923)) (lf 3244315)) (node (node (lf 12282224791) (lf 15033172020) (lf 12282224791) (lf 12282224791)) (node (lf 55531042054213) (lf 954875277900152908) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 882806691967041556) (lf 61029942616135) (lf 61029942616135)) (lf 3162443)) (node (node (lf 29140078338083) (lf 819740897712701468) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 630578716770140168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1071946878649925664) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 13221666949) (lf 94561490010123) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 8043735273822407524396) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 7674701293364533772296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 118759604551750) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 136347898544139) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 9150503894947532996662) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745053) (lf 936825693676290060) (lf 1745053) (lf 1745053)) (lf 3260711)) (node (node (lf 18143888236565) (lf 116561118134336) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 1008922871475208276) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999206) (lf 7969930269934786052116) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 1035913684658733084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 7231790284410349322248) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1076488969238724782) (lf 107756837699616) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3473789))) (node (node (node (lf 9740205152082650513412) (lf 136348502523956) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3959857203) (lf 9150620983040286703660) (lf 3959857203) (lf 3959857203)) (node (lf 16577716441) (lf 8781587002582412951560) (lf 16577716441) (lf 16577716441)) (node (lf 3482023) (lf 999906875724578884) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 426024) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 7379562422871689527354) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 747678904554356756) (lf 53332690018385) (lf 53332690018385)) (lf 3473717)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 9150639022727563657306) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 7674728322658879438870) (lf 66527500738633) (lf 66527500738633)) (lf 3277151)) (node (node (lf 26940786647049) (lf 954865381221548072) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 6493947543058389352456) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 936849888569327652) (lf 1007735) (lf 1007735)) (lf 327687)))) (node (node (node (node (lf 1335429) (lf 1106020) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 119855223881768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448841) (lf 7453223270889304653832) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 1044936279760633894) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 954875276826345483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512780695877238806) (lf 116554944118836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 693631310576697356) (lf 15101272265) (lf 15101272265)) (lf 3178773)) (node (node (lf 116558702747794) (lf 11543543852) (lf 116558702747794) (lf 116558702747794)) (node (lf 5570617411) (lf 1053947873035321408) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 8781388850795878055956) (lf 15504007331) (lf 15504007331)) (lf 3178821)) (node (node (lf 3422871587) (lf 136354877866086) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013001) (lf 666607519896076296) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 882790194058133530) (lf 16040943819) (lf 16040943819)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 3489988619) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 1053936877918650412) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 7674638242969750470664) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 882802288686039088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433735) (lf 119855223881739) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 1117019159478976564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 909804095509102604) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 16643981364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 8634058123372137234508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1044936278552674324) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 55528894308389) (lf 819740900799725596) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300482) (lf 630578719320277000) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523735143) (lf 91264163037216) (lf 8523735143) (lf 8523735143)) (lf 3408249))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 3288670225) (lf 981879283478380588) (lf 3288670225) (lf 3288670225)) (node (lf 12544308434414017740820) (lf 7674728314962298044424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826438225983) (lf 936859785516154954) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 7969903243938975268876) (lf 53332690034767) (lf 53332690034767)) (lf 3457321)) (node (node (lf 1279039888305635348) (lf 12885934144) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027736546106405347334) (lf 1117009263874310228) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841)) (lf 3227993)) (node (node (lf 127005875364007) (lf 954857684640038952) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 8191020976244990836744) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 118753161953312) (lf 7449944113) (lf 7449944113)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 100062269456395) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388643) (lf 1008906378532012084) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153938) (lf 5682263784414951669772) (lf 135254830153938) (lf 135254830153938)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 13422362664) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 954865382295502906) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 81368558338068) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567)) (node (node (lf 4228112407) (lf 128657088397396) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745221) (lf 1053965465221365856) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 1044917583901933590) (lf 7047028777) (lf 7047028777)) (lf 3408225)) (node (node (lf 10920940892388331929636) (lf 1116998268757737512) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 738665108095631368) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 936838887815823396) (lf 1007715) (lf 1007715)) (lf 1105972))))))
set_option maxRecDepth 524288 in
private def p27860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca439cc7cd0e713fc611c80c88e57017c7f8469381661a4c34b87cb0f7619f43958ff180e600241ac4fef80d608ec0644fed86fa10927f5c0791fd33dfc0cd4fe182f602247f04fe781763f96063826c9fc70a5436c45d78a6a09142eb4fe181ee0a547bc4f6d81661a5c3dd872b1ed93f7e01980909fbb02ec1374fc581ae0ffc7e24fd987ee017c18e8fd89fb7017c7ecc37106b53f5e06b84050a763f127e7cfcf01653cb679680b29fab09142e94fd388260f1c0168fd1848a08427e7c6970d0201d234ec69d016513ae32f84ea9f9b11b4254412b80be04aa7e5c0b7018609b27e4c28f03c13f1e340874a9f8b07f41bb866f80be19ba7e1c69301653f061e3802d0421073e0e781d69f7f030c2e947b78fa61edc3054fbd80be07b401b80708dd71a043754fbb81aa07c411686d89e73017c01c838300e50bbe0b780b70186197c177830104dd1b6602f8f670ef21b640ea8013000e3ce27b3c05f0d0a1abc7b34f599eb207627dcc05f02591c363d3870c9e8702cc7a1819a9f6f02dc061826e9f6b3d7c35b47238f761c8a7d9c0f91e491cc638887309f630c2c13746d38da602ca7d7c2251f5b06940e246958d2a02ca7a9c1a31ea53eae02f80cd011a01cc7d4c6810d193c660358f189f4f08f417d4fa5830e0afa7c7c61b1f1d3e8e17183049f4308e410847058fa61c127cfc05f01aa05cc0ca81291f3b3d7c3664f9b80aa072a7a6c0551e993e1e0338f869f2f038c7cb4f998e9e1c443484f7581c6089c7ba497f8356090410848ef927a25fc08888ee9f2f089c1364f95847607827c9c6411f2319743df87d30fa11b7e37b87b10dbd3c6611d8f189f1f18943204f8d805200740e547678fa61d9a7c5c25d06091f063e187c08d371a6c05947538fa61d4a7c4c62104ee0a227c3c0e71ec53e1613b828684f309e417482ce8fbb1f7c3ee8f128d431a843e6867e9f0710542e94f81881e032233ac0e10ce93c96034818b1e493ba60258ee88dab1eec36a4f7f8d9a1a063dd86809eef018c0f88f769efb090c17f4f7b80c204aa7bcc061025d1c0e3ef87029eef00d4038468b8f9a1a2a332c67b0cc93dd6028809a9eb33d6436a4f5782e20564059808f0da71a4c3e586888ceb011c04d46738e6202cc33a869c8cd31b4c36c86690ce619f43978f569ee71a5c059466f81661a4c34b86690cde19f43958f579eae01d27b8c7bb0e553dbe36c87790e5d3db629f8f6b863a0d827b4c24304213d9e038800502513d960258ec69ec7012403d4f61881603227adcf5b01653d7e3dd86aa9ebb16f44884f5b8d563d663dd8696825f02cc34b866f0d5604ba377c6730ddd3d5e004835a8d4f1f2c3534f3f80c23cfa7aac0711e3f02cc78f867c9ea7091c03582a703c11ae63d386b89ea30c040ca4f359e6a1b4a7a7c17902513d360d181ca9e971f2c36946b58f9a1ad2393c7cb0e4d3d2605986970cde1cac1ac4f478d92065a7a2c0db1e893cb6796869a9e8b06540598f439e3e1b227a0c2ff047a0c5279fc0f71e7b02cc34b866f0d5604aa79dc0e100f53ce609480711e6f1a9c79ac7cb0cf93cce3658f318f9a1a82797c3e307853cb60ea8f2b8ce61b62794c18f0316121a793c7e10f3b1f4c3ce4f25855204e20e7c6d9016619cc34d41c7838e007c0e74f2387320202790c10102a53c7e3e586929e3b013c04d4f1b80d6091c78cc1a303c1020603380809d4711b409047af8bd219de33b87ae8f9f18943318ea30c7d01f6026807c8cf71f7433d87018f9e197233cc6790e013c167828702835f127432841ad835a06bc30c4f17894a3c562c1864c9e2718947834f118f7e1bce3e986f29e1319742808f090fa13c3e31a82c10ca13c360d3802e9e1718b433246fd8fbe1bf2784c7d30efd3c1e32986649e0b1f7c3784ed585121bd632e8ed50de9190e30d86428f731ee430547558f861d523b2c7650fbe1af20e4c05503913c0e3b687850e0d3c063a88eff8fbe1d9277ec7650fbe1ef277dc2dd0506083a77cc7c30de93bde014802b0a493bd6121820c8f53090410747818ca619842f387dd0fbe1ea221dc4ff0f821f0c3c04431886202ec21d4ef38c5a0b9c14d4ef1803a00ac1a64eef85ba0694776c243041d3bae03380e700f53ba603383a301013b9e07e811a9dcb03e408d4ee38ac215c45a64385870a31cc1b78c6a870b0e1463a837318d13b8608d802903953b7e05b80bb09e50e161c2836d18d93b7639686ad8f4e1ab276dc5ad1db318742998ed78cba1e2c76ac7c30fa9069e0d381a90c313b4e20883c69da318cc3264ecf8c9612a2766c41501913b2e033807a8ee31f2c3b84ec981f20472763c067074201fa762c40d08713b0e03380e700fd3b06033839b00fd3afe21287270f961d1a242c23f0ba91206242860f09013aee1918eba9d7b1034279407d80ce03a41ca807c9d770f7c75cc40b077d3ade32e83050fa21f4c38a4eb58cba1d943ef87ce9d6706ac1064eb18c3619042968eaf8f7e1e263e987889d5b195c2db8eab84323aa632e86e70f621f5a753c657076612d2752c61b0c4a194c2ac855d0abe16e432086631d471ef4750c7df0fb93a7e084814c888f186c3148642888b1114223802e9d3b16c412d85ee9d3706ac12081e89d3316bc1eb4e9784b616c410c4e9583a207fa31fc61b0c7d3a4e20f84231689) (q (ReplayFast.packedGroup 6 0x69410750bb8116021c85d50b7811642da85fc7c10f3d42f67c88642a17710841ec41618112021c0c98160a1731da43e08642a16f14442cd50b5887e12d2859c7430d851cbe031872f1ee23cac7b9800f03ad42c604584030e6d41860ca9061011942be029809ca15b1a2c39450ab863a0ddc854c35b214f3ff403a50a580c21f6476e8128a14700ec03080cf213e1f44850c6a70d11427e0ae808ca13b08bc18182eca137146c2d15099845e0c0c34d870f05d9425e01c836b06b642567fe807299ab338c29f8cd4a127131c268814d003a0272848c0470139423e0c281010295423625f8e9ea11702348308196a113039c760c04d1d81421e0c28138a10b05fc14a8128a107034c01f83d501213cb60448063046605ec7965081873e020a83fc0eb04d9405e2919016847b08f4185907c9eeb011c7ba822709b2027a79ac19d1f7a3cd40ea507d81d609ba83dc2cd05fd41e61fd8736a0ef00a408d507580660df41ea807320e73ea40475071831a04e2837c01d1d953d1e3538f46a0db08fc134506b847e09b2834c0c70865419e0d481ca9d9b063c766506589fa1092831c31906b140760c580692039418634586caa06f105481b4ecd84963b3282fc6a30d1941760198070a0b70f540474ec781d23b1a82cc39b0101415e2368350a0ab1a9c8155053805a072a828c4fd032d413e0d381caa09b192c2c7416b81ca05ac1f7809ca09714d42c650498e061c02812d0250cf9411e016834ea0871cdc34e867d0e62410a822c38700f1410e03a904180120d627cec4f9032e3e747bd503f8db61cc41ae503d8e6e3d1a81dc507087140e622b8114a06f092c2ea4fdf9fbe1a7a81ac025038940ce16682f8a0631a0403a502f851e0b0a816c31906b540ae0bc80f71ef540a63a384249ea300d40b880730d061b3c7a882c2a04f0234346868100e14096353812aa04703941f6809ea0431a34805cf5f1ef53fee32e871b060d0c9e19383250c313fb60be87369fd701c479b8f4e9fc3092c17e4fdf8d4e3dea7edc0491d953f5e3ea8fc58f0613fa7e1c7450fa93eee36b86ad02513eae31d82b89ed73dbc1ad469780d61a5a7b1c05f1fd51b4e04386d2839f018c0e74f5980c63d62332c6530cc93d5e0678f569e17022c7e24ee1845a3f5a74cc3ff1ff519a603286688fbf03647f644eb881213aa3edc2331fc11f662008f6a8faf021c7d543858abe0e123e9c0551dc11f460b9900a825705cc09547cf82e63eea3e6c3f91fb51f2e0438fde84f3196413c47c38ca61f3a3ddc6531e151ee602a812480eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c45998caa16622cdc6550b35165e32a85968b2b19542ca44b38cae12ca257c657095d14be30e852e8a631874298413f811204fa0eac06303a902460438090828302240a041438112050a1aec06506b90d6e032835a811b021c04643b781160eda1acc06506b10d86032836086bf01941af41db80c6076a0ebc06303ad076603181d8825b0184096412980c204a21dac08b0769023e043808e8127021c04947b188423a62145c62105150a263108288851b1884146445d8c3e1172230c61f08c1117e30f845e88b7187c22d42878c420a1a1dcc08b0771190630d86408cc3194c33044b58cae12d2258c65709610b4e32c82d285a3196416842cf8cb20b3a322c61b0c89116630f84588cc7194c33146678ca6199a299c61d0a6514ae30e852a8a5b187429647a780d23d8a3d0c7c30f711e5e3e187968dff1f0c37f478b8f861e2a3c2c7d30fa11d063e987408dc71f4c37146bf8fa61afa336c7bb0cd91d7e3dd875e8d471eec35147378f963f0a38ec7cb0e6d1c6e38e871a8e131c7438446fb8e3a1bea374c71d0dd11b8638e86e08d8f1c7436347838f0a1e0a3b6c7850ed91d663c287588e8b1e143a247358f0a1cd2362c7850d891e6e3d887a08f331ec43cc47438f621d0a399c7b10e651e363d8878c8c171f7c30547938fbe1e6a3bdc7df0f251c46388877a8ec71c443b1474f8e221d3a392c7110e491dde3d387768ec31e9c3b046cf8f4e1b3a335c7cd0cd51c863e687208cbb1f6c32e47d58fb219723e8c7d10cb91ed63eb865c8ce31f5432e460b8f6a182a00cc671003119b633680188cd719ac00c4f4f81ee01847a7501982e240627cac06b1f293e163108f849e2f18c478b41af8c6606ba773c0551dcd407e02c8ec083c301ac0f041e980d607a20f2c06b03c9078e03581e283cf01ac0f3413980d204e2041c067010501fe033807e9d87012c7614f6581d23d9274dc06b1d3540761258f80a037069c0e65019811203cc0ab813e9fd713f41c38feaa02f1484017501587da10d2809c6f70dcf1ec43734f7781ae3dda808c4a31da1403e11780db0606098a3bcc0b90ba91c2e7af870a8e1f1de4387473d8e221cf2359c7cb0d65403604380d1042a00f4046500b81e204a2804c0e304dd401e0158352a00b06247e45003837e3ac2800c02d06a53efe0258eea8d3303147df40b38d3202ca79dc04700ce3cea7e4c0eb081a032203dc025003e01ea369c6d30121021602680848d5713ec272469780be02cc02f86970f761aac7e481289fff0c0c0ca4ffd8e4e19f27fdc05f011619cc7ec47b38f661c7438d83089ff31ad43944ff79f3a066a7accf5901653fd60758ff09fe7) (ReplayFast.packedGroup 6 0x2ecc0ac8bc8a46748cc5db815b17e148ce0ae81571769417e047905f022948c69138c48a45f019c5f0836f17b142a600b800721512fbe034806717de0dbc5f44fbb867e1c8433f477d9f761df4251921d101548ae915922d86e20df46a0522b80ce48a65ec836517ad489e1b8837d1c8d489633e872706b1488e856808ea443009c00d8350a43f18d4160864ea43b108c40c521b84ba0c2284bc319212d486634187610929485e035806706da0e1c6175215a29e484e8d08286a42318cc871c0691f8b110c241477d8efa3eee8a580c1017a01a427986330892120a403cfbb03b51f9e011801b02411df63f38489103220ac315877c8fcf1f9c32584891042160c0d790e28fcf1f9c319864e8efb13fc3be88039d4220062df86608fcf20ac40c86490912200c9078807058220043168fc50fce19827e2c06b0b72156c2df88208fcf3f143f3520f8602482a401c7f90ffe200c40382c1100209d43168067241e1eec3f087e30de61bfc143829b03da07bc621c1eb1885483e16f831090071fe4035806906020b0c90782df05c60afc13e8802a41f01ac12e83050e263a8478386670c5616e42ad8820a41b12741a8520b817e02d413752098eb63e22903c06b00ce481c9048deb03ea3082904c06b00ce07bc0fd8c32a40f01ac0338c751c6607b4703520583e207b46f85203839e480600b8360a1c7202c40c881f21c620428e1c01b004a072a871d1c321c547fe06080b5087147f61d18082a3f73b2c00f81e08e571a0c39683710e5547e62cf85a10aa542760ba909ca3ef08b40e746698cd2075a8fac27d05b947ce18c836706b147c611a81d6a3df04848f6c4d7023540c621290310e9547ae02391da9e47013479151e98e461cea8f3c3e723cb0c8c1df51e3846203447b944bf897e054a8f0c4ad02850cae225832b0c31477e00f811aa3bb05fc09451db81c201fa8ecc79b0ed5475e49c88eb022225ea8eac06b0191474e22191d18c7618628e7c0490101473631a9102a397181c14551c98a2214aa793c5fb0bfa462a2cac5a509c2472430285fb0b2a3c9c33051c989c2169488c91bca38f16b40df828b0dee1be43c687590a5a181422d51c58c4a18fa8e1c5ad091615cc19b90f488ab181422a8530a3831eac2f743dd8f6a1d0c1ee51bf8c7611fa880c5ad0b7a14448808594a37b138425751bb9f861ec2803c01d200d46e62da81bd04aa087a8ccc621233146de6158e1306d638523d6c78b0f5946d6318864ea36719c48d8cef9050d46be20f85e6a35b128c32851ab894219428d4c75908b1469e67d8ced02b232228d2c7bf0de63e221a3c3470871468e14486fb0f92190a8d0c78d0ded467e13a8288a33b18dc241519b99ea05646415105a20a19728ccc6f51f09465e3df86f31f09464e30d9192a32b144429651939f2246462be8640a31f15d4296518d887e116a8c5c45b23130a243adc6fb0eb515162a28618a30f1ed433b85e68f5f1ebc3da51858f6a1e3429550ab87fe42aa8c1d0cf0b2d17ae3da86770bd545de32c8784853b18a414e46798df645da14ec29d0c8619e43e4518184ee3b527d4c4e109611f2e01980731f521f2a328c6330ca145fe0ae8157195d437e86f8670a2fb43e422c517b8cae1e128bcc7890f0a17fc29651778f9219028bac24122e706ac0f14f399e7245c679b8128a2df08ec8b5516d836206cc30c516b8346078a192c32508860d4a8b4c0eb086d459e201831d0a7e0d828b2c53f06bd458e1e084cb078d458604584010e6d457e0fe8e1ea2bb08cc0c18f72a2b7038c111809ea2b3061c16c814aa2af18ac3315155847209b28a9c239044245460d2820ca29f16b488847dd8fba1ef28a6c43f0961452e0348480a29314442985147879a0f2c64651459f22111a8a1c5e90cee1f1284ad09506b1450624b87630d0d429e853835ea27f00cc1e6808ea27b0154090513b8d721a3c04751398f061f5281cc043207144de12180c8a26b3aec6485133848e0782898c381225f115c24946a18702115c3508072a25b03c407b8c7e8d431a8408a512b820e054a79ec0611e7944a602c81caa24f016401751258a3a18e430c5123817602e42e95121880e14dc1ad511f803e01fa7adc1731eb604b288ec18705b2090c17c511b85b23bd288cc76d0fce1dac3cd85bd0b2a445e2fc866084e3038c04f426b84e202e413547179df21c5a4f8d11513e215d455d51158afa15c44f651138b7e15ac2f451118a1e14b2887c541221b1dec3c3412581f6052a08fc125003a047a885c5ad0e010b46171865d0e120b42884c61f0f69441e0728436a20b1b1c0b151038b121932880c52b21ff1e2c3cf43558c421ed21a5c34b00420d5287ec7b50cee17ba87dc2750df60a1a87cc7590fa943de3a183daa16f169c85b50f58ea61e24295860508b143ce19c83da8b3316942cc50f185c60b4285dc5af217543be31d8486a1db18ec15d50eb888611c2874c7b50f36166a2ccc5bd0b31439e16f82dc8d8b1b143ea50e58f261cfa871c77f09fd12ce27084b2a1c3022404590b5087e1da486fc75508b50b4e30482d2a1bb189432150db84860bea86cc7bf0c85435e21090d58b5e0f62869c25b043543460888162a19f1e6c3da50cd8eda12d2865c65d0bee190a864c70104ee1c0c16950c79f2218fa862ceff2169430e13b82d2a183))) (q (q (ReplayFast.packedGroup 6 0x110222ec1a106c63c44460836b06e20ddc3f68d47080a030405a844108723514460836b06e20ddc06080b506c6068478884050fda351c22084391cfa13743f38d408883060424484f50942126441388110c8a1efc3a9845d088210fc6a4cf7b09ca1c4435847e780d218dc24384650fcd351e06080b500d235dc5f0c4d108711fb61b8836b11820d8c3f680c1016a10d46a247ed834213746a4837106d62304788836300d22f84725864b1a8e12a423284870c6e3502149c05d01aa1fa441387ed052620aa6a0c64b1a81351e6a38f1097c3030405a8be09a930ddc1b8836b11823c441b180c1016a352c73e8be19a8e10ca5e3c4870c760b1a460cf110046006c751847717c235245e383631e2223041bb9259018202d492748c180ce030405a88c097c335241b88bc706de019c5f092591e2135265e38f11209635246a6806717b20e246a992598c962f8a92bc71109c94956185920a9a933524788525380d24926309860d090d412e7888d3b8a12490a676c6fb05192f1e5e392490fcd2f1e8258363004e006c924834d07be068406080b51a7610e42638bc7102a12b46765249a0960d8c06080b5099e10e2825cf1100ce412c2368bd31a720dc469e504b9e22412c6a48d3ca09749240338371209549267888d491a71412e3f38bd29f9b185c30884869e6b0dd41b38c469e230684745c4dd22953a263208f1105113a0606b81f1045a1f0e39b8f3d0cfa0014038429385261f0a715c37306fe316a5cec3711cc5156e1c38e548717156c73a838b1cf1156e1c083831d150e161b5837706ea3a020d0c3630342156c7158385173a0dc41b5837524a639fc2828e7a9cef46842994b9d834238ac1c28e77173a0d8c8254e8583da3cd273bc3850ab60684715850506c63a241c083871cee3f3474243859c5606841b1806724920e1492a904b18d94956033838506c649548258c78a4ab019c1c2836306da31d4825d04b0fcd494e013801b08de13441a6524b98da0d9c63251f783d647da924c55b1c5648be282914aa42f05cc0cd50e38cf2467a825d251242216127e6c02700360fac237834c9eaf02fc05a826c98df31bc1e78bc29c5706846a3855a9aa3373c1b88dca9a9f375c1b88dd89a9311b43f34d4789321f9a6a0c3630b192f8e1b1858e97bb17f41444bd7852a39ba5cfc06b1c56485c7144b9d973a0e1c1c48e8a973b3a0c1c58e86834306842adc55b103106860d0806717b22e746a68389070e0df46a78d531a72192c41384cf102220ac7c787bf0ea611825cec06703422f646a883632486141c6a783811a8233fc013801b099e13b41a68bc707da33c40b68b9d191d06860d0855b06c62e7c8ff837117ae470c68b4bd780d634ac0f68848973f0d8c0d0836b06ea0dc45cf4bc7817a008c269814c973f133c5cf92211a912e7e2678b9f244235125cfc5072442351a5cec1590fe5068603381a10efa12845ee836708ee2f5a0d0c06717be156c0d048c188722f6a0d0c06703420d9c5eb8803903211de1b18299899e48820d0c06706c62f7423984770342133c2838bdb244248aa0d0c06706c623149218bdb245e0fe41b782991006412c3f781a11181200e03380dd17950a660348067178e05cc5e541a180ce2f4c0d08b9f00d62f3c0348bc7173a0174149829917c609cc2a241a180ce01ac5e780bf016a08cc1168bd51f622f420cfc1a1033e182a14ccf731ee20d8400a8321063e3de414c8802852714fc11a8f731ee20d8400a8321063e3de414c8293100718fc30587bc8ab7019c27a84230ab6200c9218bda9d1f1cb47b886ad1ee600347bd480389ea156c2118363018202d40338803087231a2621c36918bd30de28885a70a59235641386450aee207a401c55b06c6030405a84391005233e309860d090522066218c369007108c3be80c1017e01ac0338c33100631cc2489253119e14fc2ea8c769007019c21183630efa3f3462f83690b1e31d2311c4c109e5156e21183630efa01ac2ad86231f9a200c46a836b23fe22047124dff81123d5a46ac0c1016a01ac21c8e29110307b43fc48038ab60d8c211802510060dac7cd80c1016a10e46ff48038ab6188c1b1877d1f9a108c06080b51006156c0128f9a900710e46fd46239d1e157c211862306ea492440148778a1e14aa428c2331fc5200e31183750ab6108c1b1877d018202d40358025087238bc7cd8e0303da2142311c77d24aa492c248848b119e22c4871887711aa188c31d8881233e200c378524b88460d8c925525588460d8c3be924b24a7124424588b124a318dc871524b818202d49294e8f8ab6108c1b180c1016a3a3c925838b07064944929c4391d0549463be80c1016a3f3421c8e72a4970d8c06080b508723a1a747c42306c6030405a836b06ee3a3c21c8e7c9d1f0dd41bb855b08460d8c3be80c1016a3f3421c8e8e8ab7108c1b180c1016a492c2ad8377249f10e46ad524d8de60a322adc42306c6030405a924c8aaf156c3068556a49b10e46a6524b86c61df42c7524988761912923ce55248b0dac725524386c647fa82fc15d20bd36369218d8d02b632f2921c15d02ae32aa920c6a7025148fe3128660a47b0a541198f5aa47719cc1b05239863a0ed279fc1791e7d48de05e802309b205323f6c05d052a08cc3f68f5aa46b1bcc14351a5a34a19125e4d2331796) (ReplayFast.packedGroup 6 0x3c407a836300ce30440b9812f07f20d5c1ff8c7310423dec63892510d521fbc408868b18c20ccc021880d18860f8c5e2412f80ce06843f48c1100d630d40e9812f052a31645dd806701ea0d8c6398365084631845ebc29910312eee0b9806b00ce30d4078823d188208b420cc0db1e7904be3f4817300ce03c405f80b500ba106409780cf01b62f14620822304d910660358067186a08b41198c4124aa31620e9c1d300ce106462680f507f206840348be501e230143f4817301ba108c805806700d22f940b9806b1856017401186cd1ee6065c119815502ae351c622441980ce074c0358c2b01ea106479a8c47189e0c645dd86b12486141c62a8c509777019c0e981a100d22f940788c0502e63dea20cc4190792068403381d306c622c45dd803b00d22f940788c0502e64084621441986c6030405a802700361062458c0c1016a40520e9c1d300de1fe20e9c0f506e201ac0e988b11c323ef48e18df6916303d41b5837506c6030405a8bd7116239325ebc363108b030405a83eb0869074e422867d0d4e19fc0d0803501ea0dd41b1806b00d201743f48bd71a7637446b88e1b0fde1f440b980f11cc20ffc18e81d297af0684034867d0d4e03d41b88dcf1ade2efe0b98b9f81e23dea0e9c1d30cd522c62848438909306047bd41d383a61cda422c67d0d4e03d41b581a100d235ac078812b1b911fbe013801b07be3aec264834c883310cc267834c8663085404642ed84b60c22134c26906fa0e0c74342699ce60e2473c40f58832068403580f51b9636fc3f78dc704d23d5c17682271b5a07b405a801b013a0d8c060884509a610cc424841d1bb90bb61f783f105d909a60348d6101e201ac6df803506c60174013801b197a021c066826911621a34046808f04260f245df8dad1f7a067433f866b1e620cc408a8dd708a20d32458c26900d23584078806b1b7e00d41b186a31ebe045484284511baa488411e82ed9bae0df46ee4269997a03340348d6101e201ac6df80bf017a02d401181551b1a052c16688b11baa05fc1198295210a3f8c35781ed0e1e36b41768301044209a2458c02322b11fbe20c80f500d636fc0f887f8853b16b432e40f58342106401a836300d601a43f788b1173e2f5c056817302ea35b46b38d7b1ad20df41c383891eee07c46ba8d7d1afe19f433f864b1e963cc49108451022a004c07a81d5053a209a5ebc419034201ac0348bd71c5235ec72080f11a952f5e20c81a101aa00d41b1806b00d20df421181970d9a1a043518bfd1eee359c5eb8e2297fb01a471f8d6917af4884078845102292e7e66b8b9f09a62ff25cfcbd7084610641c483871162068406a836300ba332c0b98b9f0616065c3668f5f205e1f425cfc363034210644588bd706fa0e243f78b9f070e332c078920f19b12e7e1b1806b187a2e7a665c0691995336606a803502e63e7c0ca82950d9a39b4351811508a248825ebc8b10fde10640d0806b00d239547148d7b01e2482c180830b17ae3e7a66bc7f311631fbc20c81a101aa02d4034801b02aa05740ab88b11af6335c6d081730136088c01180691af601ac7148e4119b207c47f191591cdd332e6be904d1afd30f68268e2c916306840aa841906fa0e2461e838702ba0d8c66d88b11995352e8128f7699b702f4011814d016a006c265809c99b3008c116823322b238f261ec15702aa02d400d8d8d1b3e0fc404e4bfd8fde487472a47ef86c6030405a87ef08712fa6078900a8fdf134c3f787f2977f006c81a47ef817a055401181a10fde3634263814c916333648268cda8fdf055405a801b09a2027220cc067034222c46358c0b08321fbc2848c688fdf13d4033806917d205cc0788f7b1ebe1b3405e80b501ba065c0aa815d02ae2efc8498bfc8833019c0348be90342302c0b980f11ef63d7c366836323fe31a406e8423032e05540ae8bbf01ba019c0348be902e603c47bd86ad00d630bc05a805d0036026c1118423083230f43f7822d0165310e0ae80cf011d22c6458845100ce115c62d8363244122c603380bd004622c46218bbf1a962ff40b4814c9a97352c0338c0b02ae1fca6a5c4d71021310e033806917d203c46a58bfd02f23f7c6214d4b8076019c0348be901e202f4011814d02aa045434f86a71ef605cc60548b1891201a4264848109ba13b43be88ab915612444584c438076056c08a48c18d461ada2c6c3cf011d0e3601d80cf20bd06861b180c1016a310c21c838d1182019c0d08c49188e0d9462641a191820e340d0858c978f3024607836518151636033846518b631a41bd8c6c88cb1fb4632836518e906860d084dd00d20e34460858d1e22310c1b1864b1d9e11945e34d47a2b22fe262ac0671892101406080bf0e620d8429a853f0baa3152621c38d1182310c7884d4180d618dc2ac4c438046006c28484cf09a604742c647ed86de310a2c6c06724562f6a220c28f02590e36788838d0a12490c1c6c38d07060df42208f11034213741b18e551a9a163474347e7852a1f3a2c6c64b00d2008c00d812108ca163424cc637090d117610a8090871b11044608f1106c6391c1c68e730712413473c438d918211040358e23071a07d43fc438d9182110478884171c8e122473c838d0c961ccc41387c50c8911063f6837706e20dac0d088c11e220d8c06080b51a8e11749238439080a)) (q (ReplayFast.packedGroup 6 0x187c5514dd78b7e455a6eac7850f7e3e3a6e8c0611eb5371e08888e89b8b19548744dbf8b5a194c31291929b5b16642d290ce9b43097487e4d9f8f7e18fa6c0d0bf0b3135fe30e8d709afb064c0af4d7b81f6048a6b8c6550b4e35c26aecd031aae13ec6ae4d7988b635de30482889aeb19648644d718a2243a26b7c6531adb189485e4d6b9f2219126b4c6250c522a1a6b3d1c5088e2a1a6b0c6530caa2b0a6a9c5612429352e06c90309a93033c8454d4782ee3e726a0c0e31ee934ee06c8f628ea3104c3a844af8ac212ba1a3c405068d0cc606d83308e5703643954cdb810e478a66cc06322b9335e06a8196999706048524b2f81b23a62462c5ad165d22ae2d388c48fdb105c455445d807a11721c5c3770fd90e161c2838a8b2b16f42ca4cbd82fa4782638c5a52231319e203916498c7034c82d4c598076427a62ac0d320e913ae0c184ea8fb301943ec47d780661f5a3e3c0590f8d0ed61fb83b48c4706243114c4583120a62621c03b188531062d39148987b15848a74c0985ce1eea5fec18f1fc12fee08090868fa301843e844bf831212fa23bc54708ed2fbe24e921097db0624846416b809e05aa5f5c2411d652f9e29f866897cb181425a4be38112430a5ebc415178b09140644bbb884213fa44cc21d11312cd63298657117d2cce31086590f6908760e0821c9663068c0f046e58dca3be43748621050e180c32e4b2f837e463a501c565037a16d48884a018476079a349c6930006004484a49bb80220d624d9c6150ab126c606b8668935b0c641ae45d1882609142cf85d08cd342a433449ab882a26a60c784f291ab015409148c586724522458c5a50b5e16b45a348118ae620422b4c5730ad215ec5c748ab86e209a2422c845166616ec59a48458b7e16f4597482b9056159c2be8a02905728142b58b309043039c137481984423bba40ac811165a15f450048118afe15ec515464980661922406c7ad0bd112fe08484be9007011c1d091da8fe70e7c8f547ef833a08cc0ea47e981c242423e3c2211f591f1606983fd0da51ea628f802e876b0c6c1e583b48ea3167c8b1473383561ea2339c50907d610c2324c0cd204d130e08484c302a5188e20886228c1b040479245cf8b9e18344d881bf136518360dd81bd1375173e4d489ad038226aa2e6c6370aa515b60c582fc8a33173406385ce89db16fc33187e30dfe1e5c14d86070a8112be287914f0b7e443a23bc60d0c2606b4232c23b03c5118e7da8142868f0224032817d0ce647ca0e9c31907f2420c3468f7106b1068607391fc81eb16cc295405d8a7e47c2012c06900ba009407a81a106ea0d8c1b88d8106d621146bc41a180d2019c5f6836d06ce2fac5f3922f0fdd017602e8069004a074c07a836303420dc41bb91ff209a360a0d0c067004a01a402e81d306c6490c0d08bea86630574198405d8a1201a4012806700ba2fac1b181d3034341345f7405d81ea009403481d306e20ddc6c1864b004a03d41bb806906e22f8c6c1402580ba074c07a81a106d60dc41bb8025068e496473e434786c6030405a84390a1201720d0c02500ba074c07a81a106c60d1c23284630951119605e80b500ce008c00d84d709aa13243f9814d013a48ca231c36300ce192c8ff8464868f01741a384a1104d0d1e012857b00ba12240d080f101ea133c40886450f7e1d4c1a3836507f20a4c27a8067102a13b463181811a910d1e02e84890af619143e28733099e20441c78337103d009602e81d324b20092149c43f08b1009602e8293093a074c02e82930c92009423b832f091201a440884a110321df426e8487087a11643a9877f0a050a4e1b1802700360d44012847700ba1224267881911aa1f1c3c18502804b11dc197805d091206840788363018202d400d802502e6200c27a84af0952209c46a87c51ef61ccc35686830526207c2bb838f006a035403881cb068e481a149c80300ba122425788d50f8e1e0c3e28733104e186c27a83630952118c0b98477065e03d406080b500d601a421984ff09ba101492984871a8218ec410882b0ada194c1c782931c6512be1b1805d004e006c906447786c6108c5eb4419833a47da1abd1390a050a66260814c84f705cc20c419f851e4472097c0cf20c101761ab81a1025e03d41b5803506ea03c4035805d0fd23a2c14c84cf09da204441588150c3e10fc32984590ea23bfc25784b107fe0c740bc8f7b0d521ac435a866b0e620d843158519033e182c6e2827b20310a661b180f506ea0dac14c8e7e86af0d8c06080b5087204bc07a837106d60dd41b18e7b244201a424080c1017a2032097c0f500ce04bc1b6836706ae317c23b87ef86c6030405e8069004e006c24087ef069a203626484f288ef03d4097836706da019c1ab847718bd0d5e0d0812f06ae03d23f7c0690902135426e877d1156122c24788c486af0d9c078836300d2019c24084dd1776133c276880d181205cc7bd86a90d623d7c34587310d9a0d5c3f7480d804e006c458880d246e0d325ddc8190efa1244413480d821a019c919816d0fe51fbe1b38363018202fc0358067185a1fbc410853f0baa319a3f7c0c1016a019c29a8361086a002418e83c9188631741f18bbc86af01a4240836706c602f40338027003602941ab882124a218dc40884830916065c0aa8157211a0d445fd412f8342) (ReplayFast.packedGroup 6 0x13345bc926694e313345bc861d0bd60ae44a08a7122fa29ec8458af494e3169c30e8671129e09d48d88a558382281a528c4d9210928ce26c8a5093db28f455c8a810b7a48ac3f2867713da095c7f185e91522157c8084a298aea471a50dd1a11189282e2c19010940f433c52045eb899a2de426c91db0bd6281c505899b1436171c55c8a710c4228a40dd82551d59286e2708b47152a18843c287010fc21e4c2de86609417476c5bc8b7514be2dc459e8aa70c424872503cb1f16422c4458c91bd0c422a3a4f0c1c104aa0862455c3b31ae117ae26c91db099a2de458985eb1156499c491861d0cba1ba474b893c915718748ed8b791156295453d83b323760ce426b8a5c915718748ed8b7904b622ac5a8842121fa15d451948ab8c3a2de48ed87b50f1a14444f081c1118a282c45584d72231278654c83b31ae2135c54945eb899a136458991db16f22c6c30e89e10c3a096c2f58b3f0842286c87e45eb8c3a1e143d5825b0b7a17ac2f484210aea281a58dc4cd13152c4e8ed8b791626499c4ad4b1396262c6c59183b31ae2135c58b526d88420d5a935c5bd222f138430f878523061f8488b52698a2216f42cb49e19472298428887b50f1a23144f04e9783823a5a932c25d24c949862668b7923464984933c61d0a2216f48c152658aea17a2931c61d0cba1ba474b5119954a2da488c8575142d498626691a30c3a2de43da878d134a250428888c512210bb63c2871505d9468e2d291a2a4bf14442cb525d837a23da3d9c7b30bdd496e3d685ee885b07442a04427884e10b28d9c1c1236548be917914ca4b3248c84f894ca4ab108487e5253858646b2928c6550c3e3b5c45543d7883e0f5a927c04f0241491e0628432a28716c42b385bf22850cb6225832ca4873cc439445eb84b617aa91bceff096148ce00f8029024148be3b487550525096612c824f0165198633085f90b2d48ae2de862d0cc1488632986551735487612d84210b7a17aa90ac4110781484e6b78aaca3b313842de91d8a42309d476a45fd94f209f416e82df1e0e17f414381bb14612ba6310905b1ade2ba2865c239062104fe09f86b9003110ee21d86429e033ad48a64a9395262a6c55083b31e012dbe32b865516dd2de632a8b78a17b432c37d82870c0617f485e4fa9887e3ea2907c603050d123e246848f12c9450e12b9142a41b13843c044ed8c5a13b2405c99112d2122c4c04025804a202a578c6250c52189c57852079586138455451ff8c361e128fbc4210bcd47c630d8d6a85070a0c142802e9dab188476a50cb8f92432a8f1c1151e66065a753c7011dfe3a9a8f0c323078146f61d991bc8b8f0ecc2ca45178a2e171c2cb51db8b4a29428ecc67b247d38b61d98e2ca287450c7c751bd8caa1c0477f87b50f3646f4302859aa39711247774b798ca6195c5bc4a1b8aea286a8e2c1bb2125416e314905aa3871e1438a8308a353468c5348b7f171207042b88625231d2b8e2218ae2a34716c42d68a70a32718943148af49c5338a42fb86032345463e7c791899d621efc3039234a30317f4909508b8382422a8beca7b0b6a2e527c8c6210d821b1c77c865d0c060a22571c49d1f21298e531909f15c5459677c91caa2c707048a4515d8c72147c30c4eed9dda0b72714c61b1c51455e30d914515dd431e30d90c6a29f06f44f94e29a0b619c42fe8e28a1cf3c4c09d90e6a2931884845513985ce3ada88cc62116c243a452e510fa3521e3a86cc2750f6e436287dc1bd1d6143e624690be9a3f342468f853f1a2543a60e09030a1c7462423042b984fa0bc431a82c10e660ae2867c1bf13d1432631a82c10571430e8d0828ca17f194c312905aa17315e450b50a98c3e45f2852c193126d427e0e0909384ea0a1a848c457188135c630f8d7099db33b432e508d83820a32842c5a72109422e87d865ca10f09f417882dc94a3421c2da85b314a1421e53885b7168d42162d585a9149d35e624681111af1420e028809ca0eb064c7fd50618f1e1e4437d875920c20a2a793c48d1af33c9c6bc50618c12117a2b7c6270ade438a82fc6f90df61d6432e860108bd35de6bb845ea0b7188485e504ba1f211824f7cab90af227ba81ac3a5009a0eb2818c6550a22169c817ced70a59409e31b8618a04b064c4c65021931a12444b34efd9dfa12d280ac61b0c3a2aea805c0290056084406383c69f83030c0628fc09eaf16b47ab5003805600840904fe3884615fc2f3442d885a03227f0c62d05ce198a7efc63708fd3ed631b855c9f3b12847c8c63308fd3dde32c86212301371678190b497cb2f942f985f50b36476425a4be58e02371477f8be49e032a6c7808aa09d17189424690b91d1538f671e87e29eeb0614080814c9af3190c3df86f30ea635e27b1c60908b53d6e244918a9bab194c6ea4f019e022a927abc5711ad52f763c286710f7e3be45ee86409e6b143c2b085ad23093c4687c845e9e0b1eac2f348018c562002780c595153930f661e85e903d61502777c633094611fa767cef905193ace76583a69d4704444794e99865200ac3198487065609f409c4e8b887e46f273fc02f050a39e622686189cdf10fc85a8f0108b139b608888e29cc304d4726c44d0215391e2bc90029c8300840e54e3fa1863c147c247dd8fba190a71ec7c11f1d38b63298dac9c533be41444e238c36)))) (q (q (ReplayFast.packedGroup 6 0x28360fb81eb1855281e6298e3b03e2387a4f7c63b089a0a0430c49ed8c4235d24f5ce0b240a30ea349c0650d2527a602b812093c72be41748ace93c304dc87749238e66382c0fa8c3a9157465c7c748758c32040c24148738c96392a431c41f0f411ede2d7865c8f5349343d547a18b5e43f2399c1f303fa30aa33dc25d0f5d198630f90b50b5e3ad2013ce3d247d006e00d802700ce0d4c1d346499cee0a1a321c48320e211fa316c3ad206a3b2a2fec2150c9116ae8b685248b2702e405b82fc8aab29dc0e08abe860b0b9c1824273867209ca28ac1bd141110be3c48f04885318c42538f1486770b9c33d8dd684e70cdc59341b3885e10a4064413f827e263409f899709ae0cec8d1827d04e606cc30d8655027e14542668555091a47645a945558caa15542d584e1087e189430d86550c863a2c3df87bd0f3a1edc75085930cc116ae54f905b15b5155632a8a5f0b56155228acb61091a14522aacae120b62a9a28ac65514ea16ac8ab433b836604fc19d84cd0a2a186c4c2899b09aa46f44b845158b56247a19dc1b3027e133419d85ab14b229d452f848d087e189427089e08677195410c861b1ada186c55e8a75217a06ec5164219891a25ea0d9c13f04322e5c5398abb0c4216ac0d984cd16e646f426a8b48827f04fc19d8ab104321ea219dc4d70a2a0cec09f862d04fa155409f891c8aab169c32a88ab22c62b6228ac1b3027e18b413e8a3b14fe18a42fe433b836604fc316827d0676169c32a8ae886771ccc0d9413f89ae1554316827d036604fc2468aa113da2b745b48a5b0ca6458a09fc62d04fa06cc2aa91930c3a05541668873099a2de43d08a6114f621944318a5b148a10fc2708a510c86144c28a87bf0f7a1d4c3b38ea10526116c7d48f130676043c09f47a196f216d48b187a115e921ce316827d036615548c982730c3a0554166887510e62b0c51f8aa11ac216d42668aa9240e10fc4f78d670f7e1ef43a987670f6e43d4750845b1f52144c28a833b1e2603cc09fc17b027d1f762d392688e6718b413e85a70caa18746b687328f5346a45c346f18caa3a9a316c4d70c5919968c0852c8c8b18dc30c851d8a3a1ea2316c6450c5a199453481c10b6a06cc5c48625231e15e451146658cca14442d381b30c8a18b437886251c8e1f744f188ab8b4e195430e81c10ce23be43c58a328fbb391c50746f18b4e195430e8b5b14da19c477c878b1521199631686450366169c33285a7217d199630e8a8314d919163168ab10c5a28ec32286650c4a17f62fe89ea8ccb18b455a46458c5a0864559462d8c5a1bc445586450fba138449186250cae18742da86648fbb2694322c62d0fba123445586f10c8a13844f484d7123527a631285a70cae1874332c1c10cca19c43ea82df1df21db416e8287027612c630484b093c3190c3df87bd0ece3a8487384b08bfb14442d385fc915724f42aac4d70b4e1bc432b92670aa91f7637886570c5a18747ab479f8c4a1f72399d145150d1bc626b862d0aaa133439986f10c4a16d43d0848d0f3e2d523d0c5b50c3a35ba3cfc5111c8e2832399c61d14722a6c2da848d24251bc65308a570b4e43e2322c4d70aa918b626b81b28b2f016480d45558366155431689a5091a1bc42cb8a070c891bc6246861b0ae243a48a786448c5b169c8be45558aaa06ca2fec57921f5165e2bc89e88aab186c52e8b69154a42e487441b3836608649108b9717022d7c5c98a730b5613349358b72836708640d98a6b156607045c38511171629e430e922120621c042af87930a2e2e1439985970b72155a0d9c1b3043224920d9ca99036609f4139821914f2187491085552366086453c861d24422b0454285110c5a1334555843f0f421e7c934455584e6187491091b3158906ce0d98a99043229e430e9221099a269c2aa8b7709c21e1438087e11dfe3ea409d908705ba2bcc16f87ba8aab086453c8a93134d06ce10c8925099a086454c8a790c3a488432e86fb036609f4538861d0cba1bec26c86f08367086453c861d24422a643808eff0cba1bec3c287e1099a06cc5cd8ac116ee427c2708fa915e604ec2fe41b38c3a08649108a7915321c043c98eff0cba1bec26689e10a2e22ac26c86f116822a5c5a691171f5243a431c85b902761ccc2af855503663bb2455c61d237a49440e08aaa8de3298c45586f093c329e430e92210cba1ba45628b2514f2278451a4a798b6a169c53c4a9984322d9c4f68b6b152748849334a918c3a16d40e0908d212242f2547cf990849173630a85cc9507070485e4a719582427c5794a638b6a187455586f514c51bc654b909f15ad1916378864494a318a486c4a339882115c14649ed8b6a169c52d46f19d5e4652373c75b08bd17ae91b86f085731e443708e94843317ac10c8b7f09b22d0c2668b8316da2abc3108e2c843327b415c85eb24c22ac45348ae704ea07042da82870dee1b9c10c8257144527b626685eb24c22c745348ab116de07042da92628bd728cc4cb8a330bd60ae452884cd09ae27b44cd86550c421e143f0898509c249ac9158ada93db2af455384e113d928ce2f584cd16f229c45418a8f1466187415c86711df24962547c5a724cd2a0e53884cd16f218742f582b9151e2aa49038a83146618b433282df1522135c5504a918e023bfc7d4813b21963bea547c5a714e2) (q (ReplayFast.packedGroup 6 0x236c0888912a143451c6a24d55a14235541e78c92a1430f541e58c90a13f0c648904ea382e604b23e5c0cd0f95048e02781229bf323dc481811111b1379e16590ec98533cf457a8c1b802a0d62503ca071bf2387c0f68c52940f281c0fa81ef1835281e6f481fb1855248e4918a06984f3a8c4a04c1983de07d46134c17920e23f40c988d8910322046148de7182e22046148de718312c060748ace94f30b9c53c4adf95be2c041708b16a13318cc24e864c985322040fc81fb03de30a260bc1f3182d31961b8836518c942560738084896f039c04143e587ca12dc7574fbb85c63eea848c443204d140e2108502a11b044476a42698abe0ddc134508ba33633a2842ccb51b0a056c67a4de783ea07f40fd8de6a1033dc45b74d8d82b632da678cd8d19e126ce30889b2a0cb320c2938c8c9ff305640cb47d98fb23fe465e4df5889213122bcc5791be92a8e071809c8acf186c2b387ae8ceb088c33a4a97952e2a8a82dc92920a7251408888de952f0ce454b5051a46a181c29746798c5219e4849504b80b2414c1a850478c0e0a1a732ce6500e540d6393875ca063051c8434edb8b5a14cc3c886fb241e3b6a6dfc94111ee36fc49c4ffd9ffa2dba332c5b50cc9408e3458c4280ef3ff403b501b8ec61b4280ac4f5086d4006393871e9fef0fb48574fe381a62dbc1e692229fa7036436b4fcf927e07044cc4b558ac22d8a3f2c7e5170529b60218b54885b18bc21646df8dbe29b27ddc6591d6d0ca619484bd078d19960e0866490e739f44398e7a9b3f43d46cf4e0f803e411a6fac1bf0cc937b692d8532984b112454948819bda22046124ded9bda07c40f68df49bdb37b40fb8e0e93bf09744ef4f6f89f60662375ce8103ee1baa7b5c4e1247d16de0ae803b019e02342db8c429eaf03c40b991e29ea30c6c1db91e9067d2b060238ac09e2718a48c84ca58c3e18844994abb9e262aec65247818ac216fc31587809e2705746524ca382ba055c6514be7880e2f9a783c03906360f3c7dd80cd00e9362e0ba80dd0d392f9632a8be49b130cd407a4cff8c3e1e1265dccff02b6055c65d4cff995205746c54cf199e2323a67ecceb190933be677815919f933c667f815919e133ae675815919ed2ba66468c85191e101c0ce831906ce2ba2652ccb902ae329255dc15b1b11289e5138f07145615845174a81837606f455d4a278afa15c42b38a26946f28dc54081bb148528de0df81bd146d3c1e2ba856b171d3a0601b8e809e0b07f403c4efb806e01ca376c6cf0dd9001e0f880069ddb079c0f182ad03593b960d38f9a9d7b45b41064eb5882213048f24eaf88224792756c171167d3a9e0b98b3e9d2f0dd41bb8d5e9d2b06ac2a581e28dd71bac1314e8f845e3d0a745c5470c313a060fb80709cf31b3c0cd4e659cca1a0a73bc2330e6d39963b084929c8f00cc0394e45816e031421a4e3d8816478271dc01d00560d3a71cc1731fee04a2716c19d03ad388e39286909bab03a48404d758096072a6b8c18d1d7935be06e90509adb06ac12081e09ad72e140f38105018604e26b3c0491dc9358602481209aa31cbc1ad81cf8022005c0e74c7992be264c0c988f298c708fc7ee848498b30db48324c418646485261ec40907fa13fa332cc3d0bf2199261ed1890c81073602c9001039930ee20883be8ee713940a086b50ee51f9658382e915c91e663cc87e4973711342414b978c3637525c9c05915352e2e1f191069713129c32649b1845a26c25c3c05f1f9d2e160d681e4970300d4079815701aa050455c807296ff06045cf4b77880a47ca5b9c3f923e52dc612080c896df0ffc18e835896db03cc0b8814096d713e40bb8cd696d3040462246a1806a1a825b3c18102512d5618c836708ae0cf23e8cc4321421f425a9c59f1fa92d46072840b07c6027401083be969b0ec42d14b478b3e0f025a0c111233d2cfe06a81951efe01ca59ec36b1cf92c96251914a8fc71e7459147978a1e16b43f087e30fca1e243cb8677187912be31584ae866300ec198472b87f21caa56cc63315b12c8e2d3925e963f167c7e9445d8b4e4722068c0d108b92c760678c589637188480a4673872619ca58cc1571ea10bbe11b82ee9627018c91e4af982ea426257ac0611d1d2bce29f91671ede0762574c53f1ed6017236bc37d007201ca003c6d70d0601c400381d695cf1cac1b886ad02560054002909495c3187c8254add8c3a45e256cc4a10c992b3e024807e8f7713843dd4ac7809a020253fc38518c229fc63c4ac5826a120a561c401095a48e2307c60f0c22042a560c0e1013d2ae635a867e956b154430c4ab3881610ca2acc6390ab12ac655484f28b0316046b545f19d4217c47834aaf8c6e39e2555c44923a12aa605b9246954f00fc6314aa1830e054a54dc323005d2a667bd800d0e6d2a4e19483be9523313c71c81f11c352a1e3108e22950b091c0f14a839aa2301253fc36918d529ee31c8a3f0c3129e61718ac694ef00d40394a7182e63cf24f5c9eb183648146f44a6d837607fa534c2bd020a1862531c18f0901298605c80b705f5297e15284829447288c7324a5b86de0e246244a578c7639e251fc27f147d29460299022941b11d430c49eb941a27aa522c40f086528fe140802e947710342194a398492078a51ac963091a2592519c0631d01288e734865f1c89) (ReplayFast.packedGroup 6 0x326c63e807b06fe321c06d8dd105df43e4645407b816e01ea05ec131051e01bc64d8c7d016e030c64782ef0a6a078c00f80bd00fd079e63e81e719011aae1ba8c8e80df01bc35541e780de079c64d86ab83561aaa227d12d1ef5079e5d980d502de403c90981e70006001401b8f79190608c42279153190d079e037921301aa05bc0f38071001a45c20f3c05f00de05bc06a92131fd63d5463f8237030e322a098c0b7018647ea037c0b7018601bc8fd91811ada01bc098853503ce152c64d8c8f05df02dc7608c8d051e32048a58407063203741b28dd106b6322c3968187031e1ab48968b67192d079e0ee812719320dfc64381f91aea320a098c0b7018601ec0f140bd99020e8c76083a1192a32346478c931d463b745b9406f81862ecc037916b03ce320c8c98c7d19120a9c7b3406f85de32645d985350a96153464d8c8f080e01bc63e8c8101aa425c6468d6d017a07748c982b10262449c641406f85de32642a58c9b191e101c5d9806f176602dc06181e10346320c0fb8c8704de2ecc64481f7190e0c2c7b3cf67190101be6478c9b0a6a05bc147812d0d621cc41af836100de004400a8f79046e43ea177cbb3018607ec6418c8916620aac15382ee8d57030c0f1854b1932323c0f0828f0a6a05bc05b921520ca2ecc1bb9221192e101488b8c7d0d560d7a910c18d031e0bbe63e82ef1901419664c8ecb1e46012c8328908a42b323c06181e30a96326464a837303c20a3c29a80b714c6485464b818d18fa32041778ea31d961ac40268731135a323290acc8f018607842029215026e31f2531c18b14c548762028c8ea42b05bc06181e303c214d42a5828f191e326409683730d621cc41af520796ee13a489ac7770e59403e2038c8e9ecf484c1778c99176603546458f67193637446474f678a9645d26e8c16f046e101c57a8dd11e7300441b086978a6a45d2227c2ef19322ecc06a80c3034645ac64785350a96326c203909722523232177cbb301aa322c0b780c3017a0bbc64d86971ece07ec6418c8903462cc48b782ad05460a3c29a854f191e18641bb9207192e062463f912d1e9e3ce435886ad191a1cc4341912700e6113c00487cd06b6324c1ff91349ecf484c5d980d502de3d9c6418037238e01c27b3cbb301aa322c6478377240e01e464b867d03122fae3538f4f18fd1a5e1778c9b17660354645816f0186321c0fe820f051e3d9c38786ef213a403c166821317d5083e5d981fd19160c0c11780d51662320c01b86eb042606ac74d820f191e14d42cf90ab19210bbe8f08bb301aa1a5c63f8189192e322c17781fb1906481c64742ef85de484e1478d6c85df322c64b80d502de3d9c38782eea40f03540b780b701860ddc2028693045e321c902c22104d91a5e902816f176602246478537080e0ddc337869703f6068c641469781ee02240b780c30d2d48160618bb3014608dc1188c8b190e06ac0c5818718fa31fc8a98c83006e07ec7f591f9851e07828a9cf1905ee454a03bc53706ee01dc1af51f381b22e1a8ecd12121f743ec64551d1835635b488b837ea24308bc11b8c87193603ac2078fee86ff039c11d81e306fe3b2a355d1d90e590dfe31c8c7d1902474464c80210062012c026906506fe323464c8c9306f632040738c8f07f20c6489087290e5a1c843bb833f079235548fc9215078a325c25586aa86ff01346468535190232641478dd5192a0dfc6478ea31dba26b28f4c3f706360eda8f1c3f90e963dc48f951e18bbe321a8edc17f00c20a544038f731ef21b5400981da900f00340078806a3b31ab40964e2d83da38b28e8c17302ea0ace63e82b31915472688e8c92a38f3cdc7dc51bd827231f28ddc177190146ce1238029020e46cc30c8a570c6e07a28d9c029048e153c87c81e8a36316441084a998e961d1c7af8a98a3531cec64751a780ce039c06451a386e20dd464985071929466e16681550295465e0ba822f0e6d465663f82cd02953fd61168ff5190d464e0f6919199120aac6425127864e449a8c0cc89055631f2890c35b224214d429d8c9b190a01ec51c51238bca326239dd17d01ba0c7403283f70116019c8c08c871d2a420439d8f7302ea05dc0b981711916325c63e912318fd463e23c8c94a2470fdc2f08c9b1d9a448c2c883b909563dd48c4c4d313554606844914701ba0fdc0d08c9518b242043a54e95845608b41188c851d2a326a8bec365191a01341b18080a2f30d6c29d8c98a2c717846435157861632228a5cc930742020a8a2c0671fe144762f28c86a233036403a511785563222883c40706bd0ca62088328a1f735b487cc2a7191143d614790efa23a31fa874c10122b1439e7b285df193143660f981eb03e232646418bb30bc23d9464950cf8a7e101c7b886d506b6005c02e40df81be08d40f890cb86e22f9a71ec3df1c7942fe1ef8c8ca17b05cc0b88c7d18fe13645b450b9831604e423c801d192a0db41ba837319262ecc7638c9898c331846404c738bc2326a630c17117f631fa51ac1ef1f7e320a405c53f0632101c1b045458a921512248c49118c20dc473d449186ca0dac639448f901628d4247849112f12aee55d91a693ef285c17189f696432c541718afe95f72bbc59082e116192b4685c8ad105d22bea85cc2e705c62b2a223c44715dd309e06a81949237309c4c148db9236))) (q (q (ReplayFast.packedGroup 6 0xa431f860a83e701bc0f981f5190e469c5d9463f94d21674813460b8baa0a4214bc02300de032c03d80c9081e324a148c10118fe1aec642802300de326c14880cb00f60324649840d0816323c64b8c91095a0a5a275c59114d10a5e8b3913509d50a4664d810118fe05ec35d8c8500c602240548ba117462ad4807869b1ee63cac7b88c8f0a7e202c6338361191a0d8c00b8321063e076c14b8291158e32243058bb30f7a0dd41bb863f192a3264325899e956b18dc08082df020a040c01486190a3629a616e82108d77445c35d4a5787720b348d849ef8156326c2038535011218dc30c854719320ddc630866e9033324c07580e9190e2ecc1bb8f04856f00a40f140a9815220641778281056e08dc64d859d14ad2066054822b0d7700a40f042b7815208ac01481e101520adc64d823705dd153e1b8917d17650be66658c7c856f08ac01482110456008c054802b003a00a4141844d03c602ae2a78ab4815308ac6428235193602a42e98c850466322c05582d90056008c00e8283046a326c014859d056e325c2268e7f08fa042a15bcc85046a326c2cf8c910466322c05582d918fe0b340118c810c1a324c05880ad01de13ec2568cbd24ae1aea055cc85045a321c037822b015208cc6458023019208d464d802904223bd42ce826713de0be2054c023190a1834649822d190e08cc64582351936028c11580ef005201bc20a8c9701520bfc17d8211051e0a0464083010616167427d8a69056e38e463e40a9846a326c2098c91191e0c7420a8c9700461834649822d190e08cc64580b1015602a4077802b003a0b3414182d918fe12b465e86b70d763dc439e83b9076a16446468819190606743368037176642248be91788c1b08d464d806f081e3fd22b6c22b00de18341548f2518fe03bc64783710ada32445b787290d6a1d4683d8cbc8adb3c9401582a904561d44643830b0ad91d46118875119353d960bf806100f619f43938127001a005439b8233045e321464390fb17663d948ba50fb835645d46b6854b06fd40fe0bf8f67238e01ec7c0c07306e2323a7b3c17f0012001401b812919061ac48b787311ecb14d43e68c8e9d4708e47b3434789f605dc64783f9068e14dc64c83a3192a16fc903434789f605dc26e8c8f06320fe41b1807b00de0d6c39687770bba32641d18c95240e13942e2865f09560d1c6458c7f09020b647904a3580de104451a8af580ce039c7f84a35946a326c6478c8d17662bd429a853f22ea321257ac3f900f6425a51acc8f191a01bc208823f234e2ecc1fc807b0ba214d484b49ad895613923f7c3a101d6020a36dc23f1f01113e0f581f319063d9464c41e79902062e06a807282df2bd41ac413181d2020a03dc0dd190101be647806f190a01ec63e818b191608cc0b7818518fe02240988c9319020374031844f17660dc41fc8f731ee2031406181e6889f113c3f7456786ca418a227c13119260fe403d8c7d030a31fc044816f00de32140318c8101ba062c64582331ee63dc406280c306c6079e1af8c670a6a175464d407b8262324c64080dd07f201bc642806302de02dc5738bb3089e322c0c38c7f0112079c03d8f731ee20d7c1b1808280f7079c0988c931902113c645818f192e13ec1fc80dd15ce2ecc03d8c9500de32140628235045a326c643856706c60e641af8c8d1ee21d2c2128b531aa9159e0988c9319020fe406e8ae7096e2eca0f3c131192632041fc80dd15ce2ecc03d8c9500de321405b81e6889f04c46498c8107f203745738bb300f632540378c85016e08cc8ed81e78a7647f464c407b990204c4649836d07f201bc642806302de2e8c06e84fd00f61ac47af87310e9e1d8c1ac835f18ce109424b80110b5e3dcc1168566826301bc642844f176643ec64c81e7190e28d464089ad0d621b6c63e807b80de3214751807b02611b6e0f38c87089e2ecc36d90fb193201bc642818b1f7e322c6418233033a454c0eb46db8db626b6398914b21f632642278bb300de32141b18395191e323429d89ac83cf43ec64c844f176632040378c8502de07cc11680db22960d8c1ca8c8f191a14ec18c8d51207e079a8a9c53b191d452e22787ef176543ee2278bb320ff0e843f7c0b70105113e647844f1916061c63f8089190203540c78c97031631f4896806f190a05bc0618405109228cc3568c870d063ef47b38c82889f113c64c806f190a05bc06280b7018608cc3f78c7d030a063463f8c971902022406a90fb190e454c83f86c9229541fe0378c8500c605bc83f5153860241f287dc7ef18fa320406a818d192e113c64c816f018a02dc18190fb2297066c27a84f908720e7464a50fb8fde31f464080d5030a31fc044818d192e01bc642823300c605bc364907fa43a1cda832c5b1230d1fbe0378c85052a05bc096806f190a030c3578f2b0fde07b40f890648fdf01bc642829502de030c42887ef01ae41966418c871ecf088483f444f889e374606a8c80889f113c0378c8503ea05bc647853b06ee35441198c8b00f63cdc03c4d75a2da0842227c06f190a07d42274b7387be10d2227c0a5089e487464b444f80de32140b7818d031e31f44288c8a83cf02c40378c850a7610140ec8c97031a063c63e8131852a322a05ec0db190101ee0b7818b030e113c63e406f9ada445c0f38c8f017a04c41478c8100de) (ReplayFast.packedGroup 6 0xd7c39686ad03c20a3c8ee82ee848f017463f8109020a00ac00e8023005207840f18a7b0a8e0dfc8b141f382f2325c0e7810518fa008c0378c93081a3204064817301d22ecc0bc8c9700ba31fc647810518fa02a40778f3d0d26022c1b58c91191a130475d41cf804601bc065807b019210346494179805205e464281cf048e47e40bc8c85039e091c0828c7d0302323c02e8c7f0212041c05480ef00522d9c358873103e63de4045801119220d8416c853512fe07a42d082b50c3107ce01481f2839f05e46428029039e0a5c05e8c87047607ce0f9853503c50a5e14b8c8f01de041463e81cf16ce1ac43988179190a060402e8c7f020e02a40148f7900220d84120853521da07a214bcc8f01de041463e81cf16ce1ac43988179190a060405482971e723de214bc05d18fe042405e8c8704763bb429a81f2839f05e4642828f020a137402e8c7f021200a424c81e482f3041463e8179052a0a5c6454179839e321c6478179193614fc11c810518fa060405480ef03e6201c7bc4297839e321c11c806f051e0bf46444179839e321c11f81790293017463f802b0052022c0a48c9082f3073c643823f052e05e20e7c10518fa060405480ef017a32041dc8c9b1e7a00a40458c91039e11962cf8fd0877302f40828c7d0302323c05482838a7e436408541cf80ba31fc0828c7d01de0b3416c8c8b052a2d9c385909c8293104c2cf821102920f1a0bcc10518fa02a40c080ef1e79042e39781cf06c101762a98c87017a119402e8c9b191e042c1ff8b531921042e0858c8b0772008c0378105027600ac00e8179051e0bfc1418e4c82f302240828c7d02f2154c64380bd0989042e2a9810b190d154e02e8c9b020a31f40448c8f0152008c037823f052e119406480eb19260fe479f446580ba326c0828c7d02f20224647806101520fd4209840f0d3a32446498731063a153c1ac410b877202f40858c85020a31f43ed8c8f020a31f4011806f07ea0fe40648c9301d22ecc3f38c8087730aa402ec10b190a041463e805d0772321c05e8465052a090e1218c8a877308e402ecc8f0216321429f810518fa03bc011806f07720174065807b017a07cc0648c93190e0a54206840b1916322464b8c91061640cc3ec405d991e101c0858c850a7e041463e817901120184054869b0d3a3cac3988553190e436402e4553820a31f40858c8508ca322414a8c8b077201bc17e454d9fb23242232c553191d0ee664784070216321429f810518fa05e404480a901de0a3c7bc81f3991e041463e80ef004601bc065807b0192324c206840b192e332c648410b8052042c0f980bd08ca321a0f9c13b021607cc01483b90a9907ce64781050052101c64d824903e607a2085c0290216091c87c81e08217042c64c85d300f602f46498c870fde1cf22e9c10b1932152c9098c8f1936154e203854d820a31f40448179098b03bc0548f78821704ec647810518fa008c037855f0216092414b84c507ea0fe40648c93103203ac0748c810cfa321c3538f4f051e083a262c1050276157c0858249052e31f40bc808900c202a405986ad098a3d3a085c60f0b9a154c309810a85fb0c2c17e44eb82e63202262c02923f10ee614781e483e70a04726410583e60414154c245193504160f98105052308e46434105991e0a4464280bd05522ecc0148103020a0ee4644810118fe040c08280a900520aac4f781e4877307f464c8c89055607942a68e8a855307cc05c906e8523436405e8291192e10241548063020231fc04480a91ee63dc434d8f2b191e14fc02ed20100b90a4680780bd003a0a445d985df0bc232647638c9285230aa4031810118fe02240548f73191e0a4486742a9820213ac63f429186ea463a0f9cc8f0522326c0f9802300de0ee406480cb0d7632140808c7f011202a429f8407190205c4397920285230ee42ea82a90b3e324429a8291191d0aa61dc85d2852307cc011806f07720324065829119161aec642810118fe02a407783ff0552325c26284eb82e23202262c0891eb2354414790b88553018c044817d1eb202cc14786b90ea107ce011806f077203241488c8b0d7632140f98c9b21b2321c64482a90616164a0f9c6bb190a0ee40f98c99020a040c2a285d487730ee41488c8b0d763214080810500f60a5c6498c9b081a102c26284eb0c7e1cf66e88bb28c7f31fc03d8c93081632442068c97095a326c64080db190e18fc3f785568c7f3214647853f143113ae86c8c87047a32221dcc29119160ee464482a918c10ee61fa80bb0522322c35d8c8500c6040463f808901520074059869b1ee61a7435c8f2b1ee21cf42758c9b0772102c6478c930a7e18fc00b805d21b2321c8ab826e8c7f0fd405d835b0f9a18fa1dcc10118fe022405483f50d76321403180b30d721a7439e84eb19363dcc7b880bb01de00740148c91077208441668cbd192e10346478c930a7e0c747ec835b0c7f2ecc1b1807e8773324464d83f5011202a4031869d0e7a3dcc7b88591077212b464b840d191e324c29f831d06b6107c1db43b987ea0ee418e8c8e8c1707d403c44eb87ea03bc01484150826323c64b8c91095a32f418e8a5685231aec6428063020231fc0448103015200a416f817b05220a5c30583f5082a104c34e8c8f192e324439e84ad063a13ac1dc460b8522040416f81050206)) (q (ReplayFast.packedGroup 6 0x764835810483b3323c0f48363017e1a5c64281d9192601ec29a8067176614fc64d85d10442324464181ed006e3ff403a41e9817e14d42c48c9883b3050c082cc9b0a7e323a05fc067176602fc29a82b303d232140ec916f048e320c01b8c8f0a6e0ddc64d8075082619f40828c9083d3454c05fcc8903d20ab405f8fb0855b019c5d9806b190a07d40348dd118fa322c0bf885083d3019c5d9802300de07a40fa81fb190a320c6448fef1e32068c15683f5054637448938c8d212e323a0f4c1e90abe0bbc2ab82ef03d2157c0338bb300de3fbc1fa8c8f0b9a0bfc649840b081a47646488c97068e3c646418dd105f10d1e0338bb301160ddc0f98dd10cdd0bfe0338bb306ee008c03d82f919063c640d18639224e323411e80390e621a1c88c42ef80ce2ecc1778c8503b245bc6418247191e0be60338bb306ee00dc1fa90a685df07a464d8067176608d439e8c8f080e0ad61bb8668848f019c39e41e980ce2ecc037805d047e324c064807b0712104c6478c911fb21cc43438247056642ac01b8c8322de07a464242b380ce2ecc0fa81fb190a45bc641424780de017464980671766104c6488c8f1fb21cc43438415192e0e2403d81e9190a154403980671766008c0028039006e32346418f190346449c14782b105f107a6033860b1765019e1598535056a019c17f8c8680cf0ad40f48c9b00ce01bc1a3824722450ace1238c990566323c1238c9905de321429d81e91936019c03782ff190e17941a3cc93081e2f1217fcc8f03d2326c1238c991902019c037805d047e0a4464980c9192201ec1fc836f082a0c7464b835b09f63dc43a58425228e0bf60268eca85df07a464d81ab14710ad61238c990567039c07491c883d3091c64c81e9192601f46ea8c950566321415a8c8303de2ba215ac1e9192603a487382b5190d0ade64182b584724812159d1750b72091c2ab8c9923a2478214bc2311ee507a612381e8839f073c0a54247991e32041238c7d052e324c03d82b3190e3a541218c9507460fe40b982b7056a30a215bc2b3190e3a541238c7d052e324c1fc8c8102e601ec1218c95074600440b782b586ca2b1c646424387f205cc1b68243002230a2121c36d04850ace15982b519350ace14b8c93190201bc14882b2856b12dc8448c8d052e324c6408c8f068e1cec64b8a351921091e1238c93052f0e8409842479902008c037824702ee05d40b88c97191631fc23e8c8f0e76324420890bd09820efc0a982d70655091e0378247190e039c15a8297192e10448a242b599020ace8d48c90852f091c643806f0522326c1238c87211232340738c81068e020a148c413047e469a123cc8f048e3234124c04d20b1091e1fc8e95190201ec1b28319049211e464b84fb048d092618c836519020fe474a807b192a13f4123cc8900ca3204011806f02723c941478c8b06b20c0c3968f710d9e1c347b98199213a02240aa9194848705cc0b7423d87f20d94816420f991e3214116806500f60fd42f08c9b082610546488c9701160c742a791bb1e9107ce0c08183056507a62ee8c9883b301bc0d98fee839f0b3484e41b3940203ac649817999120a3c15582a718fa40fc6454149806e079a0a1cc991912073c0a18c95073a41320a1cc99191e14d40a480e91766050c643840f036632140f8822d190202f42dc841717422e8c3558079136219f4342921d1e961bbc0bc8c9703b20c04181828f17fa322a0e7c149081e1de20d9c0b90a9617520a4c143190e0524207806f048a1fe40644179a0ca098a0a4c40f00de052464281f1089e2eca0a4c24923a9050e64c840f01d6050c095854b190a1fbc5d9853506c60e4c6468039191208f46408c8b031608cc33e8ea31e9638b46414143881e1212095cbe1086904163938b6e815305dc8b0405d81d61b6a003c007191e0ffc64880b507ea14141f08436800f01bc003823f1f91001e6408bb3190e017405280af07ea001c64280a919160c0c095828f020a13d42838e390336175400286cd0a961a046478e97031504161478c811766017405783f500de13cc082863b095611248968c7f1f7206b435486b502860b34108859d15560a8c644412b976601741078c990a963a6a054cc811766001c642805d015204ac082c623020904ae037805d225a31fc09582cd21f20bfa054c12707ea01bc28381b3206e154464783ff19223094241400780ba029405780b100de1f3c3f3828f19162ff417f8301059a02a48968c7f025613d40cd90370d9e14d4003412b815e26ac2558463025502a601180a9020b32441ff8c8e8153188c2698c4480bb09241258c850fce322a011c06f004600ac0828c7d191e017463f80a907ea101c20283ff07f2326c64b8c91192613041df8623190206cc2158249047e092c6428c87191604c43f38bb2815332040f981e9193605240bc8c97039e041463e80a901de29c20f4c179192e07cc0e7805d18fe323c0828c7d003a008c0f48c87200a324c6408ae71dd62eca0f4cc8f03d2321429f8179192e07cc0e7810518fa02a486c84eb021507ce0f48c85191e041463e80a903e6091464d853f23b6090a0f9c0bd052107a61208179192e017463f8109020e041463e80a901de00a40e781f3193602ac0a481e9051e3de40bf91b3191507ce0f98c8f020a31f40778029048e2ecc1b882b70a6a) (ReplayFast.packedGroup 6 0x32c0338bb300be1f0a009c00f002e31f403480cb00ce2ecc02f81f103da321c6418c8901d60c2c6498c8102e602d439b867d0026001479e40b5802e31f46408173011243d405e401380d2032c0338f811765003e00b8c7d00d2032c0338bb300be322c0bf800f190e03ac64980c1190a0a5474280bf1905003e05a80671766003c0fb81f10252320c0d18c84801f01a406580671766017c00b8c7d191605fc0078f730daa3d7c0828c85052a04ac00991dc820b02d40338bb3020a00dc641810b834601a405c81e0820b005c63e8c8b02fe019c5d9805f00d2032c7aa800f816a322c00b8c7d00d202e4001800f020a320c0d28129021619f47a5812b16623212095c29503a904a603480b900ce2ecc0f881e11909042e03480cb00ce01c45d94105816a005c63e8c8b00ce2ecc0fb80c1190a0a5442040c19ada02d600b8c7d191605fc03480cb016a019c5d98023051e0304642810b0116003464881ab025632345c98c83020a324c0758c8702523cdc740412b82160034001828f002e31f40bf80690196019c5d9812b190e03ac649837d22e201ca095c10b011231fc006828f002e31f40bf80671766008c0378c81060604a47cf86af02aa1c3c0e7410b851e005c63e817f00d2032c0338bb300be1cdc7b986c91ebe041400b8c7d02fe01a406580671766017c011806f192603ac6408c871e9e0c0c57c8c7f2336309a082c06700d2105c076806702f22eca060c28f002e31f4645817f00d2032c0338bb300be214474281f11906321c0758c93017f02f439b8f790cfa00147c040bd80d203ac649801718fa032c0338bb3001a04a43e386ad191a1a0c36b4075844209aa035c4fb09d1005e00b81051909005e647806b0e4e01a400b80eb1926019c5d9837107f2319c5b7835f1936324429a85d080d701a400b8067176601ac64281b30c6e01d464a8475035a3e54035919080eb01a40338bb3002e01ac64281b30c6e19f40758c93019602d4011838702921b5c6418c8d1e32068c158912680d719f4034801701d6324c0658067176601ac0f68c830dae1f1c646406b80d2005c64080eb1926032c0338bb3208a325423c8c8f192e0fe40bb80bf046632242b68c8a802f323c6438105190a08b40338bb303e201ac33e87271e9601d405e80c103ae005c1ae40bd80ce03b4034407580d619f46438105190a08b40338bb306e20dd46498c95018211e405e8c9680d7008c037813900ce2ecc6438105190a07c403480cb016a008c31d810b192e11ec23c8c9506ea052403a8c83007201ac0d391271919042e1168067176607c420291bb017f01a406580671766017c08580c119260dc405f4105804601bc88b8138817f410c00181d8817b101439380690196019c5d9805f06c200448dd873680d301a4647407b80720df488c406b804601bc09c82a5191101a603580af00d101ae011806f00d60a3c8de84eb00d101ae05f8c9300ce2ecc03d80bd00d6321411681f101820ad40a18c9b0cd20dac6468c9915e6324406fc40b048d030629f810480d30304034812b07fe101464880df192d04ae05f8c9300f601ac642822d00ce2ecc0f880bd02160a0c082c53b0286326a06fc0bf192610340338bb300de3d8406f836306d6468c85f843281bf01ec0358c85045a019c5d981f1017a2f9c15440c1817e324c03d806b190a08b40338bb303e202f463e80c10a6a037c64d8143056a101400340df80f601ac642822d017a037a060c07b00d6321411680bd0182326c06fc4070505030663e80bf192601ec0358c8500ce2ecc0f881430a760ddc41189b11dc2001e0038c96817f01ec0358c85045a019c5d981f1017a01bc06f820f06e20fe464d86690a6a0914064806918fa03043f580be818305fc6458181206e325a05fc05f208501ae120806b00f602f40338bb300be01bc05f8c931ec232440458c8f01820ffc18e81fd03ee050c6418c89193645ac7a98b31055608c429a8c8b18fa05fc91d40c1817e324c035806f0182325c2068b70818302fc649807b00ce2ecc011806f01820ddc0a18c9b020a08c418e83ff011602f40338bb300be3dcc7b88361046202f40338bb300be42c433e853522d63a0464140c187fe022c05f8c9300d601ec05e8067176603040a18c9b046246ec3378b870a6a00dc8b58c82820b07cc0c091bc818301ec0338bb300de03242078c9b0a6e08c48dd8f0a817f01ec12680bf223a326205fc07b22e6152c639407b990e041405f8c99191e030403d8143193604ac1c98c8d0632019c5d98393191a00e41b1840706b61cc434381e6848f0e4c5b9407b8182323c082806f192601ec6488ff11fde3214123806918fa019c5d984eb165e08cc177407b80f6324a123c06f24163fc203dc0c100de3fbc6428c8f00f62d4c64d407b80ce2ecc11a807b03da0ada060cc8f018e09bc7f283f5020a02fc0338bb3048e321464080d50182324c1598c9b082a104c1568c9719223dc40458cd905df455c64542b380ce2ecc11a807b03da088464140c180ce2ecc64080d507ea031c060805f00de050c7e4840b0c1a326c64b8c9102ee022c7b6407b80ce2ecc03d90ca855b019c5d98143082615346494247817e04141fa8c99048e324c64080671766035484b8c8d07260fac21884cf0695091e0338bb303d305e46b641d986e24462082c697190a))))) (q (q (q (ReplayFast.packedGroup 6 0xa223bcc5771fe62dba362c6c51af90a560df857505290aee2ba82ba8eb7143c1b047518eb6463239ec92f126e122c499473b8c3a16b48bb410982a23dd408484868e5f06240a7470f9e0612ca11cc23920f91c363148e888e17186c5ee46f194f22bf2376c48d23191b6e24d811e8d37034c34d46d987020d9c5ec46d78b5e16b45a546d38ae2205235dc5ad057517ae09e85eb1f111a8635086cc8d5f2a4c24146ab81b6098c376819a8d433d7c815469d819a417231fc63f12551a6e1e683f70da51a5e904918c82bf04447c8815e8d2726044788111127d19be82482788c1b16bc306464f8b12193a334cb2116c1192673689568c7f238408889508c1f16b42d289968c1b16b44b8460b8b4218622efcad115f513a60b884e8839f135c0e74149850205222e9c1711701083e01c820e84870374121459386de31922c0c5ad0f0115ee0f8915e8aef0ffc91c456d879647a220ec0eb0839159e1fc85668ad303ac8364563819a391a2abc40b1715154e0ab8b6c8aa30e7c580454f830a3c822a6c0e51fed152e329914883a70d940e9453f81aa2c62297c61f20bd08762da821c8a5b09fc8ae451f834a072a275c0551e1913a60678ff8898b13047694245848a167c860449186d2427a05ac0b509220dd41b6836718bd02d605a84c507020de463444c59ce60e1c62d40b5816a39d225dd2311ca912c619c848d1b3d12662df918688ef160c8da447597da120a231c5af23ed077e0ef8f8288bb16fc3cb8800889f18dc221847e885b143c21644418b6219c2217c61d0ac6143c2d98ed71b1102d605a8e82835306a47cd415f8222057a20ec40f0871068e12b81a287eb146c28f821087b316b42de842f08b9029e2df80a6878f11b412343b980ae415a1d1c48301f2190a1bfc5bf1bae1e642a04361837e430c462435d893a3c3a1abc5af24d90d1e30f90de867718a4186c61b1f250bfe21087a085f3064c3d942bb837e0aea177c65306750b3e01f833d1c46023a15dc6210f6a19743c686fb208e14b215bcd1d1b6a330c6b18e011c0e0f343e842b5873a10c2159c3f915cd0ab60b98196855313348c442978182149477b91de852b09dc32442878fc21c143b384b1059d03b620880ec8507317c1e68c5c848f015c8018350815f23b44be811112750296249875d0ebe1c9c3668359015e02940cb4241880a13e41ac9035092508b675c83a684430b841748b0e842f100427c84e4841f0e045b58f7f031507ce6b78f33207107a607986a083cf19c42ff852a83af03ec0a641d5809e02720e7c1cf093a269a0e7c9a509aa073c4ba84c90766262a0e7c1cf03aa126c4b541d589922de40ea85a509aa2d2c2bb848923e107562648b790912075c0ea898a83af16a4267861b0b0228920eac4c916f2122420e857b0b52186c0ea83d903ae17ec86341d78b520d5c0ac86f083ab16a430d8fc2839f13245bc89db039e126c4e041cf893a277430d84d5138a16a42448581135d07162b4882a821706fc085828c836706cc0e28c0303da36e20e2c1f703d630020d9cda517fe07c46d141ad807e033c0ac913b028106ae0258080834715d42d885bf101a280a0cfc5af172d06063108eb682f305e471a8e0903da31ea0bccc19187207ec6f74149a10e0bc40809175057d050e2ff8eb08257146c6b6855c8253287c0df8a1b050d042e8d0852e820b16b42bc40ed86460f1a060c02b0042046a05fca6b0842294a05ec40b1e5d02d6248837d18d502c628d8584815b18d490f8f0f21920aec18684771419029e2d685610a1e179c3d6852a814303ac7624075842e404c143406f8dea4712034c0e50135019e32b861f1e01008e06d8296802f037483c401381c6088c8aa400f87c60282003c3bb21350016002828f001e35b46424005802e31f40338bb3000a01a4065802300de001c64380ed046208bc64d8c8b191e050c1bb8f0500262fac33e400780ea322c0078c85000e005c63e8067176601a4065802300de06ac0098c7f1fd600c401b8c830442071203ac06901d6324c0078c85000e005c63e80671766001405880ad019608dc7b38c9b00e219f47b2924080270b648ac84cd02a5003e6448069000a08b4643823319160c2c2c9801718fa019c5d980690196003c6418fbd0cfa1a9c00280ad0881003e0028233191608b40078c86800f00140338bb3000e3214116823303da321c6458c831912003e1858074800f00140338bb300de001c645822f2242321c0f48c92800f001405880a6800b0014647801718fa019c1fc8407080a324c0038c9a800b003c0098c85000a029e87c801718fa01a4065806717663c6c64181f7190e03ac6498c8115ce323a002c01718fa13ac0078013190a029c00b8c7d00d2032c0338bb300be3d5400280371ef2320c147810a814f008c037808b0112324463f82d90976054a009c013002e31f403480cb00ce2ecc02f8ba1174602d464380a7060202f433e86830d0a1b3c3778c8104c605cc61385b10e6e022488240bd802601a40658067176601c405f80030179029e009800f002e31f405384eb017902fe00b84eb18f902f605a8c87002e31f40338a331765029e00b8c7d00d2032c0338bb30112029c63f819f0db102d6009800f002e31f403480cb00ce2ecc64081730db23224147830b016a022487740b5802e31f40348c8102e6) (q (ReplayFast.packedGroup 6 0x268c2de89a692bb25744784ae19bb6378c1be8c108bf7258c2fd896693c716c42d6891e8bbf177c19b89e295bf30145c38dc8933f267c2df89a688ab1ed457090a90f1a11522eac0b901761752564cb3916922d7a4f1cadf13c60b8c1738ac896930ccc19b8b4896730cd419b8b38964f3a4c59349918b5e16b45a4495d9322064c4ae4b8786d6372a5c0c61d205d2c1632b865916092c0e32b865916052de630886171e512b9e2dd8ae696e719645864a4f8b6216bc2d68a4e95e32bc43204b4b9c8638cc0f58e068f333f9c3cc4b2d8a322114735451d8c6e14742ae4ad396962cb2518cad31791287650e8a3094ff18dc1d1495b9bca0dc46f0438594fe0e14715895a8c8b146c3224b7183a223b2322caaf0c8a00ba5b6d22d1a8a0dac6a64b6ba4522f6a5b3cd552142350a5a9c51b21212d1e5e681eb179d0d4601583508a7314e44864b2b8f860c42593cb2708422caa59ec4d709b20d2a4b0c96108422592569c81503da2b4a1bdc43106f5156e2ad8b4692df108c20f896e8a772cf46154539920e240448285c7122114de29b85390a76397229bce150a6e38825a5cb4b18660e047124b4b870e0de46164b479cae2e746274b3d9c2a0dc470c4b3183a22b4a597cf9522660c42559c3e115652cb661a8e2706fa38ba542c0cf1e85296e01a80330009164e06a819a84d309a42c9495b870a492a1bdc95b14b60e241bd8c4694b7314c1be8e50934b296c54244bb897626949228c4c8ab7156c626836d1891156e1ba855a950b314c73383711cb5287650483b3143926969138365188d0af654282bc92b7399c62683831c95253636e82008a57187c3da878d066e14ac30290a88f830f2c1ea8cde83cf19043df87c10f12079a3e4c60508bd140e21085af08c6140c5dd85ef187a08c40bb8f448de347ac61545db84ea1bc2182cb2d129a2cb43dd862912b619043de87c91d421c6c4d28fe1060a176c5cb4b2d8f762cb42d28b97129d169e2648984867719542d3833a965b1eec32a85a506752ca60df9092964b3e841144b2381ba3d5a590d0a511b92bf6475902512b10ac630882b081eb123407a445d8c5611720a1c5f7028501ae1fd806a95f7037457e4aa181ba2bea159c0d50565119e2338aa092a316b44a8482b811220aa58cc62122ed2c3e32a9182815b0b0405641e78c3a079a54cc05f1ea91e5e0308a9880ef101c03b47738aea1e5a32dc17d0ee511762ba845c8287196c0a1421782ee085a580c0db232d005e0bb801680d705dc03546eb81ae1baa57ec3f918b12bee0bb8f6e95f319648cc4af780ae0d4a4b6c337066a25b2579c6370886126c32140ed81da121a138c63708860e8c8754227844e09c2574c4490c6e37d45fd848695cf16f45c846278c52189c5754ad399fa328c6c68d8695a338f41d54acd8056112c3214a6394c60c42562cbed09011e0613a811106721e0255cc54d04510e2e13a908c84d309a41c58c5b06f631a252dca5b189a0ddc72a4ab581c60752538c44d14e12a8607f89e8953703e415f4a7b8172031c21b4a7981f60b72538c63b158929ae11d8eec843308644c6462d893618b2534c02d0419295e2218a56889f126c2274a57893611c217bc04f04510bd617a82f701910ac630b82b1090d295609a811a88771894270843a8f7715c43dd47179f0a1c5c7d14a538ca619545ca47bb8afa2422322c44b0c890a1e17487bb09c204f4143466f827a19ba378c1111d110b862d68b9684430b8456682e104422bda170c6f105c229e45694a3f9eea0afa501c61d23090ae615c8a0294731224197810d21d528d63c38793164528ce2218644944b289451983cd07963322519ce4907aa3332141c28318de0f2c1ea8bc0944b333c72f83cf1c95286e0d391288037006c5eb44eb803613aa28ec01b0a39191600d86449433006c7b04a0d8036449a02ec01b00b9281600d8a7a9403006c73f49ff80362a6a4f9c01b147d109e00d842693df006c7f849e7803644da4edc01b1d9925ae00d8fc88193006c064402f803600ba222c01b088917ee19c896086af064c1ab44b18aea1aea07ac339096217e42fd910f01e9209e2d6830c903f194c4b54273965209cc59647f98c32006c80b428385062ef200dc01b0ff11ffe18c833c8ff31ffc3fc44ed83a215ac27647ff903e209c08287fe8efb34845e881ed1a15129e2538f0e804b0dac6ee401b804a128c5928bef09ba1df428284d1003527161fc8358938312ac0a049b18f121bcc82388c48e1b09d438644b18b6612c24c5c177032d260623689e892ff3d4485a49518a1e158429548e18c3a3cd23f6c61905b63af22c9c59318ea2cf474345938fda164c636452f8a5e0a2430186091e2121462d791ae902b205484548419082056c0ac8d00908300140ab8cc0902b42140ae8157194120466f28ce52146356a369c6d3102220542ba8a0482df30a4008816e9057021c0458cac897b12f42088a928fb313ec3ec481987ee0f342128f990121203622b82409017115c0218340900f279c12d89fe9003154c55c87ac8fdf141c21847eb8c42044467647e788262d1a3edc0891fd91f661fb80dd015240a23e8c0b7018a10e23e7ca5513e606f40df8a408f8f01341a947a18f4205b23e1c16d099a2a823d9cedd20551eb601a80d500e11e86266854e8f3303ac21c47818a5e) (ReplayFast.packedGroup 6 0x141c23c8d65205614763118d9684c719f4393835920c62dbc18b8e131c2e0f7c3f3419181d230ac0728cc50066032c0c891b700e63854203851d1c3a03ac705823101d230ac02f80e5198a021c6dd80cb0cfa098c39b81711b2d14766dd817701ca33140748c2b081203ac705819100be336c34091b70ac630aa131c67f0d1619f40c88e1301d6382c11880e91856017c0728cc50066021c6dd80cb04c62c0439b8e1102e63594080851d079e385c26082d90a9d1476047815522b1098e2038e14832303ac705823101d230ac02f80e5198a00cc0438dbb01963854203851d1c360dd40c5867d0cfe1a1458087370d161bbc708817702e205cc70e8d971aca17246f4900d042a06444f582628b930404838863b055e2e8c506451d9b7614742acc17702e6387423c8d648a3b385420380eb1c1608c42dc80e91856017c0728cc50066021c06586950d162a641c880e9185603946628dbb01d6382c2bd89eb00b21564015851d0b1115661a783b90792310c691453192f2064c47342b98c3a442a06bc6c901ae13f412e819a837b095c0de82b88a5f3d742d28b0e876f2e643298b8f076e2afa25cc61f0a5d0a2e14590610df214c41e8c7590f910ede2588a2e8713188432a8b0f0c0e3b521b8c65322710dbe06a903c85e325d4210899284b3130461d41b78d1e0f44200808b019e2c740ca81b704b23aaa139c01f20ed05e60bc895a8417082c1398c0f06da3042139c37106ea378a105cddd18160e1c6ef417982f20ddc1b78c0e82f337741c48c0a82d317241db4167895a196a0a4c15919a102fe843827d029212e405f86390a36186205fc209029240c426484c7099602b42c38a27038e047c0cf86931a3a2e9c05f8a4a82930bc484381490622082c104826d01ce134c7f384d922d2093426b80ad02ce2a1c0b4827d149e067c13981790c72146c30c8b39087a2a4c84d85b90ab2157c3d74559815a071c178830f051e156415583ad0752122419785d5124a0ada2ead0a9142905e60e382f10622039c05691750b0e17544cf8179121d05261789087041229cc0a68e9f003a00ac2fc863b029129ce7e58310949728ac5408a72943b067c50e46df8ad6095c0e886df238927f630388c493cb27944fe825714952ac62828ab097ab184430b84bb054a121a5e8c2c30c6a0b2a4adc95b18252f1e06a8078978b019404583ff1ee52f0607c832709d52ef6241848108923b7a5d9c05900a62c92312cc4b18a212b45fc45658f7618922a1c5650a1e150a5d1c47b08fa069a5d0ce0f225108f61ea8ebf04792e761fb83cb0fbd0b5e16b912a97271a9c39384051836212248bc25704ba245a5b9c0c71fb92dc65b888de86a300741a84b6d86560efa5b5cf3b1716020a5b1c0b920d111162228470924b3f3c4924b559c2a101470e4b4d923616fc057464fa35a193a4f2c25d04b627925a4c8f504b623f25a0c41109e52b265c38cf106ca21064208d8f108245fc67948119022360a1bfc62b06fd2a5e1408e6094fb194c32b8b74948327545208abc94cb16fc5ca4a4182222d823c5c5b514c9181632990a90c0a280a22ac61d08a915564808339120512a653c88f5037e244a139c48f095209cc1a58b27086239ea05fc61d0b5a19c43c58a410aaa15844a88ac9152e02fc0e0849914f92a565b68b6a948316b430e8a4116c62d5419c8ee2815b09f417880ac95170cac1e2452b89aa0d3c23845158b5a14aa24cc6530931115622a85ff0c02443c29840bf817e108428a4a418c3a1ed43c6911114822afa532c65314c929e60e0925c94cb0704520c61d1481297680087fe948f16b42f74a418ce245945c049b59e820c3a4d7c02d09d5209e0f3866589b2067a016c02d1c810cee6b68fb483cf15c40f382e10676253a0f3c1e70bb713540cf41e783ce0b842d689ae83cf079c49e8209104d079e2ed86650b5a079a332c2e1033e18745208a650b621efc3c2865709962ab22edc2e10bb60b8452085b5229e050a2edc665148e29742ed89b4904f0b846b48a8b0cb2209a51cc71d205128163298b7284230844592445f8672117a294c111051a14a46bb46298f760b820f3c4c90cca2e5c31481e68bf3146c50241e783ce47c451c870a8bef16fc21641e78c36079c2fc85f723091e062d987808dd7171437549f58ca619c24b6c97112f60ccc4b345fb92da17ea385c70b0bee180c744442d8aca10b2316c0bb0c5927c61428a78852b16b414a463f82aa18fa0d6c1710359067e3dd8a9513e2067c2d68579122126be2bc89f5135e176c50b4a95933627c63068b96833f250431e89f105c244540cf8a948287050c5a4830c94cb19043328d689033034c40c46258c4a0c321ebc85107ae16e45a646298cae299221dc4230875176e31485da8dcf04443738b409717039c11446ab845e0c0c355421183aa02e41084a3f947e0b72092d08f1f4a0492526cd2517aa07b46874807949a201a5afc4211201293612e8a4c946b28d461b4a15942a15d45af422780a2089a5acc5af1685293612b8a4c968b305c6e94b118b5e16b458842f984ba0be2564cb5906722d12295c5730a5509ce564827296c71f543da87590f1a14c4302850f08be2d8a5c3ccbb19de00125bdce0f064e14924b0c96f12c1076601b81d8969317e45c04b398ca6195c5bd4025978e353c1be80249347))) (q (q (ReplayFast.packedGroup 6 0x1a0c35387370d9e0b942748cd7025a365c0aa8d6505b6423a06bc2b50122386406580e101c630ac7058dbb060605d40b48e1b1a7602a400180d682d305a470a40a989fa3fa40c5407b856a024470c80cb0152386c0c88c2b03b233140718e0b1b7613f4068829900f6062c7088683060605d473c40d187f2385203dc1d9198a034470980530152386c0c88c2b1b76024470c84fd01c6382c03d82b501960a640c586870bc217943a78e211c3e109481b83c9064a151214cc0d11c2636ec0c88c2b00f6024470c8035006e348c6f48e150566359423e847b1781035e02f81751602035a068c1d901a2331211ec3f71c2d07666dd8191185600cc0548e1b00f60ad40488e1909fa062c33f86830d0e1a2c367874f09d2365c0ec8e1305320f241e6823c85330ad40488e19019602dc621808f084a348c1fb829883b3064461580a91c3600cc15a818b0d0e1d3c33f868b0122386427e807b016e0f545538b9d188615ea0ccce1709560fdc51c83b4832338540708cc5010e36ec0738e0b0152386c03d80911c32032c0c88e13009a07641e483cd1c2e0c8c25e8c411d5e09642558d9702b205c40cc814101de03dc3fc847d1ac906661fc806509fa1ae435980b30d92094c0cc41d9812238641fc8dbb0152386c03d82b515f61d2c3a48f710e721a2c82081d781c233146dd8c431a46032c05b808f03b205540ac84ab035b075c6cb41919b76038466280911c320f548f18afa815301ec70a8191198a0cac2328e13012238640738e0b0b6e01940488e1907f20f540548e11056a032c0d689ab09ea0d3c21240a99b76039c70580870122386458086890bca02a470f41ad812238641ea831907f2019415a84ab035a365c26087791c2d06b601f80911c320f546dd80e71c160ad406581591bfe06b4167822f01de03cc2288e111a460aa4024811c88cb3c8c195ce1500f60cac6dd433f867e1a321a7c74b067f3dc42b3432b985602440b48e18848b365c11eceb51c2d076606580b71886023c2bb857a8323024470c807b1c2a03846158dbb02d311e41598d6481a303846158e15056a032c01c80730cfa024470c80978e4e159a03dc0911c32387403d84fb1b7501ee70e8e1500f633146dd808700ca024470c83fb056a032c0bb8097002e3dcc3a38169084a30ac1e483cd07aa039c70b8e131c1601342f28e1f0736064204bc097012238641fd82b503b230ac0738e0b045e384411e874b0e923dc434580d116de385a068c0911c32032c05c859f048a03446f481a52182119410982d90c0e024a122c3c907aa1f9c1918e12847b0ad40488e19019610942f283c9079a387c1228e1683b305dc0488e1907f60ad406580bb02d21d2c3ba842507920f341ea8e171c2626b48f24169856a1a042b1409780ca024470c83fb056a032c7108dbb012e385c18e83cd084a1f643a5874903b21ce40b440979c420d3c70580e700ca025c6dd8177012238641fd82b5019602ec2e185c5047a384c0ec874b0eea109427383c9095647920ecc2b51ee2441a04bcc2b1b76021c0488e19056a005c33e856280f7385470e80911c32038c705807b0b6e385c18e80e31c16038461580911c32387415a85b903b2025c70941d987f600e45ce83cb1a961d2c3a4873303ee1c8c39c833f146a15b204bc0531c2e038c07080911c32025c7d78c2b13d607646f44097863a024470c83fb056a489203dc0e31c16024470c83fb056a032c03d867d0d0e1c9c3a78097084a178418b83c90fce388203dc0e31c16024470c83fb056a032c03d84250bca17841e48e1f1c4209163f385d10a920caa04bc2b5012238641fd835880f736ec03280911c320fec15a874b0e8e3dc403d89bb002d01ee0718e0b01c230ac0488e19017608c4710859f00f60f0418b85d70f9901ee0718e0b046238840708c2b0122386404b83e7048a384c4f5807a8c0f05646cb45d586da38522dbc5e11c4115ee69182998532385a2acc15d1e8e2efa1a7c0910bc2386215ac3630122386429d8e1506ca098e5638e1283230c8c1a740a981a23ba46f44091819603ac07280e91c1633146158033012201cc34e83310af62a4433991b68123064471080e9185636ec0728cc501d6382c20b80cb0cfa19fc34582630ab20cc470d80a91a460ad41b18c2b00be00cc04391b716aa11b402b8b011c2202446f480d1201a0f240aa81591de245646cb409186960f247d6821301210ad661583311c3600cc2838e15236e0ddc02b8e1f056a0f2406880911bd2084c7d645598ab2386c198c3751c29098e0c88e211b76098c0bb817502e205cc70e8e111b2e359415490e884c71a0c367867f0d1619f43598dbb01ca33140758e0b019602e41318d2302ba0cc458e81951bd2084c1819151034a3844166911b2032365a131c2631c3619fc345867d0e4e064471080e91856039466280331b7603ac70580cb016e175470a85b70c720e4c7098b771c3a0a64046900d0c0d0a660aa81591b2e03ec14c46398b3e2b422dbc0eb1c16039466280e918560644710867f0d16175431c8bab175a16dc20b855f0b5e461a31cc7cb01a2181e10982451bd1175670b85c99ffa38522dbc92311fd02a634186cf0cfe1a2c33e805f17562eb40ae8331163a16dc0cb81951bd2084c12782451fae02a470b42639c2a19f435381911c42098c1ff8b551c2e) (ReplayFast.packedGroup 6 0x3c1a070cd651c2e01e470980cb06c638545b787290e5a1a2c356902b1b2e03840aa81651b76331401f80cf0b19038606583631c2a2dbc39686ad2056365c04b8d7a80f301ac065836307220e546158e1500f2359407b8e1701c22dbc662872d0a9a1ab40b2812281ef30ac70a8e1b020e06b2049c0e1198901e604b807880d738640498e1b049e01aa03cc05701f20482035c06b1c26024c70d8e1901960d8c0008dbb01ba01e41cd87a71c2a387c6b283f9048605cc11580a90d92485c2f283011042382a054c7270d4e0d6400a8f7a80f338646dd806b1c26015c0658363185602a407b8079198903de06e80011e3a07541e483e71c2e0fdc212874b0d023bec1128de8815330ac70c8dbb015238740358e1301960d8c0aa803301ee3312019c0dd0066158c33f86830d161b3c047913f09d20f2412240f782aa30ac0498e1b1c3205946cb81711ade1b3c3958e148153025c07b8d6501f201ac05440f78126049c26e848080f3025c6bd860711d101ae0498e1b1c32032c1b180010332387427b83fb1b7601ac6b287a718563f4c107868702aa1d3c0b487de80d705dc06e83fb09ee01e403584e5095603ec6cb80f72056351c35881550e9e05a421240fb81f606c40b4814d084a061c3a587971c223d7c175812c836305540b281d9198901e606e87770e221d34368842500f20ab20cccdbb065e024c0658001033235943d383a6833338640498e1b09fa03740658363036205a41378d9701f606246228199029909be70c820d1c2906c60b98e190126386c0aa8d6f0d961a2c5538cc502ca1a846cb407982aa05a2004ce1f18563dc4340856300e601e466280091246281c3e68537047e3e5a049ce190002024c0d8420d8f66159a049c093029505a600083c907aa075466240938126384c7e986830d9e36ec06e815518aa33140b28d9702e2065c27d81691c39024e6dd820d01263592106c0cb1c2a0e641598c2a819736ec065814b812e047a065c001159e30ac0658e1302aa052c70c820d18aa3312106c20d02aa000402781651b2e02240b8807f01ba0004615805f00723f4c59f867d0d060c04367819708361cdc115825304de382a0a5c14b0002154461580d505aa365c16782a90cfa1c7476284310aae387470b8e1507922b0a154c0cb1c26052c2a88c2b00720aa403942cf8196384c0a58551185600e40aa82ce85ab032c709814b0aa230ac01c815502ca0b3e66282cf011e1a3434082a90ac50b3e00083c9079e2aa45b18a191c2d0ad65aa90628553032c8db414b812e052c2478e1a8297052c31e8e1b0196384c0008ec51c320de415a8c2b1fa61a0c3b0824f092d052e31e800102962b3c615414b9c3a386c0658e1300720e046dd84f92282062a065c14b0195041e1f683df198a041c70b414b812e0d42065c9e9012f052c70c80cb1c36025c154896502963864065824f1c350ad60008ace855300041bc83871c2630ac02b807e85330acc6dd409789ae052c06580971c2a13541b18e1b1c32114400081d5198a0a64709839b18561cac3b0824f09250a662b3803f07aa297204bc0cb02960eb4065814b012e0e92127c4fd1b75032e24d80ca83633f6c61540cb82963864065849d0361032e0a58e1908da384c106845100022b3c615803901963f4a106c3651c2906c62368e13091204341ea83d3198a47ac615837d125e38a44b4414b89aa10c40a581b11c2e0d8c709831b08a205ac662803f079e0cf438f872716de38520d8c4d5035b00040d6414b89aa00040a581ad881610da0a5c14b06c613540008e1508da386c2288e17035a38742068436835b0c741208dba82b340d424a414b89aa10c2091d02b1b2d041e1ba80e1863a0ffc91285628197385433f87210ffd02a64f48e12812f000417e409381f22602048c213103101ee04b871e8003000466280e11856017c0718e0b015238746dd81770122386427d810707f601ec15a80cb016e024c109822513d62f1c355867d0d06384436782d70336365c12987da8127000466280e11856017c0718e0b015238746dd81770122386427d83fb00f618543088617019602e40d8820d0fda0b546cb8e1101120c0c7474001815238746dd80911c3213ec1fd82b50196021c09184250e921d1c3a6868b0d9e052c550808f000200f401980171bd230ac7df8e0b049e024a0a5c14b1a4636ec08380b702aa05640d64123812238641ea81231c25052e0488e19015238746dd84fb07f60ad4065803b02ba07647098123151e023a091c1070122386405d83c9079a479470b410789560a640838d97024633140ac8dba824701ec25581070992365c14c81551b76055c69180fd0245041e14c815500f602dc08382db02950a666dd80911c3202a470e83fb019613ec0bb84e50e221b440cb41d987aa2a3c55340d180ca3852054c0911c3202a470980d118563f4c33e81d78e4e159c70a40d19c2a02a470980e1198a00fc0488e1907aa159c39487390d16075a054c0911c3203440488e190152386c7918c2b02d236ea054c0a9091201ec3088617090601ec3088617055e035e0818642815336ec70880a91856039c18980d703233c8c70d40d7815230ac0738e0b060608bc0ba80d7198a024470c84fd010e201454240a982ea035c662808700f60ad40488e190196017c01981691c3613f4054818b0cfa)) (q (ReplayFast.packedGroup 6 0x5470d80f302e2056c0c680230d4640e40a58e130d963aec35a89c080471b340114077876201dc01f8d231c36033c0bb815d09f200540cb812d0d9a384c047cf7116ee385203bcc2b019a01c670d8e17007e348c615803500be01c470c838709ee01cc33e86830ec2021403b912f1c2502163b8872707f613dc70b84131c2a38842ee91070a7a16fc4e284970b861904271831f0fb63bf203bce1b00e2386427b8c2b070e0fec01f8d23006a01cc343874f084a0f248f284ab09920d2c6158e1b1c320e1c01f8d23006a01cc33e87710e4e13dc1fd8e15075a157c4e2835f09ca138c190818306fd01c670d8c2b0002102c0388437007e348c01a83c907c60f7c6628e13070203840ae8dba80e3386c01f8d23185601c421583df09aa384c1c0845712c501c627a8e1b007e348c6158035010a01c433e86830d4e1dc43b08b7f1aca01dc8988e1280ef13d46158ebb0956137401f8d23006a000406f8e1f1c2a2d5403b84e51c42060c80e8e10810b30ac000808501be248c50382271c2a331409381231b2d021627a8e1b007e348c01a8e130702115c73240339ffa01ca00ac0150a760054615816b007e348c04280f31b2e386401d80e107920f3470b832304b200ca00ac16b002a016401f8d23010a03c46b280f31b2e061470c803b0002407c70f807f06c60e646dd8e1b09fa17742f28e211c160a4411f8e17012209b200ac0011bd20054109821522aa382a00ace1901a600fc691803b011a1a347b881151c3e05ac047804d010a0054000807f06c60e646dd8e1b1c2a13f46a483f906b605d40bb85371c22276c70e4115811e05ac0008ec0811f023c615853b0fad021601f8d23007638640b5817d1c3617540428c2b0ac619fc798811508a21f5c10980e107920734047c213000245540b440859c3205ac0be8e1b010a175401f8d230076023c1e48187022a1a7c35286b30ec6064470e84f709250646191803f1a4609647578d970956154c6dd4187810a05ac191808f079211443e3408f9c3238540be8e1b01a600fc691803b011e1a443a78afb1b7502160be8e1b02d6386401f8d230076000470b83cd030e30ac0c883630109064601f8d230076386470b8fe31c29061e1c380e082fb386401f8d23007605f461581871c2e0f3429d80e0830f044c0b5417d9e4605ae70c8e131c2a0cfc5534169985637a470589eb0bf905961f38001215e135c1f3832300a60d4a089c11306c60e641c88e15185605a470c4113822638641ef81411b75044e08981651855044e0898e1502d30a646b28479006738746dd803f1a46057427d803282cb00040424113882e38541b681910a75018626c8f74803305cc01f8d2301e201840ae80cf0076022c0008bab175a2efc2ac86a91ebe1ab427a868b1e621b34621811502260f241e784511c2601341ca834d14760c5c70e81b7003105062058001028205a461541418282385401f8d2300da03540b2867d0d061c9c367816b02aa05746628b510a9a130470991b7056905ae2058001086e13d4283819702ee38720b2c0d5007e348c01a840b000201cc1b18434828300fc6918d9701e6055c0b8816b185600d406a817d0d9a1b2c34086b500e605040b291b682fb38540b58c2b01aa00fc69180351b2e05c40ab840b0002065c27a843306c60e440398e130cfa1a0439386a7004640ac8318d65031a2d520b5c40b000205a61cf85090865052e01f8d2302ae03cc70d81692072052c61540238002102c01189ef1c15008e0b88001143205ac7108e1502e202240328407004505ae11f824b1c1605347084169807e348c0b88d6f1c3203540f48e131d76385425583750ba5056e0b8803f1a4603cc6b2815b185603545f481e90d6e384c0a0816589563aea0adc03f1aca348c079807d1c2640e482a869e829b036c7ff412789ea049c6dd414b9c2604b61918ebb07be13243e34127810e1014032803f1a4600040bb80cf02ba40f40cb822b0d9a28647af8185173e3592091c03f1a4600ec043840500ca13d4079817d02b636ec06784e91a9240f4365821304561ad40a0901909560b345348eb8824300fc69180f3080a196c2558ebb1c2604765bb9243207103ee01f8d23031a06246b28dbb1b2e055c15640939fa63f1c5ce403f812600fc267811e807300e40c540f7a36e01ca065c07d1855025e1e483e7047a1092019c0cd0ac600cc3418e1d0d9e262a049c4d3007d01e60b982ad01521b22035c07d1c2500fe00080cb06c601ac03c8e130126052c0aa809707920f8c662803f01c230ac3d38e151aca03dc047868d0d123d7c5c9902b0a3a387207bc06b012e024c1f18cc5019e36ea070c563019a41ca04bc06b035a024e03c8e1300d6032c1b180970002385c07080f90f4e30ac0498e1b073a387c07d811d009e015407b8cc481f701e4709800101c21e9c61580391c2e032c1b1815501f633142b180cd079e41ca07dc16b00d5024e00080e10f4e30ac70b80cb06c638540498e17019601ac70a83ff00f2384c00080e10f4e30ac01c805f01160d8c07d815502ca36ec6cb80d50316083c0b8867d1c3a1cdc206818d020f08ac06440fb809e025c76480e19c2e01e4709806b01960d8c07083a11c2a30ac01c8b6f0e621a1c0c58dba81c3385c03c8e1301960d8c70f80e1009e012402a8cc5185603de6f48a070a4e) (ReplayFast.packedGroup 6 0x3542e48072807700fc691815502ba153466240178016385c00b83ff1c29008e01f8d231c36115c0058e171aca03c48f580911989005e0118e1b002e0cc4615803b002a01dc662403b8046386c00b8331185601ac0118e1b002e006e1b38e14802f00ec71080171c2205d40118e1b1c3a002c70b808b007e348c0008047185600d406a818b014a19fc341822f0d161b3c705801b00e203ec0c48cc509fa365c1118e1902ae07a45288e12808f00ec71080171c22008c70d8e1d0016385c01f8d23000202140688047045e382c00d8fbf031237a46cb80f302ae01e483f807d1c3e384c293831b2072202c047c7250d4901e601f8d231c3a00ec7108001010a006c0c48d9702ae06346b280231c36386427e80791c29021670e84150046386c01f8d2301ba033c06d8e19198a382c4018e1f1a8201f42828de91c2645a429384d508ae25ea023ce1d0076388420a80171c2205d40118e1b0016385c045803f1a4600047b986950e6e1c8c34586c900e23314023808502aa055c04e8d9707920624064823f1c160c0c0cd84fd00fe38641ca8e1514da384a042c1750016385c04586950d161cdc3648071198a3dcc391903d029a35bc27a8e0b1c32107440183951c3e023c709407182ea00fc691815d002a2c740a681950426382c18085688077005c70881750016385c045803f1a4608dc0388e13010a331401d80cf002a027c06580a580be029204fc0231c36027c1988c2a813f0d8c0388262810b008c70d809f0662021204fc0171c2208dc0ba800b1c2e022c01f8d23013e30ac02f803501aa029678f818a813f01c470980171c2208dc0118e1b1c3a000470a8065013e386420683ed072a1414219409f82ea002c70b808b0002037427e8d8b207a1d3c04bc155012e42ba038c0d100e102461e7838c80e3002c70b808b0046386c00b8e1102ea08dc01c8c2b007e348c0388077198a033c1e790230d2901c60058e170116008c70d80171c2205d411b8039185601c406e80cf01b638646628e0b1006387c047871f0e4e124470a408f8016385c18d803f1a46115c021880b067a149c1e482271bd101c60058e17011605d411b803918560c6c01f8d2308ae010c7b990b10e461b2419e83c9079e331402387e902aa05348ad8e0a8073017c1c080d51e3e00e200bce1d0002063c00b840d13cd005e0118e1b1c3a002c70b803f1a46000470c801501ba13f466289db1c42005c615803501260e1c0c58e130d0e1784029874f1c16025c8ad40178046386c70c800b1c2e00fc6918e1500e2384c1e58017011d01c670c80011c3a276c71085dd1c3e0e6c038408f879629b2038c015011d008e70e80710046024400a808f0a75024670e80710002103481d408fa3d63312011c0231c39005601f8d2302ba005203dc0cf01aa1bc466240239c2a002c70b803f0046348a038ce150016385c01f8d2306c6008e23c8b6f00f63592005c071198a36ec01f8d2302ba00540118e130086002c0a083c91baa30ac8db80e0810b30ac03bc36323d501c61f480771c3236ec0118e13001600fc691807108f238546b283f906ca418c03dcedd177d01c66dd80771c3203740118e131c3a05dc27d807b032e05543f48c2b1fa601c433e407b80e21b2203bcdbb0282002a038c02303ae384a030c8490d621cc48314023801605940898cc4801701846628071008e386c01f8d2300023854005809d07920f8c1f38e1900ee384a005c0231c3a386c70a803f1a46002c6cb80f300c233140aa811d02ca384a038c0231c3a002c6cb8061198a386c1d88001185601c470c840b07c638541ba807b02aa4054090407b807e348c2a6819f1c26115c0ac8b768047008c0308cc507ce384c1f18e190792386c01f8d2300ee3852011c03f1a4601ec70984110016365c0308cc51c36008c0108047077e30ac25583810ba636ea011c07b1c2601846628001013a05546dd803f1a46386c0058d9701e640e4351817103e63864011818d02b501ee0308165198901de03d8a6c80170184662800100163874260818900ee0554622814f003a00ac04d8209098901de03b8e191c360184662800b1c3a104426091e71c2600fc6918457008602146b28dbb09fa2c8a042c00b1c3a130420880010202153c838827d05ea3eaa00bc7230e962bea005c0771c3201846628e1b076200fc69184f700e2023c6dd8177013e03740cb86cd0d923d7c3af8b7f1aca06140058e1307ce175400b80d10109005e00080c9014a0f02005c0dd09ee05dc0cb86cd0ebe1a8c36483b1007e348c00083792072002c0068085020e005a047c061198a0ec403b8e1900e2386c27b83fb02aa1fa41e483e71c260de40488425011e1d2a048c0771c3203746dd407198560364038407780c233141d8800107c601dc70e809102aa1fa4615807101aa36ea048c0910002018466280771c3a0f8c70d84cd0fd215346dd8c2b041e384a052c2031581027e27c803f1a460c5c1918e131c2a115c1b380a4812300040308cc500ee38741f1840b1c3600fc69191e7077e384c70a83171b76115c1b3824080ef0f8c260818904b202f4015802102a6082404f40619c3600fc6918001007636ec067815d00ee005470e80911b2e13040c48ebb1432384c22b80611aca3d5c27a862280c313045b4806109a629ea048cdbb00ee387401f8d2302ba)))) (q (q (q (ReplayFast.packedGroup 6 0x49e2af8573171223fa091c38b00e104862b085b30c3a244424c8421099e241a08ec751233d003e072800e800f172c00341158896120a084c72f0211044e2d890d2820f126c1384101896e0c4207dc621088206ec76740f78f763e3a079c2751fc230242a58ef3081205dc20c40f18b5e19dc3a1878d1b120cd428683d681c316b45ac40df8cae0b4206ec0dd0b6a070412d821f0c421bd4146815d05d903760e085b50dc9036e48b8b488197017c34d40c986c202f62ff84b0816734f43258d5681532c1c5448b090ca612c44fc40a785960af2051c1e723ad01c60648071016601c44a080a31262108405e893881471354038c0a3127202a449f8933019624c419c85af128223dc2ba80a7085224ec31585bf12a2027c3b981a30f0e24a433189130f26129c038892c814f028c49c80a9127e24cc06589310672250449b8421014e282c49d40a3927202a449f8933019624c419c892f0696107c2b980a30e7a10c443940a3927202a449f84a1127202a449f89411266032c4988339083e029c49d85af194a194c47b80a3125603444968f0f1252134c26388dd0cde24d2068c25d1f75032e06480d1019624e2068c0d109a21cf2068c9331282194c49c80d10a2a24ba068c9390192032e47b84d1126e2504505893b08ba13842658934819336fc49f40bd8166135c264893509c2160449d85ad0c3a127432988dd017a24b47878929050e24ac05184d5126102f627a8b211e1102ce2678936815318a44a040a5817e209a051c8f7127215d41e480a3014a250447b8939066a107c1ec893d0152082400d40a9883e0cd42d98ded04ae082448940a5941624ba051c19f127d027e216910d10ed01c603885171279026e08884b8812f27644e683b31385024e6ce81491ba5021613e8a3e80fb1f3c5168a7503762af200dc4a9003501ee31b8af309362e6a03cc13b05be47d203bc1d1000101c61718209125501ae68d8d2f03da2f7a030c0610b5a24e2030c5ad0c1a01ac4a9807100c213648eb40718b5a1834037c4d1043101ae307820913c501863dd91a480672a740198b56808f194c2584033941e00cc258403f83562daa01dc62100dd00ce3298b5a804716b40df82bb0c06354a00bc1bf04ba16b456e894c802b00cc0118017002a16b40a140338046005400b85ad172e1f3a011c9e5038e09ac1658df10037247c49c81bb12110066268819e802f1eec00ac26b038e201c49282cb1be1002e5f98d9103e2364a000c0011b7500261ba8073015219f2000c019002a3314004800100be1bc2000c0170032386406e800b1c2e10040bb808b0002006c7b940018002006e0048019002a331470a801b23d614ea00dc00b1c2e0c747b88019138a3862000c019002a331400d8e1300a6005c70c84fb01ba05dc00086cd032e066c0aa82530136088c705401b8012006400a8cc5002e386427d800b1c2e024c37840099c2a0d8c00c8015198a005c70c84fb01ba05dc0058e1700020c7400d8e130012386c4e2872d1ee21b3c3a580971add006e0058e17063a005c00c8e1909f6037420083cb084a1d2c7b889c480130d8c00c8015198a005c70c84fb01ba05dc0008399072e0024366874b012e065a00cc01702ee002c70b803f1a4600ec70980430032006c0118363073e30ac70a80d500e61a045e240238076384c0058e17007e348c0198cc5079e310c34580231c2900ce00d803b1c2a00cc3f991b68067006400b81770016385c03d90811789008e00c800b1c2e005c20081770116019403d8694803700640058e170076384c00b840102ee022c01f8d231c36115c01c8c2b0066365c02384ab00c2008c7ba84d70036258a030c00b1c2e00ec7098017007e348c22b831b06c6090470a40479c36011c3ae803f1a46005c01d8e1308ae13e400d8492808f002c70b80170ee2085a019c0f302ae12b481c88c10aa50066051803f1a4600ec70980430016385c00c8c2b1c2a46dc01940198016385c01d8e130636005c01f8d2300320d8c1cf8e15101a386a00cc0191aca00fc691804701e601dc6cb4047803235940238e0b0076384c00b800b1c2e00fc69180611c423854035811d1c361fcc66281a1079e387c62190ad092101ae01f8d2302aa057433a8cc480c3002c70b8017080200fc691805d083a061427a8d9702ae059a023c001045e08c4708901d1c4100660058e170076384c01f8d23002e2efc0238c2b003233148f5803f1a4603c40058e1708020d8c0308e14808f1ab434180a3007e348c01d8e13008601b407b403b802e05dc01f8d23007601c46b28bbf1ebe1ab43668683008e08ac0518195060201f4615806b0f59011e00b80711aca00fc69180f1008e0d8c0058e17080205dc0458f3d04f603547059095185501c602383630076002c70b8017080205dc045807d1856017c0388d97030a01e42558f750a9e02141b784f5012313642184085800208ac064840f1c4208dc16c8e1080f3385403e80711b2e01dc0058e17008e01f461580d500be0d8c01d8017080205dc045836f0d2a13d439c8577079210c203bc101030a00fc000822b0192103c7108231046e382c70882d922b2004c3d040719856035401f8d2300be00ec0058e17002e10040bb808b095a20042a986b90d6602cc364822b032a0c04035c25120fa382a023c0cb0016385c01f8d23006a) (ReplayFast.packedGroup 6 0x3c3c06b811f001618cc01a809f01df0824566801d0c86185c22482dd1eea2b1204fc0d7032e40440058651023e00d40388f0f1d3618cc185809f015f3e347928643090211240d291290396012c1d3840d0a0a26a204fc21302e2082479d8249074214640ca8d1f03a206fc4a440359e1e194474d8633038e00d418581711e760104032c005038e0194684881516e101962e78a3703a233aa01acf0f0c6600d416e804197f611d424040358c2e0a14321400b832e40442af836301ae3c3c086800b21d602bc82d91d702de06f446d803512362d342fb879504121f8c47740359e1e416c02080350c7d01064dc803592360ba4276400b832e40442af80d71e1e0cbc00580af20b6475c2d68b4d013d002e7878633032e404456683930736035c0cc855f06c61144267844309aa13241a48ae30c86120c1f2802901de05fc5fd8b850a4a00d400581f700e2183400d8621037e08244c6897116064952005c041154606cc005815700e206fc475404180820434518882b02b2068c0328b6f063a0684394819b1865068e5b88c2e834301945b7831d1fc61ca45dc819b833a19aa0accb71186100d63288f0f006a308c6ca853f1b6500d631e8035183a307c0ac8b6e806b00d424a87610d0629dc0c580d91b6106660da8f8d0332110c3214199815e416c8eb81d1095e246a072c0e507de420a0bfc44d10e904fe6958d2d06f2349a080c1bf0b660ce414540d780e205fc26c819901ae18cc5cd40d781ae282c26b834b0ca2040418581a109a6068c0e3813f033647ac8e78b2a8347282c26984310359068608080d71416135c1a581bf12ce134c21880b523d6473c01f813f0f85040650584d70202134c218834b0345066e218812d12de066a0ccca0b09ae0d2c0aa86511e1e2fec0d081b702020c442698191036210c48388f19016a06640df8966836f064479241b19e1e2fec0d0863301ae064409c86990ab90666218834b025a25bc0cc8db08343282c26b834b1e1e184c53f84d302da10c479d81a28323040c55740d7941618cc26b84d308620d2c0d880d703222ef40414191838e068206bca0b0c66146c269843103623c3c0c880d70c3106c650581ad89ae0d2c01f81a3816a04b20d0c431025a25bc00d819b984237ec1c08e02833330847028dfb041e380a0bfc17f00e213644ca8f0f1296135c4be81bf0b5a18cc326855f12e60ce414a853302921e3c3c887450df6471449084d3131e1ec42668209130e0ecc4ce417f82fe14d40cbc633220506462268f0f02723f2c531417f80e240440bf8f0f06c606442af891502de247a0c8cf0f0dbe25240d1894e82ff3c3c0bf8d6d04260d8c03886332022135c2af83a109b2134c0c881970a1e23140b78789128e1eac0cc8463128506662df894e832f092479d897b032e07444a44197832a25c44c684211c4a115c71741959a56001469481d31a4d06466b080ff074505fe808855f06c601c40bf816f133618bc2df84d90c1a25c426984cd131a2614210920c82ff05fc787894882ff05fc787894e82ff143c46287890f5606fc2d68f0f0b7e117426984af0bce17a44a384f709f607c4608416f83a209d4317850f037e23143c387910dfa1dec370829b053e15042a181ff02fe08dc2e0825f02dd0076014801d1dee28020c7c2290096147a0c3cf8d227906166888d1906f2345a0c1c9d702222d920bec8e1076d05de12e895882e31df45a381f703e23422005c00b17ee07ac5fa416b9be638340f78b4a82d3110c1d14167932a23ac598894881a72b840698c0e82cb13545d090ea81a70e046ec40cd819a03640698bb6819b303c0668cc082bb14c44ab415b8c623c520a6c653029712c406e414992aa01c432980dd0962254a0a0c3330259042e08881bf051a042c1e886f88247048c038403b8b6200ea096c0dd12ce01c440f84b0824f06fc0384123837e0372090c5a50ac9043e3c481bf20a103c64f580dd9212037448085b301e2243c4888571172d03c60968909024203740788555120624042d980710c3a1fec3fb8ed91406070c0dc84b90a2637e4088810f0cda134c346890716be495480683dc8243049c244855f1da103c6093848901ba240448481230242242c31880f10abe1932078c90901ba24040918121121616cc30e89110ca61ed426784c91e2e14e407888fe825b194c48841278246242406e89010b66187448886530faa1e0c319812d0ae6049c47f89071776137427091cb120904b6091891112120374480861d0ca618cc09688fd0282133c48384d706ae2362079c6530f0a1f8438a86710dfe0b9c1b8830704c203ca096c1231222242430e80dd120216cc32986711df204b40a4855f0ae6193425188fe8293242453c81230602037448085b30c3a244432987850f561f5439a81410242242c78b88ff066a107c43188510dd60e3a0a0c9111212037448085b312061554302412d9212037448085b300e2424c09688f8824703740cf890e81bb0374268890681bb048c47e80711212244432984d911b2050406e88f48283048c26c88d91222194c47e89090c3a16b483a82e311f6082448685110a5d048e0918910825b01c4056812c8247050448784cb120a194c26c88d91212135426889031bf2241c21f84e1029223e42d68122829301c405685eb11f5050648487bb05c22442096caf911f5)) (q (ReplayFast.packedGroup 6 0x461a032c01d04fe0a04017804109aa133c31d84430992111426b849d033e04b4032808100d2121c15782a5061d01a6165895d15bd019613e812d0502054413f802f0c2a067c196841115623b7c04e8ac911e101061a18a56807b12ec0964031964e399a015c01d04fe072a00ec2090056007424e849b007a133c8e98b530c76135426b84c908d2042483380510596162c0e280931ca2374c57e812d066a2392015c01d093a00f45a9863b088600ac02087f88057007424e849b007a133c5a984d50056135c5b5819f025a257421880248057127424d84cf009a135c018401d807a007426791d30a42148c5a984d721d613540328135033e00bc1a48431239a257405881c50055019646791d2807b00748e98523007a43ac894801d007a43ac22184d70c7601a403283490ff100f624d8069036a135405f803c80d30d742678b5309aa45d42c581c5033e0edc031822923d6220426488ff167228242178a2a80c7067c25b8b270862381c63a8e3303da037200ec46b003900c62c5806a80572c9c6f2401d813e18ec8e9808300d20824086850d16a6110c10989af22ea1fe401880570092013c267811909aa080c092859d0b4200040d7907d119e3ecc053802b015e007460781ed1b85007626a806315a60072031c06303da2edc60a8bf10506301c11a817b0f8902be6c28da9196a2ffc6d78da31b6205ec11980ca814f20ac60b80a71b0a36a46d98bff1b5e368c6d58db71b6205ec1198381080647ca053c0cd051e029c05783a711fd02be570838701a5029e6008c15181a2fc4603819d08063cb2000c19f059625740008dc91b4e30146e68cb903da0f3c504406988861fe408c8068813f0d74041863b16a6110c04f91cf0b161fe402b83850259027e5a984430ff20d2402485870755020e8e9813508d6233a035c2cb22ea07145038b4480d3030427582f7023500f60a480710c1a2be2015cafd06c201c200fca710936007c31d844d026a121c251849f07220e5c244806900ca137414082cb21da00ac16f87bb007a1a4c67d406987322e6a032c065200e132c03290070c76113409a848714e20e5c1c88f8d093e128c244801f152e062426e813b065e0a3c0a780bf01da01c406e83f100d20adc0df91d7133225ec793898c80d31eec50a922f1311019624d8a70803f04d431d801f1735010609a8281005218ec0538de6803f1b6c00f403d98f21e7c4ae402b9cce314c6b98dd30566396a00fc135005618ec1dc8b9a801f016402583a6801715ac2ba89948013037403880090c6219342c180d71e1e002c4b3800f007a12dc5638083239e02040d581310172007c0c281e1027e07ac69a8d3106f234ca01ec03d008218c47e24041801e047c318864d007a160c4b38f0f12f62524475919f0df21d648ce843d0dce1b6422d403d801e18c43268f0f007a047c02084d11e1e18c4326800f007a160c08f896700ca41c47c6835103222a542a380a102e1019608f89671fbe263422681390fa2082c6ae84f909fa3562020c58312ce0d2c0208431016901063188583008241c4277817f152a3e3421a854701d605c2020c50b1c8a04e42268f9c807b003c318864d0b063c3c56681690992133c26a84431e1e2fec875852b02ca383c71d805320e22cbc518806b13aa273c27089ca801f18c432685831e1e043400791d68017035c00486310c9a160c2af800b103e1aea005c6310c9a160c787800b088629fc007c44309aa43ac71d8642801718c43268f0f0b5a06fc2af800b0a661e4437d828d2126414a005c337128a2ca437b878d017a2312004c19701ae3c3c319800b001205a4007401d88a218f400e803580e206fc4b8401d850607b401b801d006a48640c540359b7a32dc1e78dc0803b389c3e08e2e801f135422190110c660d8c3288f0f060243ac1cd8349170a01043218f8d006a0c2c5518a31149a0014007803d0b9e084c00e8175025d007667b81ed1795004e0318e76801f2f3467a8ce914b63ab2004c00b0c66035c787811f00122fec0078f3b003a35ac009401d832e404400783a104923cec787800917f6035c08f800b0abe02ba009c06502b223b2007c6511e1e002400580d7023e00740348013029201c478786331ad6003c32c84b080d30c4401a8f24801f2fec08f816680133c3c00e80d7023e002c0cb863306c618f418080ef00e205240048213001e35b40028041090612040b3843d089213740348bcf17922dc2034c2770f961f5c08085eb12ed003e08f86331e1e003c24184810892039404f826512d613c41f784da801f047c007802d00a20e9c1f88352801f3c3c009809e80130d8c0e3801b179a346467a8ce701aa05cc0ab80091a2e13f424b901b0b250026034800f1a2600c468a83ff0011055e67a836314b63a9c020881481df035c08f800b032e40442af86331e1e3cec12483a1008202bc0e381590b9e34446898d1719d2083467340af800a084c6b6819502de063c0e889b70eb626fa04fce9b02e100d60148f8d03ca05c200ec0d70016065c01a811f013e3c3c3288e9b202218cc56680ef061602bc1048171003a3cec12483a11e4a190c0ab8329090103be3198f0f01dd063e03689d1137a06fc92686dd040209340c7416f99e22e1c0e9884082b3071c00d881482af0fcc5b38972813f40442af8071134226543c58920806b) (ReplayFast.packedGroup 6 0x51410484cd010e022c7ea84f319c6338432f805c80ef33540f18cc680a301dc06284110412014203bc209078501ae59a8089011622fc45388b50c3e42d477f87010b662332034c891117e22d485a876f0e122f8c43d4065910a2f8c43540638112022c44b88b7015200cc6e290f080b70264044808b099a017402d8063112e228c45b80a90b5e43c406f87070bea4332031c0890116021c031873f21ae0194449405d8112022c46388bf114e42ec26b873f218a22d202dc4cd01320224045805b116e082402e88c280b70824045805b114216544524065910e228438790f080c702243818063112a22fc878888a80c71c0c77f8089011612cc25a82d3112101762cc87a30eda42d426b803280b7016c01888ba80b7022404584b30ed61d0c85d40598b522f92029c54f0c663f342438b6d018a130a028ce99078901367e0900b02a5010604381130b623aa2015c02b0082012e2508008808321e4020883b005602240458087098e133c45e88b3216a1d94868404189a600ae015804111ae00ac40d804110f222f4044808b096613843b4876f1df21c245f1888f0096234405f88830412219c8e288528097022c63840418012205c020849d102501262518008808301c404580890012122473790e102221fd426c8040805700ac02484cd0fe9012626484cb00e2204c00484890112021c08890d10d821d5423080418946050440740318116021c86b90e50b3100ae43c88d70ca61884018886700821974374802a808316c443340318c42235c329808b006236b446840318112082444789ed0b5a232a015c087043a232a00ac63d002900962da80250f762e5c109807c804b1eec2da81428003000426a801f0056135c22784cf0936110c53f84c91dbe42bc579807b026613cc0128a0b0052040c1a4864517f60cbc1638abb033e274c26484d5058e18b455d855f13ba276404b91008057007c018802b09ae079a015c03100560004197817d0ca6269a018c02b09aa007c4cc89710c4e16bc513830d0cae169a015c49b003e0024929402580f635c4227400194ae000426b87d28003007c0209253003e041c26a8a5709ae00c474d84cf0082126c26480c1000230ec1df822d004a1202000cab5033e00ac00080eb1fb50106018801f020e295c24d800904ce161c7ed83aa8063135c26a801f020e126c1148e9b0fd203c40188009058e03c2018d253059100ae16283b7144a282403b8ad6804b02ec3d34021840a00ba00fc01f003a00ac01080250c76110c50d402594ae135c02a91d3052e126c2218a552339008600f8031004a133c02c804b09aa10c42c78020804b110c31d904f003d0086134812c803f135c012801f09361354015801d0c76110c26784c908de474c026820500821494010811508fe35c476f8eb28083126c221919d089e35c46b383a6803f00ac00e863b0886010452b91d309ae0d2400f8a330b550096018802b003a110c26780510092135426491d3033e009431d8a8b033e00fc02984310da62c9c0318e8d11022872029c63b01560aac3698b272492120c3f789a31d210146018858b09aa133c018801d038a10c402888450a323a440cf8b2680a300ac00e863b23a62dec01591d3003a18ec221826900d600842d5404da2da0842012c431004901262c7803180621274015801d0c76110c26b84c908de06bc32691d3064e16ac2968a0b00922ecc29540498c76151c4678a711e4a0212018c49d0056007431d84d709aa43ac26481af0c9a474c13981a904220a5c2a388cf1f660212015c4d500560a0413f827d003a0134024849b14ae135c018811a809b1354015828104fe09f400e849d006247bc875404989aa135c0cf804904fe072c02881ab0fa600ac267828f042604b402682a50b1e1b4c2188b271021012613e801d00561324267819f025a09fc1088b2521d647ac024804d0546163c3698062809b163c1bd4049899e09fc13e801d0c76110c6ba8f691fa2030c0638b630622073c27982cb164e288a015c28104fe007402689ff00a600bc1a2834323d6133c024835d033e10c42c7802b164e1b4c15282a3054231d47468e711d0e37946c18e3301aa022c1ff8b1280930204026827f0502014c01784cf068647ac1a2801d059600ae218858f134a01240154053809a09fc140802f003a09f40168b24809b09fc13e801d176501264d985cd03be0ac2018c4d7176643ac7738210805707142c28b2c804b1b4c018401d8056007414091ed004900ae26a8025003a015c02a8615009e132411480490042110c015849b045a168c31d8483074e04dc02e402b804a015c2678049025a10c423580b4804b00ac26a84cf004a016402590eb14ae04b421884bb209a09a2012c01d0c2a00ac01084d50992020426b84cf033e013404a87e900a6295c096822300b6168c52284bb05420094188895c80b730ec75c8bd4809b00ac00e82030452013452b84b700b5013631d844306920134234812d237e120c09b82a512d6156a015c4d7003a09fc140802b005e0194040861513fe168c02084d5099e09f40cf84c900d204b44ae807e810318ec221849d14be06ba034c01d04fe0a04017827d0992019430a89ff0b46010426a84cf06ba01a203fc07f00d62a0c0bc820b0c9601a203fc41d157101ae8f58b8b00fd01a60cf8b05163616e44c88b270da6))) (q (q (ReplayFast.packedGroup 6 0x2ec28d8aab2122018205ec43f013102ee05d8051133502ee05d8051132d02ee0288a53024102de89285f8816b132401540b1a3d608a459280e7223d01460cf8095104e16b402840af8ca60c1c7fd85f10e2502ae263802a814f393c72484ad1b310296310867a813f02d41d3812c80c71954031409d94be186204cc4cd0055025e86e84468033067c4138019025a40844cd898d08760256265802a812716b4047c575011209748e040178aea005a043c41f025900ae015865300e2021c06e408b866e04b2031c5a500c901860308062811306fc4d8408789622612042c0331b8e01c2041c33908a90206577807d0cf22af203fc5bb14c901ee5738b8c80ef12c40384075a4361c6c018405b8c420bbc02d406b9af204445728a210ade2df2034c06123e100960128af080a301440124067962e194c58a89fb09622a32026c8c523420132032ced50c120d1a031c0250f7e1eec30d8785172e195c015402580c6007c3dd8f8f124e00944cd40638f763e3c4888061133615e4038405d942e12c45524013834e165c0e484708007000c009405b800603ca01cc00300710166001850280a7000c81e404d896206fc907404184123df2015cb75155a287c25885ff0c0604a2014c5b103260bb2008c391086100364cc89a70ca601c4258890e8007000c00687bf01ee233442a810510f50036038800d0e0a2f8c01486f3002200ac42c80412126007443e40418e0a2f8c006804d037e210a015c7050dc6021c10e804c801b00ac006800306020052015c209002100a63828011005200ac02e8209111100ae0148003033e0044104802b09b2014a015c05910e100a6371800d010e00a4015885d2372211a015c0290dc60034043802b043a46e441f402b90ae022c0448767216a217c35f808721a2133441840298dc60034043811310c10046015802900c6229402087bf0e82004402d88ae8083018c02080028023133c015802900c62294001800d06020c143dd80251186219407a801080c7018c0154029805600a4031c08b1afd010607b88d28053234c001800d01ee1efc35f80291186058426c8838805300ac2d6800301ee1efc3298cff0051004600f88ae801b018c001804101ee004400680a510f602240328854801b000c02080f70f7621ec42a88d3037e0032032c891037e38fa031c003008203dc466405d97c621ba02dc08b010e16cc87940538e0a1afc044808717c6016a026c87117c62232020c0410f7e014c02e8003104e1c1443f88c9119a0134044827880bb19542d291ff0005016e868883280a7000c41388610b62000c41387bf0dc6021c10d8257109901463df861b22f5010600887bf008216b4382879d216e014402980598e7621a2029c00317c615e44214051800602fc49e8579109d01063df870510e22f8c44680bf0057232402088cc802321ac015885b0b62021c00887bf0dc62262020c0030116360407b402b811600443df879d113a166444d820900221efc38280648023000c07b889c801b30dc87f90b6800700ac404800d00061ff2006c7fb002200340384011837601c2006c62104b6021c03a86030081000e006881b00062cd400888b90006134426788a100a622a2008c01100062cd4044808b00a2016426786611159016602984cf1025014602c876f0d8e022404384d100a2434443640598112022c85a805189a2133c44f4029899e22ba006c0290fea20b4044808b001a058435e8eff09661b1c0018b35006222e2006c02b1011000e001887b000600ac44e800d0112131c46381610326132436088b51df21d540af85291199003600180291079000e2658003005600343298893217616bc3a1805080a7022c04385b3067243dc88440038112003400881610d7a1c0c87886c70006194c018804d84122232018c61d0539004601487f4801b00ac02980030412003426380a8801b022487887050e2a0b8c2638f8b1095000e01484cb00b200c400184c71185000e3298029011616942cc85bd0f4a1e8c3cd879d0d8e1d143d5880f000620dc932882e80071694008800d00060224045808707b6442486a83551afe058c20f8341011e045a018c65300b61694018804d1069016e41c88a502c242cc85d404d8116058436186c70f36013202cc4cb0056226c449802b0062014e263889680a30d544354029905200ac26984d70052133459a89e3194a1ff400d80db1d5501362cd85f30cb900a626c84cd00a2016c026882b0a9e00a4045808719c218cc26b8481090e128c2268153155232fc66e84fb00c6231a026c02900a2133402c80c7018a104c17d805d009a0eec02940598c6601442668b1f00b2436c02e912b0986182c026405d80520144266805b0112022c0438cb11966329c32f84d700d1016626c802900a2133454991e516da014c014805100b602240438ca90112021c26b8b7913c23bbc65385df044100a6266805b0112021c3198029016e03140c4818d105613640b68c9f193a32ac35784a3159e2acc5da82b3195d00a6266805100b62d04319882b02a644ac25f80290c3213cc043808b018e10541fa80771045014626c84cd00a2016c04384cd0112022c41582d90412334c02e8cbf09ae01ac02c8817101e204c41285a900cd0166044808b010e197c671840f19ba13ec45188b700b2230a02ec05b010e022c41582d919a6) (ReplayFast.packedGroup 6 0x3c28f4025800203744cd8177132a38dc2df8c631cd1006e00d8e670016037200dc00d08ee005600a8e631caa02ec0378c4d158e392a00ac00d235600046e78013002a34f400d815d004a00fc72540258026000406e807120962bf40df8df680372cf40098e4b09b2030200ac3c7239e00f2008c5af0185002603485af010d001e000800700122d8454f80110cd200541048b5d0b4a16f48eb8388802b2a7c5b0865314b2475c07d4011800232940338b610ca63e2c38987190e363a843c187b7166e13440198193002202bc33385d90a0100465b08653004a2cdc65287b680132844003c007006602ac32b805d029a01c2003c007000216b40338193142e01d42ba82f90cae108404a8b3a800f000432980670326187415c80310b5a01d401487930e363fec18489df13ee08243ee8a1280030004009897b01ba00040098071008e260a000c0010cae026400080070ca6004c48d4007801a180c30080711eb60022000c007001a010c038801501ba004c000811100121224180808511ca1fc48eb83390aea043c3bf87ab00b1001e006804300e2005430680dd000204440048489060200444c6881d12e2001c0a48b33163219dc3bf80cd00b1001e00a8001131a010c4b88007013208244cb85c71335004600680130086004402485fa8023003403880dd037e15d400484890a661e3c3ac80bd08b1001e0068043000e01c400a80dd0002002432581c70036012c01d891f123a24642ba84210672381c0088dfc8097003400380dd058201c425889488087005403880dd00261364020c4b123ad00560068007058201042d885ad002a290c006800900e2122408e8095149d005600685ad0b5e169400480710912005408e809512e100560068007058201c400484890086025434b801515d9010e006800705822b52020c00d001212240328070800f00340038042807f022c8eb400781ba0134006804b08ee010400380bf0026018c03e81c71f1a412c46a8d37014600fc5e9407d817e004c08f8d0c80c700348da80bf001212240098df70f7202ca025c00d08ee01040038071037e2814025806300fa01e48d5800d140a01c4004848900ca02a40708697012901f600691b5017e00242448013023e02ca031c00d00e21884004848900262d8457f8f890df21bec3c187b7166e13440198079004a13fa025c071037e02fc0504041817e01c402581bf014201c402581bf002601044bd800d00e206fc0568477017e004c0318ae509a20d2c56a811f028234da031c00d00e206fc23b8009091209d408e90e30282018404a8b4280c346ac0064041801a02b4020877f0de61d4c006807100121224009919f05123d8c56d4041801a004c23b8079015a46d42af80710012122427f8315061e0934179806100fa2d8403180411729018603886210ca6138487e809511620824527404b801a013423b80bf0026047c686904b0356012a026c013017e01c40538a4100c217fc02640a7817e01c432984b10143004c8eb4061802602fc03884b11481001e00691ab08620fac00687d100c20c544da921f1d8603a421c84310f3202c4003858880c31f4421880bf07c2025418a80610142029a05fc0bf09b2004c1a584d3017e1364218801312c2030472540cd809201a205fc049001901ee03d807f18d102d674380bf18e9029e05a80a6819727f451440b58c4a02fc05a40c7823e340a043c0871b4102d672c8d9b095a394a025c04b1a6d02760a58070803f2f6c6ad80971a99004e006849d0012004c16181ae8027007c22180b509aa003424e81af2132157c0098a4f0036195c31d8b810a1a0272009c4cf001a127400484d7003e110c31d801315fa09ac4f2801b1b490316239809e818701a404385ee818317ec4b6404b97a602fc69c4001899e134c025800080e70d8c039401d86c6007205fc36b025902ee1ba812c81470df4096409786ee04b2040c373025901fe1b4812c80f70e0c0964079884604b2037c367025901ae245812c80d315fc09640618956053a015c147005501462d69264808718cc32740278d8a01e483a400180021a4a00ec001092d0036000800c803301fc03d40018cca000200ac2091595000600a8051003a0064000804300e2009c31e8a270e1a1c2c4df8adb0b5e01ac2688ad48087005400e80190002028a00ec19f0176005400e87bb004e014431e811f23ae161c69f80430596122405f8068808701448eb811f00de357a002c3d5000900962708094802b009c06e8051004a005451e9143156d00560128015003603742be80270176014445586790086450c52180bf1491010e57580bf161500962ed80dd0afa009c01287bf0de6014455e8a4100fa0a32013c19f0996014426884d50432014403080bb0c6e29f401380dd012e1ef4750857d0182010c04040c195ca01c401d8a66808700ac7b585b90255009e05d820900a2018400c8363017603740cf84d509a2009c5868aef17062d8478987bf0ece010c265802b09b2453409e89d480871d9c3a9848d0792164402884cb0056137c26c82930dda2754021813d12fd009e05d806100a2030c2dc80dd0afa067c2688f8f0f7a3a8406087e5004e3dac26e802b077a2ba2061c51b0675030603086370176080c28d8ea5040e0782030c19f09a2067c030827d0f76014426a821900d30144502806880c3)) (q (ReplayFast.packedGroup 6 0xa2004c07100062e4400285ad01ba06fc26c8083169d000e5c8800901ba01c40df80050036017c001855f04ba16b4044808f0dba1c543d580d903fe3e2c90d8051046a05d427e83fd0072042c02940098012016400040098036000406e800d00e2001c00b89948003000400486570131002604e80dd000201c400d8621001213644b8400b8026060a002c01316c90006000801101b9000600080710036188406e8971001e266a000c001001623aa000c0130036002c06e825d007a00040358013007a01c408880048003004c038801b001600f406e811104ba00040c98005800a2632000c01300e200f408880030002031a005c4d10006157c038801b01ba06fc0058013006601e4049401180e200640238010803301c40df80030abe002e0458eda800f00640268019000e23ac038853501ba266c2df86530016029426c860c800f004c06e825d02aa047c00380710222006429a800500fa33e40378d070b7e266a00cc0710046037200ac0430005004600980148007004426c80028023183403880dd0022012402686530575004600980dd009e00743068003194a01c4012801113360bc404740118026194c12e81810f6a1c0406884b105be19dc77f814912e225ec008802b00da2632001c013004201c400f8111004e047c65280dd0032032448f899b009a028c329800500fa341467c91c300d2020430785e30406109c001401f803e0372013c02100e21834013802d0096237c02d88f2805b004c3068ca500e200b404d4027802618340108ca500e2015c06e801f0222026c7bb80c102920324036899b009a26343298026803f007c038402d822200a4229802d0ca627d490887551292117c4a1402d929e266c3c0897480530194300860323150086009803a800300d4000401f91d6011c479401d807e0002007c65300110016003811f003a020404380dd00e21344306809b019202844f78971001e038c002401d800e047c5d280dd00e213443068cff0fd6026c3d581230182266c03191131329006603882130032037400e8255023e00dc5d280fa803b006406e80710092194c07d4019803237e41098037038e01c40dd82551752010200ac0071391000602e8059003a0054030800109b2258200ec0610122000200dc07101ba0124023804c8003004c000805900b900060308001010a475c6fc80790b5a01c4047807e8003017408f848919f601cc03e8001011611843ab878d019601c200cc07f00e1000e001800f048e000c00e8015006a003c8e7801b003100760078003239e091c04f401b80f602d200ccc5f1cfa025c739400381ba004c00780150006358404a80f9005d000e001801d001e006c00c8c33187e07ac6108055005a3e3401081c68033000c00e800f0036007c0218087006e121463b8187184208240938018803f30cc01481871841000e00e800f0036019c0c38c210062010c00a81871842400c08f8c3303d630fc01b84d915ee317c0228213010e02040ce8155007e0a3c242807518ee315c00f82351786303c0678175011a1a3434486d5000617040ed4067803a003c00a803f1fb6015c6b080f901fa019c15f402f80b22e6a00ec00f003a3f6c05c80131ac248cc07f81e301f201648ce401d801e006c009801d1ada029c00a82a70546010c01783a8814f08ec91981e2800300040ae40a3800205da006c15b001902860008238812b00045e8408780022dca040c0011f6d01fe000864880fb000457e407580023e9a039c001182d01be0008c6280db2e24006406780022982031c42900190176328800c80b3128c00640578c6a0032027c6330019013600089588097000447140498002257a021c583001900de000826a806b192c006401d9e9a308461f81f918ea0124006401b801e01b400e801b01ba00d4000800d002a2f440c38ee5094a119c1d74035806237ac0fa8e06803f003402786352006493c4f98a9a8037003400e804300da003c00a80350476006c53581e308ce48cc25283ae803700740078043006a006c00a806d001a0a9c151801f005f0034000823b201209ac0ee863500ae119c193802f016e3e344f88b24806b390c06e81fb1e9a37ca00ec00d0086003c2c1804b22ea003400a864b003a38bc03684671c4a004c062811f1c62370c0aa820e803b003400a80dd0c9638bc5d78bb10c8e157c7728deb006e370c06a80730d06004c3b0801d023e0bfc26c8034809701c406e81ed0086003c3d4855f148e00042af804d0bde012c588404d801a157c2f685831d3a17bc00c804d172229bc38b8209161501362df86d70097135426c811e80870134009800d008603740fe81f71c0e37ac024c58322e9010e0c3800e803f128c1d7400f801a005400f80430c960124025800f039501360f880dc80970694024cd1700920374699800d0002007c0218b731f6e160c8ba8d2b03da2bd45ed404981ba003468b801f0086160c0f591751a55010e0069011003f003400f8d5b0166353405d8bdb0492003400f8d5b016635140378d4c803f157c6a6801f010201fc6ab8f231a8900fe00082c2807b001c4e3403b800e239a015c27d05ba04ec7d4802a806300a471981fb03f230cc7c3816a805307bc0f681eb18ea3e1c721402595b2003200dc001058600560068015005237dc00d858300e203740df80248053003400a84a3002a) (ReplayFast.packedGroup 1 0x20054003800301ba194c03b89948007001c038800317220014004800b0b5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27860 : (runProg 6 (evenMask 217) (s27860,get4 s27860 0) p27860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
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
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h64 h76 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s27860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3990 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z996 u28 28),(R (R Z5132 u84 84) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),(R Z6780 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z7555,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4362,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5321 u90 90) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6886 u80 80),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3353,Z7813,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R Z5550 u127 127),Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7077 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R u7 Z723 7),(R (R Z4866 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z5841 u114 114),Z1833,Z1833⟩,⟨Z2686,Z7283,Z2686,Z2686⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4030 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1103 85),(R (R Z5172 u84 84) u114 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u56 Z2044 56),Z6801,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z297 u69 69),Z4523,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1368,(R Z5378 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2274 107),Z6918,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3413⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4779 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1675 1),(R (R Z5642 u114 114) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),Z7096,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1863,Z6029,Z1863,Z1863⟩,⟨(R u85 Z2764 85),(R Z7378 u99 99),(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5207 u90 90) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u57 Z2093 57),Z6835,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7713 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R Z5413 u90 90),Z1427,Z1427⟩,⟨Z2336,(R Z6941 u80 80),Z2336,Z2336⟩,Z3454⟩,⟨⟨Z621,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z621,Z621⟩,⟨Z1736,Z5730,Z1736,Z1736⟩,⟨Z2635,(R Z7145 u99 99),Z2635,Z2635⟩,Z3672⟩,⟨⟨Z882,(R Z5001 u127 127),Z882,Z882⟩,⟨(R Z1920 u69 69),Z6725,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u56 Z2831 56),(R Z7417 u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1202 56),Z5288,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2162 u46 46),Z6859,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7755 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4737 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1554,(R Z5482 u114 114),Z1554,Z1554⟩,⟨Z2404,Z7024,Z2404,Z2404⟩,Z3515⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1791 u43 43),(R (R Z5778 u114 114) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2667 56),(R (R Z7195 u80 80) u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3729⟩,⟨⟨(R Z964 u84 84),(R Z5065 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u110 Z1952 110),Z6746,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u56 Z2888 56),(R (R Z7472 u80 80) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3999 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1058 85),(R Z5146 u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1997 7),(R Z6785 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z7566,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4383,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5333 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R Z6891 u28 28),Z2242,Z2242⟩,⟨Z3372,(R Z7827 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5571 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2491 110),Z7082,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R (R Z4881 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,(R Z5849 u127 127),Z1837,Z1837⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z7297 u28 28) u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4043 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5179 u84 84) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2058,Z6807,Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z7613 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4559,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1373,(R Z5393 u90 90),Z1373,Z1373⟩,⟨(R Z2294 u76 76),Z6924,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3424⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),Z5670,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z7100 u99 99),Z2579,Z2579⟩,Z3644⟩,⟨⟨(R u65 Z847 65),(R Z4904 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u99 99),Z6359,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2780 62),(R Z7402 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4162 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R Z5229 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6841 u28 28) u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3107,(R Z7742 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4679 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5421,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6993 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3469⟩,⟨⟨Z644,(R (R (R Z4807 u12 12) u76 76) u114 114),Z644,Z644⟩,⟨Z1753,(R Z5741 u114 114),Z1753,Z1753⟩,⟨Z2644,Z7149,Z2644,Z2644⟩,Z3690⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5020 u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1924,Z6732,Z1924,Z1924⟩,⟨Z2838,(R (R Z7445 u28 28) u80 80),Z2838,Z2838⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1229 u84 84),Z5294,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 Z2173 110),(R Z6864 u99 99),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3318,(R Z7762 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4744 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1566,(R Z5493 u127 127),Z1566,Z1566⟩,⟨(R Z2426 u43 43),Z7054,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3534⟩,⟨⟨(R u110 Z687 110),(R (R Z4847 u12 12) u76 76),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1821,(R Z5785 u127 127),Z1821,Z1821⟩,⟨(R u56 Z2672 56),(R Z7241 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3737⟩,⟨⟨Z969,(R (R Z5072 u84 84) u127 127),Z969,Z969⟩,⟨(R u110 Z1959 110),(R Z6757 u99 99),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7491 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4010 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5151 u84 84) u114 114),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2018 71),(R Z6789 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4419 u127 127),Z270,Z270⟩,⟨Z1352,(R (R Z5357 u90 90) u114 114),Z1352,Z1352⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,⟨Z3380,Z7848,Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z459,Z459⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5602 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z7087,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨Z761,(R (R Z4887 u12 12) u76 76),Z761,Z761⟩,⟨Z1855,(R (R Z5856 u114 114) u127 127),Z1855,Z1855⟩,⟨Z2719,Z7307,Z2719,Z2719⟩,Z3783⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z5188 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),Z6812,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z7624,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4582,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,(R Z5399 u90 90),Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z6929,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3430⟩,⟨⟨Z531,(R (R (R Z4788 u12 12) u76 76) u90 90),Z531,Z531⟩,⟨Z1713,Z5700,Z1713,Z1713⟩,⟨Z2585,Z7120,Z2585,Z2585⟩,Z3651⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z4921 u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1871,Z6431,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7406 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,Z5264,Z1187,Z1187⟩,⟨Z2136,(R Z6845 u28 28),Z2136,Z2136⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7746 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4715,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z5437 u114 114),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6999 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3475⟩,⟨⟨(R Z650 u69 69),(R (R Z4816 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1762 u114 114),(R Z5749 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2657,(R Z7155 u99 99),Z2657,Z2657⟩,Z3707⟩,⟨⟨Z926,(R Z5042 u114 114),Z926,Z926⟩,⟨Z1934,Z6737,Z1934,Z1934⟩,⟨(R Z2874 u120 120),(R (R Z7449 u28 28) u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4291 u90 90) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5299 u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2186 u122 122),Z6870,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,Z7789,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1580,(R Z5502 u127 127),Z1580,Z1580⟩,⟨(R u107 Z2434 107),(R Z7061 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3563⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5824 u114 114),Z1825,Z1825⟩,⟨(R u56 Z2677 56),(R Z7253 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3750⟩,⟨⟨Z976,(R (R Z5086 u84 84) u90 90),Z976,Z976⟩,⟨(R u110 Z1968 110),(R Z6764 u80 80),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2933 57),(R Z7512 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4022 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5167 u84 84),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u56 Z2036 56),Z6795,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z293,(R Z4447 u114 114),Z293,Z293⟩,⟨Z1361,(R (R Z5372 u90 90) u127 127),Z1361,Z1361⟩,⟨(R u107 Z2269 107),Z6899,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3386⟩,⟨⟨Z484,(R (R Z4773 u12 12) u76 76),Z484,Z484⟩,⟨(R u1 Z1663 1),(R Z5626 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z7091,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3618⟩,⟨⟨Z782,(R (R (R Z4892 u12 12) u76 76) u114 114),Z782,Z782⟩,⟨Z1859,(R Z5868 u127 127),Z1859,Z1859⟩,⟨(R Z2743 u21 21),(R Z7354 u28 28),(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5200 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2081 u120 120),Z6817,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),(R Z7693 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4627 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R (R Z5404 u90 90) u114 114),Z1389,Z1389⟩,⟨(R u110 Z2328 110),(R (R Z6936 u28 28) u80 80),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3446⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨Z2620,(R (R Z7130 u28 28) u99 99),Z2620,Z2620⟩,Z3663⟩,⟨⟨Z873,(R Z4938 u90 90),Z873,Z873⟩,⟨Z1897,Z6718,Z1897,Z1897⟩,⟨Z2825,(R Z7412 u80 80),Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R Z5271 u114 114),Z1196,Z1196⟩,⟨(R Z2157 u46 46),Z6852,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7751 u28 28) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1487 85),Z5466,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7018 u99 99),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3505⟩,⟨⟨Z654,(R (R (R Z4832 u12 12) u76 76) u114 114),Z654,Z654⟩,⟨(R Z1787 u43 43),Z5772,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u99 99),Z7164,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3713⟩,⟨⟨Z942,Z5052,Z942,Z942⟩,⟨(R Z1948 u46 46),(R Z6741 u99 99),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2881 56),(R Z7463 u80 80),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3878⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4307 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),Z5308,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2222 107),Z6879,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3339,(R Z7801 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1600,Z5511,Z1600,Z1600⟩,⟨Z2461,(R Z7071 u80 80),Z2461,Z2461⟩,Z3569⟩,⟨⟨(R u7 Z716 7),(R (R Z4861 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5834 u127 127),Z1829,Z1829⟩,⟨Z2681,Z7268,Z2681,Z2681⟩,Z3756⟩,⟨⟨Z983,(R Z5108 u84 84),Z983,Z983⟩,⟨(R u7 Z1984 7),(R Z6769 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z7529 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1053 85),(R Z5133 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1993 7),(R Z6782 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z7557,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4363,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R Z5323 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6887,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3355,(R Z7823 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1614,(R Z5560 u114 114),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7078 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,(R (R Z5842 u114 114) u127 127),Z1834,Z1834⟩,⟨Z2700,Z7285,Z2700,Z2700⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4031 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1105 85),(R Z5174 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u56 Z2047 56),Z6802,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,(R Z7605 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4527,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,(R Z5380 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2276 107),Z6919,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3415⟩,⟨⟨(R Z491 u90 90),(R (R Z4780 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5649 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R (R Z4899 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1864,Z6031,Z1864,Z1864⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7398 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4135 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5216 u114 114),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6837,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7725,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4659,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5414 u90 90) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z6957,Z2339,Z2339⟩,Z3455⟩,⟨⟨Z625,(R (R Z4802 u12 12) u76 76),Z625,Z625⟩,⟨Z1740,(R Z5732 u114 114),Z1740,Z1740⟩,⟨Z2637,Z7146,Z2637,Z2637⟩,Z3675⟩,⟨⟨Z884,Z5010,Z884,Z884⟩,⟨(R Z1921 u69 69),Z6726,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u56 Z2832 56),(R Z7418 u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4237,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,Z5290,Z1203,Z1203⟩,⟨Z2164,Z6860,Z2164,Z2164⟩,⟨(R Z3233 u64 64),(R Z7759 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4738 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,Z5486,Z1557,Z1557⟩,⟨(R Z2422 u43 43),Z7026,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3528⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2669,Z7213,Z2669,Z2669⟩,Z3732⟩,⟨⟨(R Z966 u84 84),(R Z5066 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z6747,Z1954,Z1954⟩,⟨(R u56 Z2890 56),(R Z7479 u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4002 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1064 85),(R (R Z5147 u84 84) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u71 Z2007 71),(R (R Z6786 u80 80) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),(R Z7578 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4391,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5339 u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z6892,Z2253,Z2253⟩,⟨Z3373,(R Z7828 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R (R Z4763 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨Z1637,(R Z5572 u114 114),Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u128 128),Z7084,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3609⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,(R Z5852 u127 127),Z1838,Z1838⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7299 u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5181 u84 84) u114 114),Z1129,Z1129⟩,⟨Z2067,(R Z6808 u28 28),Z2067,Z2067⟩,⟨(R u57 Z3029 57),(R Z7614 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4562,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1375,(R Z5395 u90 90),Z1375,Z1375⟩,⟨Z2295,(R Z6925 u99 99),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u65 Z1704 65),Z5691,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z7102,Z2581,Z2581⟩,Z3645⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z4905 u84 84) u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1868 u99 99),(R Z6409 u28 28),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u62 Z2781 62),(R Z7403 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4163 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z5241 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6842 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3117,(R Z7743 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z334,(R Z4687 u114 114),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5425 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z6994 u28 28) u99 99),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3470⟩,⟨⟨(R Z646 u69 69),(R (R Z4808 u12 12) u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1759 u114 114),(R (R Z5742 u114 114) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2646,Z7150,Z2646,Z2646⟩,Z3691⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5030 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1925,(R Z6733 u80 80),Z1925,Z1925⟩,⟨Z2863,(R (R (R Z7446 u28 28) u80 80) u99 99),Z2863,Z2863⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5296,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u110 Z2175 110),(R Z6865 u99 99),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3319,(R Z7768 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1571,(R Z5494 u114 114),Z1571,Z1571⟩,⟨(R Z2427 u43 43),Z7055,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3547⟩,⟨⟨(R u110 Z696 110),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1822,(R Z5788 u127 127),Z1822,Z1822⟩,⟨(R u56 Z2673 56),(R Z7249 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3738⟩,⟨⟨Z971,(R (R Z5081 u84 84) u90 90),Z971,Z971⟩,⟨(R u110 Z1961 110),Z6759,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7496,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4011 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5153 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6791 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,Z4427,Z271,Z271⟩,⟨Z1355,(R Z5363 u90 90),Z1355,Z1355⟩,⟨(R (R Z2264 u12 12) u43 43),Z6896,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3382⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5607 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),(R Z7088 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3614⟩,⟨⟨Z774,(R (R (R Z4888 u12 12) u76 76) u127 127),Z774,Z774⟩,⟨Z1856,(R Z5858 u114 114),Z1856,Z1856⟩,⟨Z2731,Z7309,Z2731,Z2731⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4067,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R (R Z5189 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,Z6813,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7625,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4583,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5401 u90 90),Z1384,Z1384⟩,⟨(R Z2319 u46 46),Z6931,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3441⟩,⟨⟨(R u107 Z532 107),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1723,(R Z5701 u127 127),Z1723,Z1723⟩,⟨Z2586,Z7123,Z2586,Z2586⟩,Z3656⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z4931 u114 114),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R Z7407 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1191 56),Z5266,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2138,(R Z6846 u28 28),Z2138,Z2138⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7748 u28 28) u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4719 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5453 u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7003,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3498⟩,⟨⟨(R Z651 u69 69),(R (R (R Z4820 u12 12) u76 76) u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1763 u114 114),(R Z5762 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2660 u99 99),(R Z7156 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3708⟩,⟨⟨Z928,(R Z5045 u114 114),Z928,Z928⟩,⟨Z1936,(R Z6738 u28 28),Z1936,Z1936⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7451 u28 28) u80 80),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4297 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,(R Z5301 u114 114),Z1235,Z1235⟩,⟨(R u107 Z2216 107),Z6874,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3326,(R Z7798 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,Z5504,Z1582,Z1582⟩,⟨(R Z2451 u127 127),Z7063,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3564⟩,⟨⟨(R u7 Z710 7),(R (R Z4854 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,(R Z5826 u114 114),Z1826,Z1826⟩,⟨(R u56 Z2678 56),(R Z7255 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3752⟩,⟨⟨Z977,(R (R (R Z5087 u84 84) u90 90) u127 127),Z977,Z977⟩,⟨(R Z1973 u118 118),Z6765,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2935 57),Z7517,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4023 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1100 u21 21) u30 30),(R Z5168 u84 84),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u56 Z2038 56),(R Z6796 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z294 u69 69),Z4455,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1363 u28 28),(R Z5374 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2270 107),Z6900,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3388⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4774 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5631 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7092,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1860,(R Z5871 u127 127),Z1860,Z1860⟩,⟨(R Z2744 u21 21),(R (R Z7355 u28 28) u99 99),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5201 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z6829 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7695 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R (R Z5406 u90 90) u114 114),Z1390,Z1390⟩,⟨(R u110 Z2330 110),(R Z6938 u80 80),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3449⟩,⟨⟨Z599,(R (R (R Z4794 u12 12) u76 76) u90 90),Z599,Z599⟩,⟨Z1732,(R Z5716 u127 127),Z1732,Z1732⟩,⟨Z2623,(R Z7131 u28 28),Z2623,Z2623⟩,Z3665⟩,⟨⟨Z875,(R (R Z4946 u90 90) u114 114),Z875,Z875⟩,⟨Z1900,(R Z6721 u28 28),Z1900,Z1900⟩,⟨(R u56 Z2826 56),(R (R Z7413 u28 28) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4203,Z87,Z87⟩,⟨(R u56 Z1197 56),Z5273,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2159 u46 46),(R Z6856 u99 99),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z3181 62),(R (R Z7752 u28 28) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4734 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 Z1490 85),(R Z5467 u114 114),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u110 Z2396 110),(R Z7020 u99 99),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3506⟩,⟨⟨Z657,(R (R Z4834 u12 12) u76 76),Z657,Z657⟩,⟨Z1788,(R Z5773 u127 127),Z1788,Z1788⟩,⟨(R Z2664 u99 99),Z7165,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3715⟩,⟨⟨Z943,(R Z5053 u127 127),Z943,Z943⟩,⟨(R Z1949 u46 46),Z6743,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2882 56),(R Z7464 u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4311 u90 90) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1253 57),(R Z5309 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2228 107),Z6883,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3341,Z7808,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u127 127),(R Z5515 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2463,(R (R Z7072 u28 28) u80 80),Z2463,Z2463⟩,Z3570⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,(R Z5837 u127 127),Z1830,Z1830⟩,⟨(R u56 Z2683 56),(R Z7273 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3757⟩,⟨⟨Z986,(R Z5117 u84 84),Z986,Z986⟩,⟨(R u7 Z1986 7),Z6771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7541,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3997 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1054 85),(R Z5136 u84 84),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1995 7),(R (R Z6783 u28 28) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7558,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4371,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1280 121),(R Z5325 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6888,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3357,(R Z7824 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2482 110),(R Z7080 u80 80),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z5845,Z1835,Z1835⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7293 u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4035 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1108 85),(R (R Z5177 u84 84) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2052,Z6804,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z7607,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4539,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1370,(R (R Z5381 u90 90) u127 127),Z1370,Z1370⟩,⟨Z2282,(R Z6922 u28 28),Z2282,Z2282⟩,Z3420⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4782 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5652 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u114 114),Z7098,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3641⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1865 u99 99),Z6127,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7400 u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5218,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2117 121),(R Z6839 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7736 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6961 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩,⟨⟨Z628,(R (R Z4803 u12 12) u76 76),Z628,Z628⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨Z2640,Z7147,Z2640,Z2640⟩,Z3677⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5011 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u69 69),Z6727,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u56 Z2834 56),(R Z7419 u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,(R Z5291 u127 127),Z1210,Z1210⟩,⟨Z2166,Z6861,Z2166,Z2166⟩,⟨(R Z3234 u64 64),(R Z7760 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4740 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1558,(R Z5488 u114 114),Z1558,Z1558⟩,⟨(R Z2423 u43 43),Z7029,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3530⟩,⟨⟨Z683,(R (R Z4842 u12 12) u76 76),Z683,Z683⟩,⟨Z1819,(R Z5782 u127 127),Z1819,Z1819⟩,⟨Z2670,(R Z7217 u28 28),Z2670,Z2670⟩,Z3733⟩,⟨⟨(R Z967 u84 84),(R (R Z5067 u84 84) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 Z1955 110),(R Z6754 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u56 Z2897 56),(R Z7481 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4006 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5149 u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u71 Z2012 71),(R Z6787 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7583,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4399 u114 114),Z268,Z268⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5342 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z6893,Z2254,Z2254⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨Z440,(R (R (R Z4764 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5576 u114 114) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,(R Z7085 u28 28),Z2507,Z2507⟩,Z3610⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1839,(R Z5853 u114 114),Z1839,Z1839⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7300 u80 80) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,Z6810,Z2069,Z2069⟩,⟨(R u57 Z3031 57),(R Z7616 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4567 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1376,(R (R Z5396 u90 90) u127 127),Z1376,Z1376⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,Z3427⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1706 u99 99),(R Z5696 u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2582,Z7103,Z2582,Z2582⟩,Z3647⟩,⟨⟨(R u65 Z851 65),(R (R Z4915 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u99 99),(R Z6411 u28 28),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7404 u80 80) u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4167 u84 84) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7744 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4691 u114 114) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6995 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3471⟩,⟨⟨(R Z647 u69 69),(R (R Z4809 u12 12) u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1760,Z5745,Z1760,Z1760⟩,⟨Z2648,(R Z7153 u99 99),Z2648,Z2648⟩,Z3692⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5034,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1928,Z6734,Z1928,Z1928⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7447 u28 28) u80 80),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4271 u90 90),Z141,Z141⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5297 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2177,(R Z6867 u99 99),Z2177,Z2177⟩,⟨Z3321,(R Z7769 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4746 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1574,(R Z5495 u114 114),Z1574,Z1574⟩,⟨(R u107 Z2428 107),(R Z7058 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3548⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4849 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1823,(R Z5817 u114 114),Z1823,Z1823⟩,⟨Z2674,(R (R Z7250 u28 28) u99 99),Z2674,Z2674⟩,Z3739⟩,⟨⟨Z973,(R (R (R Z5082 u84 84) u90 90) u114 114),Z973,Z973⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,⟨(R (R u56 Z2903 56) u64 64),Z7499,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4018 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5155 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z6792 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z285,Z4439,Z285,Z285⟩,⟨Z1358,(R (R Z5367 u90 90) u114 114),Z1358,Z1358⟩,⟨(R (R Z2266 u12 12) u43 43),Z6897,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3384⟩,⟨⟨(R Z462 u12 12),(R (R Z4769 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5611 u114 114),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2516 57),Z7089,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3615⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4889 u12 12) u76 76) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1857,(R (R Z5859 u114 114) u127 127),Z1857,Z1857⟩,⟨Z2740,Z7316,Z2740,Z2740⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z6814,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z7632,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4587 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,(R (R Z5402 u90 90) u127 127),Z1385,Z1385⟩,⟨(R Z2320 u46 46),(R Z6932 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3443⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1724,(R Z5704 u127 127),Z1724,Z1724⟩,⟨Z2613,Z7124,Z2613,Z2613⟩,Z3658⟩,⟨⟨Z864,(R Z4936 u127 127),Z864,Z864⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z7409 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4187 u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z5267 u127 127),Z1193,Z1193⟩,⟨Z2145,(R Z6847 u28 28),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7749 u28 28) u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4730 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u85 Z1484 85),(R Z5458 u114 114),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7016 u99 99),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3501⟩,⟨⟨Z652,(R (R (R Z4825 u12 12) u76 76) u127 127),Z652,Z652⟩,⟨(R Z1764 u114 114),Z5764,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2661,Z7158,Z2661,Z2661⟩,Z3710⟩,⟨⟨Z938,(R (R Z5046 u114 114) u127 127),Z938,Z938⟩,⟨Z1937,Z6739,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7454 u80 80) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3876⟩⟩,⟨⟨⟨Z164,(R Z4299 u90 90),Z164,Z164⟩,⟨(R u57 Z1239 57),(R (R Z5302 u114 114) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2219 107),Z6876,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3328,(R Z7799 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1590,(R Z5505 u127 127),Z1590,Z1590⟩,⟨Z2454,(R Z7068 u80 80),Z2454,Z2454⟩,Z3566⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R (R Z5827 u114 114) u127 127),Z1827,Z1827⟩,⟨(R u56 Z2679 56),(R Z7265 u99 99),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3753⟩,⟨⟨Z980,(R (R Z5101 u84 84) u127 127),Z980,Z980⟩,⟨Z1977,Z6766,Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z7520,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4025 u12 12) u76 76) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5170 u84 84),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2041,(R Z6799 u99 99),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4467 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1364 u28 28),(R Z5375 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2271 107),Z6901,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3390⟩,⟨⟨(R Z488 u76 76),(R (R Z4777 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1672 1),Z5634,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7093,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R (R Z4894 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1861,Z5957,Z1861,Z1861⟩,⟨(R u85 Z2758 85),(R Z7360 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4119 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z6832 u99 99),Z2083,Z2083⟩,⟨Z3071,(R Z7698 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4643,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1391,Z1391⟩,⟨Z2332,(R (R Z6939 u80 80) u99 99),Z2332,Z2332⟩,Z3451⟩,⟨⟨Z609,(R (R (R Z4795 u12 12) u76 76) u90 90),Z609,Z609⟩,⟨Z1734,(R Z5726 u114 114),Z1734,Z1734⟩,⟨Z2630,(R Z7132 u28 28),Z2630,Z2630⟩,Z3670⟩,⟨⟨Z877,(R Z4947 u90 90),Z877,Z877⟩,⟨Z1905,Z6723,Z1905,Z1905⟩,⟨(R u56 Z2827 56),(R Z7415 u80 80),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3858⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨(R u56 Z1200 56),(R Z5276 u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2160,Z6857,Z2160,Z2160⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7753 u28 28) u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5469,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2401,Z7022,Z2401,Z2401⟩,Z3509⟩,⟨⟨Z663,(R (R Z4836 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1789 u43 43),(R Z5775 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u99 99),Z7167,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3725⟩,⟨⟨Z958,(R Z5056 u127 127),Z958,Z958⟩,⟨(R Z1950 u46 46),Z6744,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2884 56),(R (R Z7469 u80 80) u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3880⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4315,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5312 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2234 107),Z6884,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),(R Z5531 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,(R Z7074 u80 80),Z2472,Z2472⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R (R Z4863 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5838 u114 114),Z1831,Z1831⟩,⟨(R u56 Z2684 56),(R Z7274 u99 99),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3758⟩,⟨⟨Z989,(R (R Z5121 u84 84) u114 114),Z989,Z989⟩,⟨(R u7 Z1987 7),(R Z6772 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7544,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3998 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1056 85),(R Z5140 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1996 7),(R Z6784 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7559,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4379,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5326 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6890,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3359,(R Z7825 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5566 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z7081 u80 80),Z2485,Z2485⟩,Z3595⟩,⟨⟨(R u71 Z745 71),(R (R Z4878 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z5848,Z1836,Z1836⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7294 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5178 u84 84) u114 114),Z1114,Z1114⟩,⟨Z2057,Z6805,Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z7608,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4551 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1372,(R (R Z5391 u90 90) u114 114),Z1372,Z1372⟩,⟨Z2285,Z6923,Z2285,Z2285⟩,Z3422⟩,⟨⟨Z493,(R (R (R Z4783 u12 12) u76 76) u127 127),Z493,Z493⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z7099,Z2576,Z2576⟩,Z3642⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u99 99),Z6163,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u62 Z2777 62),(R (R Z7401 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4151 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z5221 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6840 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3106,(R (R Z7741 u28 28) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),(R Z4671 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5419,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6965,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3458⟩,⟨⟨Z635,(R (R Z4806 u12 12) u76 76),Z635,Z635⟩,⟨Z1749,(R Z5739 u114 114),Z1749,Z1749⟩,⟨Z2643,Z7148,Z2643,Z2643⟩,Z3689⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5015 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1923 u69 69),Z6731,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2836,(R (R Z7437 u80 80) u99 99),Z2836,Z2836⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,(R Z5292 u114 114),Z1222,Z1222⟩,⟨Z2171,Z6862,Z2171,Z2171⟩,⟨(R Z3235 u64 64),(R Z7761 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4741 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,Z5490,Z1560,Z1560⟩,⟨Z2425,Z7039,Z2425,Z2425⟩,Z3531⟩,⟨⟨(R u110 Z685 110),(R (R (R Z4843 u12 12) u76 76) u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R u56 Z2671 56),(R Z7220 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3735⟩,⟨⟨(R Z968 u84 84),(R Z5071 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,⟨(R (R u56 Z2899 56) u64 64),Z7490,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4007 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5150 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u71 Z2013 71),(R Z6788 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7586,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4415,Z269,Z269⟩,⟨Z1341,(R (R Z5346 u90 90) u114 114),Z1341,Z1341⟩,⟨Z2256,(R Z6894 u99 99),Z2256,Z2256⟩,⟨Z3376,Z7844,Z3376,Z3376⟩⟩,⟨⟨Z450,(R (R (R Z4766 u12 12) u76 76) u84 84),Z450,Z450⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5597 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z7086,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R (R Z4884 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1844,(R Z5855 u114 114),Z1844,Z1844⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7302 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4051 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1137 7),(R Z5185 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z6811 u99 99),Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7623,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4575,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,(R (R Z5397 u90 90) u114 114),Z1379,Z1379⟩,⟨(R Z2316 u46 46),Z6927,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3428⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨Z2584,Z7104,Z2584,Z2584⟩,Z3649⟩,⟨⟨(R u65 Z853 65),(R (R Z4920 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1870,Z6429,Z1870,Z1870⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7405 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4175 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,(R Z5262 u114 114),Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7745 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4702,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),Z5433,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6996 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3472⟩,⟨⟨(R Z649 u69 69),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1761 u114 114),(R Z5746 u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2652,(R Z7154 u99 99),Z2652,Z2652⟩,Z3696⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5036 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z7448 u28 28) u80 80),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3873⟩⟩,⟨⟨⟨Z160,(R Z4275 u90 90),Z160,Z160⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5298 u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u110 Z2180 110),Z6869,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3322,(R Z7777 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z4747 u12 12) u76 76),Z387,Z387⟩,⟨Z1578,(R (R Z5498 u114 114) u127 127),Z1578,Z1578⟩,⟨(R u107 Z2432 107),Z7060,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3550⟩,⟨⟨Z705,(R (R Z4852 u12 12) u76 76),Z705,Z705⟩,⟨Z1824,Z5819,Z1824,Z1824⟩,⟨Z2675,(R Z7252 u28 28),Z2675,Z2675⟩,Z3741⟩,⟨⟨Z974,(R (R Z5084 u84 84) u90 90),Z974,Z974⟩,⟨(R u110 Z1965 110),Z6762,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7500,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4019 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1097 u21 21) u30 30),(R (R Z5156 u84 84) u127 127),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨Z1359,(R Z5371 u90 90),Z1359,Z1359⟩,⟨(R (R Z2267 u12 12) u43 43),Z6898,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3385⟩,⟨⟨(R Z464 u12 12),(R (R Z4771 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1659,(R Z5616 u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7090,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4890 u12 12) u76 76) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1858,(R (R Z5862 u114 114) u127 127),Z1858,Z1858⟩,⟨(R Z2741 u21 21),(R Z7322 u28 28),(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4099 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),Z6816,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4623,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1386,(R (R Z5403 u90 90) u114 114),Z1386,Z1386⟩,⟨(R u110 Z2323 110),(R Z6933 u80 80),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3445⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1726,(R Z5711 u114 114),Z1726,Z1726⟩,⟨Z2619,(R Z7129 u28 28),Z2619,Z2619⟩,Z3661⟩,⟨⟨Z869,(R Z4937 u90 90),Z869,Z869⟩,⟨Z1894,(R Z6716 u80 80),Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z7410 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4191 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1195 56),Z5269,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2151,Z6851,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7750 u28 28) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4731 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7017 u99 99),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3503⟩,⟨⟨Z653,(R (R Z4828 u12 12) u76 76),Z653,Z653⟩,⟨Z1771,(R Z5768 u114 114),Z1771,Z1771⟩,⟨(R Z2662 u99 99),Z7163,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3712⟩,⟨⟨Z940,(R Z5050 u127 127),Z940,Z940⟩,⟨(R Z1945 u46 46),Z6740,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2877 u127 127),(R (R Z7461 u80 80) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3877⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4306 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1242 57),Z5305,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2221 107),Z6877,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3335,(R Z7800 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,Z5509,Z1591,Z1591⟩,⟨Z2459,(R Z7069 u80 80),Z2459,Z2459⟩,Z3568⟩,⟨⟨(R u7 Z714 7),(R (R Z4860 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,Z5833,Z1828,Z1828⟩,⟨Z2680,Z7267,Z2680,Z2680⟩,Z3754⟩,⟨⟨Z982,(R Z5105 u84 84),Z982,Z982⟩,⟨(R u7 Z1981 7),Z6768,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z7526 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z3977 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R Z5171 u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2042 56),Z6800,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u69 69),Z4515,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1365 u28 28),(R (R Z5376 u90 90) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2273 107),(R Z6917 u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3412⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4778 u12 12) u76 76) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1674 1),(R Z5639 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z7094,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩,⟨⟨(R u1 Z825 1),(R (R Z4896 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1862,Z5959,Z1862,Z1862⟩,⟨(R u85 Z2761 85),(R Z7370 u99 99),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4127 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z5204 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),(R Z7705 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4647 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,(R Z5410 u90 90),Z1393,Z1393⟩,⟨Z2334,(R Z6940 u80 80),Z2334,Z2334⟩,Z3452⟩,⟨⟨Z620,(R (R (R Z4797 u12 12) u76 76) u90 90),Z620,Z620⟩,⟨Z1735,Z5728,Z1735,Z1735⟩,⟨Z2632,(R Z7135 u28 28),Z2632,Z2632⟩,Z3671⟩,⟨⟨Z879,(R Z4960 u114 114),Z879,Z879⟩,⟨(R Z1919 u69 69),(R Z6724 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2830 56),(R (R Z7416 u80 80) u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1201 56),(R Z5286 u114 114),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2161 u46 46),Z6858,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3231,(R Z7754 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4736 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R Z5472 u127 127),Z1553,Z1553⟩,⟨Z2403,Z7023,Z2403,Z2403⟩,Z3512⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z5777 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,Z7168,Z2666,Z2666⟩,Z3727⟩,⟨⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨Z1951,Z6745,Z1951,Z1951⟩,⟨(R u56 Z2885 56),(R (R Z7470 u80 80) u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4347 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),(R Z5320 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6885,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),(R Z5545 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7075 u80 80) u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u7 Z722 7),(R (R Z4864 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1832,(R Z5839 u114 114),Z1832,Z1832⟩,⟨(R u56 Z2685 56),(R Z7276 u99 99),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3759⟩,⟨⟨(R Z992 u28 28),(R Z5125 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),(R Z6779 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),(R Z7547 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27860 ok27860)
