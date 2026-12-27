import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s17169 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150503904843137646664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783085) (lf 114360350015526) (lf 106114751783085) (lf 106114751783085)) (lf 15101321425) (lf 900822189115768890)) (node (node (lf 95118293082253) (lf 972858891627593748) (lf 95118293082253) (lf 95118293082253)) (node (lf 860289795624386718) (lf 1071984267011932264) (lf 860289795624386718) (lf 860289795624386718)) (lf 7315693645) (lf 10469802012)) (node (node (lf 153937533632520) (lf 882780298453483528) (lf 153937533632520) (lf 153937533632520)) (lf 119311039013001) (lf 208915397509228) (lf 126450683117608)) (node (node (lf 819750800901554310) (lf 8781388850795878055956) (lf 819750800901554310) (lf 819750800901554310)) (lf 48933972254741) (lf 3473755) (lf 1117009263874179124))) (node (node (node (lf 872488965) (lf 8486457149184428113996) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 118760409858116) (lf 29140480991253) (lf 29140480991253)) (lf 107598678076773038304034852) (lf 126452897726564)) (node (node (lf 1302663) (lf 6051198663690790535176) (lf 1302663) (lf 1302663)) (lf 14161633475) (lf 1657384043480219696) (lf 116553870114856)) (node (node (lf 15944730714125) (lf 7453151215494289850380) (lf 15944730714125) (lf 15944730714125)) (lf 44535388921925) (lf 3211535) (lf 837764095402262572)) (node (node (lf 10920940888539839889416) (lf 1044936278552674324) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 135254830153878) (lf 3441009) (lf 8486421108292781178934))) (node (node (node (lf 1105927) (lf 1008922871475208276) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 7969786163542802956324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500738633) (lf 10469310492)) (node (node (lf 1204243) (lf 84671522357256) (lf 1204243) (lf 1204243)) (lf 918844288368394372) (lf 1859763) (lf 918836583665713192)) (node (node (lf 2617548835) (lf 7969741114352389636108) (lf 2617548835) (lf 2617548835)) (lf 7449731143) (lf 3457325) (lf 1116987273641754668)) (node (node (lf 26941055131661) (lf 6493992586751244533782) (lf 26941055131661) (lf 26941055131661)) (lf 16711950553) (lf 3391869) (lf 126456051843126))) (node (node (node (lf 109960827576454) (lf 136354072559706) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816351084699) (lf 7969786166841337839658) (lf 102816351084699) (lf 102816351084699)) (lf 109412288176133265261609002) (lf 9150485866255372320796)) (node (node (lf 46732801187861) (lf 7674584199774221926408) (lf 46732801187861) (lf 46732801187861)) (lf 57729259986953) (lf 2023607) (lf 112156897542184)) (node (node (lf 55528894308389) (lf 104463537258516) (lf 55528894308389) (lf 55528894308389)) (lf 941365585509941392) (lf 3211591) (lf 918839882200645684)) (node (node (lf 7449468971) (lf 114359544709146) (lf 7449468971) (lf 7449468971)) (lf 1794253) (lf 116557292929064) (lf 128655343566906)))) (node (node (node (node (lf 1335429) (lf 9150566955237920948296) (lf 1335429) (lf 1335429)) (node (lf 105564995960976) (lf 11811733552) (lf 105564995960976) (lf 105564995960976)) (lf 6913040483) (lf 954873081225707592)) (node (node (lf 112711552966797) (lf 792723702625468452) (lf 112711552966797) (lf 112711552966797)) (node (lf 21475369008) (lf 1044942872669372484) (lf 21475369008) (lf 21475369008)) (lf 7449960551) (lf 94561490010152)) (node (node (lf 50031738724379) (lf 8560172030501967134728) (lf 50031738724379) (lf 50031738724379)) (lf 1044949476249731208) (lf 3260675) (lf 15435874344)) (node (node (lf 8486322024707295297670) (lf 7231871355800711905300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12544308436063486509076) (lf 3490145) (lf 15033172020))) (node (node (node (lf 4630814725) (lf 8486511192379956658252) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461588500) (lf 15570108486) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1108016365787996386) (lf 16644137080)) (node (node (lf 1695903) (lf 828743704423596040) (lf 1695903) (lf 1695903)) (lf 55530505150531) (lf 974899) (lf 426024)) (node (node (lf 86322065875085) (lf 7674521151578461880332) (lf 86322065875085) (lf 86322065875085)) (lf 12249124497688531386436) (lf 3408153) (lf 105564659515436)) (node (node (lf 90067113590792198824411146) (lf 7969876226739257507860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526963769429) (lf 3506547) (lf 954863183272247350))) (node (node (node (lf 581639) (lf 1117009263874310228) (lf 581639) (lf 581639)) (node (lf 136902151184567) (lf 7969876235535350530084) (lf 136902151184567) (lf 136902151184567)) (lf 8121032745) (lf 819740897712701468)) (node (node (lf 14161191059) (lf 12349145096) (lf 14161191059) (lf 14161191059)) (lf 98531217785703672605851654) (lf 958565) (lf 105559827677224)) (node (node (lf 11476967587) (lf 882806691430170636) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 3473717) (lf 128654404042796)) (node (node (lf 59926672416781) (lf 936849887629803542) (lf 59926672416781) (lf 59926672416781)) (lf 136904298930377) (lf 3506557) (lf 918836585276473402))) (node (node (node (lf 614411) (lf 128657893703776) (lf 614411) (lf 614411)) (node (lf 102816283967642) (lf 101166881488944) (lf 102816283967642) (lf 102816283967642)) (lf 129207851638955) (lf 8486421093999130017820)) (node (node (lf 116558702747794) (lf 828753600028393480) (lf 116558702747794) (lf 116558702747794)) (lf 57730333745221) (lf 1693419988264583256) (lf 981901273039798312)) (node (node (lf 94569074278532) (lf 118757188632596) (lf 94569074278532) (lf 94569074278532)) (lf 1728595) (lf 3457357) (lf 954873077803057204)) (node (node (lf 11879702695) (lf 12349374500) (lf 11879702695) (lf 11879702695)) (lf 1843357) (lf 1105960) (lf 9150503900445091135552)))) (node (node (node (node (lf 1597575) (lf 1117002666804543560) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 1507398) (lf 3959857203) (lf 3959857203)) (lf 15504007331) (lf 13422878792)) (node (node (lf 7527046286980775231620) (lf 972891876976427088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953567408) (lf 8560262135479863541828) (lf 12953567408) (lf 12953567408)) (lf 131407344877742) (lf 918828887084204072)) (node (node (lf 120409073885339) (lf 7674755336560062316552) (lf 120409073885339) (lf 120409073885339)) (lf 58829979623499) (lf 3482023) (lf 819749693805723692)) (node (node (lf 26940786663433) (lf 828759098391920660) (lf 26940786663433) (lf 26940786663433)) (lf 119311307415701) (lf 3424613) (lf 819252))) (node (node (node (lf 13221568645) (lf 1053954470105088076) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 127557845188696) (lf 101717107957927) (lf 101717107957927)) (lf 7047274597) (lf 864776894657396764)) (node (node (lf 5435957261) (lf 7674512142180183867400) (lf 5435957261) (lf 5435957261)) (lf 55531042086981) (lf 811091) (lf 954863182198259752)) (node (node (lf 1302559) (lf 91268860657676) (lf 1302559) (lf 1302559)) (lf 14027432133) (lf 3490077) (lf 112161729380396)) (node (node (lf 129204227498147) (lf 7674755343157132083220) (lf 129204227498147) (lf 129204227498147)) (lf 8120901717) (lf 3424633) (lf 1008906378800791606))) (node (node (node (lf 1122313) (lf 128657088397396) (lf 1122313) (lf 1122313)) (node (lf 16644513974) (lf 7969786164642314584102) (lf 16644513974) (lf 16644513974)) (lf 136355080093896) (lf 1035913683047710748)) (node (node (lf 12013756563) (lf 111059801817096) (lf 12013756563) (lf 12013756563)) (lf 48933166964805) (lf 8121147495) (lf 954873077803057192)) (node (node (lf 12013854883) (lf 82473304375316) (lf 12013854883) (lf 12013854883)) (lf 1712209) (lf 3408193) (lf 954863182198259764)) (node (node (lf 97318390292621) (lf 936831191234428950) (lf 97318390292621) (lf 97318390292621)) (lf 12765696388194831515674) (lf 85770967089180) (lf 116560715481146))) (node (node (node (lf 1663115) (lf 1117021358502264932) (lf 1663115) (lf 1663115)) (node (lf 35738356211743) (lf 909834889216999492) (lf 35738356211743) (lf 35738356211743)) (lf 129207784521898) (lf 9150539909450900865052)) (node (node (lf 3691241495) (lf 828759097586614280) (lf 3691241495) (lf 3691241495)) (lf 48933703852041) (lf 136905708339416) (lf 1053958868151468072)) (node (node (lf 30239321546787) (lf 6493992585651732906004) (lf 30239321546787) (lf 30239321546787)) (lf 6107586579) (lf 3391829) (lf 954875276826345524)) (node (node (lf 12819226795) (lf 114360215797796) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 136348502523956) (lf 8634085138372831739968)))) (node (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 15570763880) (lf 12282388627) (lf 12282388627)) (lf 57731139018789) (lf 14227767303)) (node (node (lf 1433745) (lf 7453115184498247565320) (lf 1433745) (lf 1433745)) (node (lf 5033746499) (lf 999917870841004102) (lf 5033746499) (lf 5033746499)) (lf 7315529777) (lf 11543085096)) (node (node (lf 8043618172539944263818) (lf 8781587002582412951560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8634058124478226456714) (lf 3195149) (lf 1008900880973856812)) (node (node (lf 57727649128485) (lf 8560081965106489327636) (lf 57727649128485) (lf 57727649128485)) (lf 14967054487) (lf 3391851) (lf 16643981364))) (node (node (node (lf 11074183301) (lf 9150639015030982262860) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 7969741127546529169444) (lf 105015642841239) (lf 105015642841239)) (lf 66527500754985) (lf 1008892084880736284)) (node (node (lf 14026940557) (lf 6124994647185017716744) (lf 14026940557) (lf 14026940557)) (lf 117111747289283) (lf 2023651) (lf 1035927976698888232)) (node (node (lf 14966579355) (lf 9395814412) (lf 14966579355) (lf 14966579355)) (lf 5436465223) (lf 3457321) (lf 8634085127377715462188)) (node (node (lf 8633859947400709554314) (lf 12349259798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101272277) (lf 3539321) (lf 1035927976699265078))) (node (node (node (lf 79791760605864921497911300) (lf 1117012562409193562) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638576050203) (lf 972868784883286054) (lf 34638576050203) (lf 34638576050203)) (lf 136355080093896) (lf 7822257242551085383708)) (node (node (lf 29139004465171) (lf 130851011411976) (lf 29139004465171) (lf 29139004465171)) (lf 57729796874311) (lf 2040055) (lf 13422362664)) (node (node (lf 1351717) (lf 90169885884436) (lf 1351717) (lf 1351717)) (lf 6510223433) (lf 3547567) (lf 918836583665713204)) (node (node (lf 96768634470540) (lf 91269800181786) (lf 96768634470540) (lf 96768634470540)) (lf 122610245066955) (lf 1116978478555529244) (lf 123157785346106))) (node (node (node (lf 80999653353768227677749252) (lf 136355146301546) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911309487) (lf 127555697705030) (lf 105015911309487) (lf 105015911309487)) (lf 7315742765) (lf 8634085118581622439964)) (node (node (lf 1543675913) (lf 101164197134344) (lf 1543675913) (lf 1543675913)) (lf 128107132035269) (lf 1007723) (lf 119853479051304)) (node (node (lf 56628540153895) (lf 738671707447132180) (lf 56628540153895) (lf 56628540153895)) (lf 1794259) (lf 3539285) (lf 13690830900)) (node (node (lf 35737416605737) (lf 96768163708966) (lf 35737416605737) (lf 35737416605737)) (lf 1585320401457315920) (lf 954863185621057590) (lf 136352327729216))))) (node (node (node (node (node (lf 1106053) (lf 112163608428616) (lf 1106053) (lf 1106053)) (node (lf 106114751766673) (lf 118758396592166) (lf 106114751766673) (lf 106114751766673)) (lf 123710025179345) (lf 1116994971229945914)) (node (node (lf 112711552868493) (lf 1044916485665652756) (lf 112711552868493) (lf 112711552868493)) (node (lf 175926223028272) (lf 936856480001867844) (lf 175926223028272) (lf 175926223028272)) (lf 7315693613) (lf 126454307012636)) (node (node (lf 1269787) (lf 7453367386077380771848) (lf 1269787) (lf 1269787)) (lf 128107132035209) (lf 3162371) (lf 136347495727144)) (node (node (lf 1035923583015338118) (lf 6494001592850987663380) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12544308436063486623812) (lf 3318163) (lf 14227767348))) (node (node (node (lf 4630585349) (lf 9150539935839179931724) (lf 4630585349) (lf 4630585349)) (node (lf 1387172460461703204) (lf 127556503011396) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1892455) (lf 1138788)) (node (node (lf 1433735) (lf 6124985639985762959368) (lf 1433735) (lf 1433735)) (lf 15235375299) (lf 1007735) (lf 123151745187880)) (node (node (lf 156132597514260) (lf 7674512144379207122956) (lf 156132597514260) (lf 156132597514260)) (lf 44535388921869) (lf 3244303) (lf 9150422824656682041388)) (node (node (lf 10920940892388331913224) (lf 882786895523250196) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 135254830104726) (lf 3457393) (lf 8633995060882726027318))) (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (node (lf 9076626847213796245654) (lf 8560081973902582349860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500738601) (lf 774704901304713244)) (node (node (lf 10134659219) (lf 90169080578056) (lf 10134659219) (lf 10134659219)) (lf 954873085387358340) (lf 1728691) (lf 12482723880)) (node (node (lf 2885984291) (lf 7969759128750899150860) (lf 2885984291) (lf 2885984291)) (lf 7449862223) (lf 3375413) (lf 11543543852)) (node (node (lf 24741897609229) (lf 6494001593950499291158) (lf 24741897609229) (lf 24741897609229)) (lf 16711885001) (lf 3416479) (lf 128655075131446))) (node (node (node (lf 106507) (lf 1035951066443448416) (lf 106507) (lf 106507)) (node (lf 104466155454634) (lf 1044936280029069354) (lf 104466155454634) (lf 104466155454634)) (lf 109412288167125515646877738) (lf 109961632350236)) (node (node (lf 117108525670533) (lf 7969732104954111623176) (lf 117108525670533) (lf 117108525670533)) (lf 48933703852101) (lf 2039929) (lf 1035940071326973992)) (node (node (lf 55528894341157) (lf 107762072190996) (lf 55528894341157) (lf 55528894341157)) (lf 1008921229322190992) (lf 3227975) (lf 105559827677236)) (node (node (lf 4228243495) (lf 118757591285786) (lf 4228243495) (lf 4228243495)) (lf 1794205) (lf 116553870016523) (lf 136351925076026)))) (node (node (node (node (lf 1597573) (lf 119860189937736) (lf 1597573) (lf 1597573)) (node (lf 105564995944592) (lf 114361021104176) (lf 105564995944592) (lf 105564995944592)) (lf 7181475939) (lf 1008916276754251848)) (node (node (lf 6346382602072256233604) (lf 1044925281758674980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115691389105) (lf 7969930296323065118788) (lf 106115691389105) (lf 106115691389105)) (lf 131407411994831) (lf 819749693805658152)) (node (node (lf 85232590957989897410068490) (lf 936823494653034504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1044953874296242312) (lf 3318163) (lf 1117021358502264872)) (node (node (lf 26940786663461) (lf 747678906701889556) (lf 26940786663461) (lf 26940786663461)) (lf 119311307530389) (lf 3514795) (lf 126450683117620))) (node (node (node (lf 9463472261) (lf 9150593979034708475980) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 114362765934666) (lf 1499191) (lf 1499191)) (lf 1108013067185963174) (lf 774704900767809564)) (node (node (lf 1695919) (lf 7010429355525432049672) (lf 1695919) (lf 1695919)) (lf 46734412161093) (lf 1007715) (lf 837769590141796392)) (node (node (lf 10537361557) (lf 6051225687487578062860) (lf 10537361557) (lf 10537361557)) (lf 12249124496039062568972) (lf 3277083) (lf 918828888695078956)) (node (node (lf 90068884478223274941366282) (lf 8191237155624174780436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510288981) (lf 3252619) (lf 8486457137089800208438))) (node (node (node (lf 1122439) (lf 14227898452) (lf 1122439) (lf 1122439)) (node (lf 12886417590) (lf 7969930278730879074340) (lf 12886417590) (lf 12886417590)) (lf 7047028777) (lf 864776894657495068)) (node (node (lf 10403111059) (lf 104462731952136) (lf 10403111059) (lf 10403111059)) (lf 12027736546106405347334) (lf 958549) (lf 1116998268757737512)) (node (node (lf 12013838499) (lf 909828289194442764) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 3506485) (lf 136350985551916)) (node (node (lf 59926403915789) (lf 882787995034877974) (lf 59926403915789) (lf 59926403915789)) (lf 1117015867454554312) (lf 3539325) (lf 9150503897146556252218))) (node (node (node (lf 1155211) (lf 136354475212896) (lf 1155211) (lf 1155211)) (node (lf 1564735) (lf 936849889374634032) (lf 1564735) (lf 1564735)) (lf 130857656139978) (lf 9150503880653881835548)) (node (node (lf 116558232961156) (lf 7674593206973476683784) (lf 116558232961156) (lf 116558232961156)) (lf 48933166948361) (lf 1693419988130267224) (lf 1008922871206674472)) (node (node (lf 11074289796) (lf 127553281785876) (lf 11074289796) (lf 11074289796)) (lf 6107603027) (lf 3490125) (lf 1008916274136809524)) (node (node (lf 12819243183) (lf 104464611000356) (lf 12819243183) (lf 12819243183)) (lf 1745101) (lf 109960223064116) (lf 112163071557696)))) (node (node (node (node (lf 1204363) (lf 13422592072) (lf 1204363) (lf 1204363)) (node (lf 3557187603) (lf 13557497930) (lf 3557187603) (lf 3557187603)) (lf 15772442819) (lf 1008922873824018516)) (node (node (lf 81605370723245044590002182) (lf 76974940848136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953518256) (lf 972891874627551302) (lf 12953518256) (lf 12953518256)) (lf 131407344681134) (lf 1008900880973791272)) (node (node (lf 120409073868947) (lf 7969903241739952013320) (lf 120409073868947) (lf 120409073868947)) (lf 129206509478091) (lf 3211529) (lf 837764092583641132)) (node (node (lf 57727649128487) (lf 7231916391796985692180) (lf 57727649128487) (lf 57727649128487)) (lf 14295802005) (lf 3457381) (lf 1117019159478976564))) (node (node (node (lf 10000375941) (lf 1117004865827799116) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 6494001601647080685604) (lf 101717107957911) (lf 101717107957911)) (lf 8121032807) (lf 918820090991149084)) (node (node (lf 5435957257) (lf 7969660047360073564168) (lf 5435957257) (lf 5435957257)) (lf 97926090784102505085681668) (lf 811059) (lf 981884780365135912)) (node (node (lf 4228112411) (lf 96766418878476) (lf 4228112411) (lf 4228112411)) (lf 114912724033677) (lf 3522845) (lf 954857685714108460)) (node (node (lf 129205167038635) (lf 7969930269934786052116) (lf 129205167038635) (lf 129205167038635)) (lf 66526963769417) (lf 3449251) (lf 8486511180285328752694))) (node (node (node (lf 2751537157) (lf 136353669906516) (lf 2751537157) (lf 2751537157)) (node (lf 136352328261814) (lf 8560081975002093977638) (lf 136352328261814) (lf 136352328261814)) (lf 16644907238) (lf 1116978477548339228)) (node (node (lf 14161240211) (lf 114358336749576) (lf 14161240211) (lf 14161240211)) (lf 57729259987013) (lf 8121147447) (lf 109957874253864)) (node (node (lf 15235080355) (lf 6051207677487115059220) (lf 15235080355) (lf 15235080355)) (lf 53331750395977) (lf 3440961) (lf 1008906378532012084)) (node (node (lf 97318390243469) (lf 1044917583901933590) (lf 97318390243469) (lf 97318390243469)) (lf 14967070923) (lf 819740903148535836) (lf 8634058113476532584506))) (node (node (node (lf 1155085) (lf 15704342628) (lf 1155085) (lf 1155085)) (node (lf 106115691405495) (lf 936856486981271620) (lf 106115691405495) (lf 106115691405495)) (lf 893035) (lf 116558702215196)) (node (node (lf 12282159251) (lf 7969786148149640167432) (lf 12282159251) (lf 12282159251)) (lf 57729796874249) (lf 136905708339384) (lf 1117009263874179112)) (node (node (lf 56627600613411) (lf 828752501322055700) (lf 56627600613411) (lf 56627600613411)) (lf 1745107) (lf 3424597) (lf 112156897542196)) (node (node (lf 12819226791) (lf 118758262374436) (lf 12819226791) (lf 12819226791)) (lf 15101321423) (lf 1105972) (lf 1116998268758032448)))) (node (node (node (node (lf 1597603) (lf 136352864600136) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 15973417070) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304280644) (lf 14228185172)) (node (node (lf 1695889) (lf 7674476113383164837896) (lf 1695889) (lf 1695889)) (node (lf 13624713411) (lf 1044953867785797702) (lf 13624713411) (lf 13624713411)) (lf 1657385143260479568) (lf 100059182432296)) (node (node (lf 8043618171440365453450) (lf 8560262102494514708488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8634058123378647646346) (lf 3244301) (lf 1116987273641361452)) (node (node (lf 57727112224777) (lf 882806691967041556) (lf 57727112224777) (lf 57727112224777)) (lf 135254830153938) (lf 3457387) (lf 837769592960401462))) (node (node (node (lf 13221666949) (lf 128656551526476) (lf 13221666949) (lf 13221666949)) (node (lf 100617327796375) (lf 8560036937906308562980) (lf 100617327796375) (lf 100617327796375)) (lf 8121032805) (lf 85768618180636)) (node (node (lf 11879456905) (lf 7231799291609604079624) (lf 11879456905) (lf 11879456905)) (lf 117111478853765) (lf 2023635) (lf 1053942375476805672)) (node (node (lf 12819095703) (lf 114358605185036) (lf 12819095703) (lf 12819095703)) (lf 7449747535) (lf 3522857) (lf 9150593961442522431532)) (node (node (lf 8633913991695749628042) (lf 10066903062) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14564368585) (lf 3187075) (lf 1053942375477182518))) (node (node (node (lf 79174032212100) (lf 14630551642) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015911276715) (lf 7969903258232626429990) (lf 105015911276715) (lf 105015911276715)) (lf 16644907208) (lf 7822284264148849655836)) (node (node (lf 3557007381) (lf 6125057697579801018376) (lf 3557007381) (lf 3557007381)) (lf 44535120453641) (lf 16712130743) (lf 954875276826345512)) (node (node (lf 55528894275619) (lf 91269397528596) (lf 55528894275619) (lf 55528894275619)) (lf 101553310987325458780586000) (lf 3178821) (lf 1035930175722176564)) (node (node (lf 95119165653132) (lf 12349292570) (lf 95119165653132) (lf 95119165653132)) (lf 122610245066907) (lf 9060122664) (lf 1116994970223149114))) (node (node (node (lf 81000833945388945089052676) (lf 666607519896076296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911309471) (lf 936859785516154954) (lf 105015911309471) (lf 105015911309471)) (lf 893029) (lf 9150593952646429409308)) (node (node (lf 5972877333) (lf 936849886690279432) (lf 5972877333) (lf 5972877333)) (lf 128107668906181) (lf 1007707) (lf 14630469672)) (node (node (lf 56628540137507) (lf 7674584206371291693076) (lf 56628540137507) (lf 56628540137507)) (lf 1728707) (lf 3359067) (lf 1008922871206674484)) (node (node (lf 3288703017) (lf 12349390886) (lf 3288703017) (lf 3288703017)) (lf 193520556818520) (lf 100064618643510) (lf 7822338331533634011208))))) (node (node (node (node (node (lf 1138821) (lf 9150539933640156676168) (lf 1138821) (lf 1138821)) (node (lf 105564995961004) (lf 127554489745446) (lf 105564995961004) (lf 105564995961004)) (lf 123709958062288) (lf 900825487650652224)) (node (node (lf 95118293049477) (lf 11812118576) (lf 95118293049477) (lf 95118293049477)) (node (lf 21475369022) (lf 972885277557702724) (lf 21475369022) (lf 21475369022)) (lf 7315497005) (lf 128653330300956)) (node (node (lf 32437673631771) (lf 7674728314962298044424) (lf 32437673631771) (lf 32437673631771)) (lf 128107668906121) (lf 3195139) (lf 819240)) (node (node (lf 1035927981061849222) (lf 828753600833699860) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12544308436063486623764) (lf 3408225) (lf 14630469684))) (node (node (node (lf 4630618117) (lf 116561923440716) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460461703188) (lf 13959299142) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 61029808136231) (lf 1117019160485757030)) (node (node (lf 1695879) (lf 6272559592575707807752) (lf 1695879) (lf 1695879)) (lf 1017928978064244931) (lf 974947) (lf 6711312424)) (node (node (lf 156132597514252) (lf 7231799293808627335180) (lf 156132597514252) (lf 156132597514252)) (lf 42336231399437) (lf 3293455) (lf 864785693166534700)) (node (node (lf 1400875) (lf 7453367392674450538516) (lf 1400875) (lf 1400875)) (lf 1777753) (lf 3482023) (lf 9150503894947532996662))) (node (node (node (lf 188423) (lf 1035944469373681748) (lf 188423) (lf 188423)) (node (lf 9076653869361651826838) (lf 909828290805055524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731139051561) (lf 774704904525938716)) (node (node (lf 10403094675) (lf 91268592222216) (lf 10403094675) (lf 10403094675)) (lf 954875284611965060) (lf 135255098540210) (lf 918839882200645672)) (node (node (lf 2886000675) (lf 828759097855049740) (lf 2886000675) (lf 2886000675)) (lf 14027448523) (lf 3391797) (lf 9150620983040286703660)) (node (node (lf 26941055082509) (lf 828759098526138390) (lf 26941055082509) (lf 26941055082509)) (lf 123709622493385) (lf 3441021) (lf 9150485882748046737466))) (node (node (node (lf 221195) (lf 1117015860944076896) (lf 221195) (lf 221195)) (node (lf 104466155454618) (lf 855785096081817648) (lf 104466155454618) (lf 104466155454618)) (lf 131407411962027) (lf 8265060165114212745244)) (node (node (lf 85771907383428) (lf 8560027915313891016712) (lf 85771907383428) (lf 85771907383428)) (lf 57729796874309) (lf 13872496543863466164312) (lf 1117004865827602472)) (node (node (lf 55528894275589) (lf 9932685332) (lf 55528894275589) (lf 55528894275589)) (lf 1008921229322158224) (lf 3342663) (lf 12885426228)) (node (node (lf 7449468967) (lf 91270471270436) (lf 7449468967) (lf 7449468967)) (lf 1843413) (lf 123154362794024) (lf 8265060184905422045248)))) (node (node (node (node (lf 1204359) (lf 9150593976835685220424) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 12752191550) (lf 1466419) (lf 1466419)) (lf 15772475619) (lf 1035937874518523976)) (node (node (lf 7526974222789667537028) (lf 118759604838488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115624272048) (lf 8560226106682844512324) (lf 106115624272048) (lf 106115624272048)) (lf 131407411994799) (lf 837764092583575592)) (node (node (lf 102815008792731) (lf 972852292208869384) (lf 102815008792731) (lf 102815008792731)) (lf 1044953874766045320) (lf 3350935) (lf 15704342568)) (node (node (lf 22542605918217) (lf 7674593213570546450452) (lf 22542605918217) (lf 22542605918217)) (lf 14564368581) (lf 3375461) (lf 128649974808628))) (node (node (node (lf 10000343173) (lf 123158993305676) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 118761215164496) (lf 34638307581975) (lf 34638307581975)) (lf 1108016365720846502) (lf 85765396955164)) (node (node (lf 7600842271574581133446) (lf 7231790284410349322248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 55530505183301) (lf 1007699) (lf 864791188308672552)) (node (node (lf 10537312397) (lf 7453178237092054122508) (lf 10537312397) (lf 10537312397)) (lf 12249124497688531337228) (lf 3391773) (lf 8633995055385167888428)) (node (node (lf 129204361732267) (lf 936830091722801172) (lf 129204361732267) (lf 129204361732267)) (lf 66526426865737) (lf 3375481) (lf 8634031089679745056822))) (node (node (node (lf 1237127) (lf 9150621005030519259220) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 8560226089090658467876) (lf 136352328261814) (lf 136352328261814)) (lf 66527500509225) (lf 954848888547082268)) (node (node (lf 12013723795) (lf 107761266884616) (lf 12013723795) (lf 12013723795)) (lf 1646665) (lf 958517) (lf 12885426216)) (node (node (lf 15235063971) (lf 936849886958714892) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 3522869) (lf 837769590141796404)) (node (node (lf 11068532859376786292772) (lf 7453367393773962166294) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1794139) (lf 3383707) (lf 112162668904506))) (node (node (node (lf 1269899) (lf 1117019159478976612) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 1044936280431722544) (lf 35738356244535) (lf 35738356244535)) (lf 130857656139946) (lf 112160655638556)) (node (node (lf 116558702747780) (lf 7969741112153366380552) (lf 116558702747780) (lf 116558702747780)) (lf 57729259970569) (lf 136905775456473) (lf 116554944118824)) (node (node (lf 94569074278532) (lf 6125057704176870785044) (lf 94569074278532) (lf 94569074278532)) (lf 5704933443) (lf 3244369) (lf 1117002666804314164)) (node (node (lf 16040468655) (lf 107763145932836) (lf 16040468655) (lf 16040468655)) (lf 1745053) (lf 116557292929076) (lf 116561118134336)))) (node (node (node (node (lf 1335435) (lf 9150620998433449492552) (lf 1335435) (lf 1335435)) (node (lf 12550856883) (lf 13960151120) (lf 12550856883) (lf 12550856883)) (lf 15772442787) (lf 1035944471588290644)) (node (node (lf 1187975) (lf 6124949611188743929864) (lf 1187975) (lf 1187975)) (node (lf 4765294659) (lf 999913472794427462) (lf 4765294659) (lf 4765294659)) (lf 131407076245678) (lf 94564711235624)) (node (node (lf 6862900449933387776138) (lf 7969930263337716285448) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 129206375243971) (lf 3227913) (lf 864785690750517292)) (node (node (lf 57727112241161) (lf 7674638249566820237332) (lf 57727112241161) (lf 57727112241161)) (lf 972894631594852500) (lf 3506533) (lf 15435874356))) (node (node (node (lf 11074117765) (lf 13691027532) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 828753601907441700) (lf 105015777091735) (lf 105015777091735)) (lf 7047274569) (lf 954848888546983964)) (node (node (lf 9731940489) (lf 8559955857719852957704) (lf 9731940489) (lf 9731940489)) (lf 97926681079912863791333380) (lf 679987) (lf 1008906378532012072)) (node (node (lf 10671579287) (lf 12349177868) (lf 10671579287) (lf 10671579287)) (lf 936861435992506508) (lf 3309863) (lf 116559775957036)) (node (node (lf 129205167055019) (lf 8560226080294565445652) (lf 129205167055019) (lf 129205167055019)) (lf 6510288969) (lf 3473785) (lf 8634085132875273601078))) (node (node (node (lf 2751602697) (lf 8634085152666482901082) (lf 2751602697) (lf 2751602697)) (node (lf 16644571321) (lf 1044936279760633894) (lf 16644571321) (lf 16644571321)) (lf 15638249672) (lf 10469408796)) (node (node (lf 7748434236364146507923) (lf 118756383326216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 40136939708425) (lf 7986798647) (lf 1035937872303685672)) (node (node (lf 12013887651) (lf 6124994653782087483412) (lf 12013887651) (lf 12013887651)) (lf 5436448841) (lf 3506497) (lf 100062269456436)) (node (node (lf 96768634470564) (lf 7674755344256643710998) (lf 96768634470564) (lf 96768634470564)) (lf 14967070875) (lf 837755301658050588) (lf 9150566947541339553850))) (node (node (node (lf 42333143965709) (lf 16643981412) (lf 42333143965709) (lf 42333143965709)) (node (lf 106115691405487) (lf 114361557975110) (lf 106115691405487) (lf 106115691405487)) (lf 7315742821) (lf 9150566931048665137180)) (node (node (lf 12282224791) (lf 8560081958509419560968) (lf 12282224791) (lf 12282224791)) (lf 57730333745161) (lf 136905708208312) (lf 14227767336)) (node (node (lf 30239724216359) (lf 7010501419716539875348) (lf 30239724216359) (lf 30239724216359)) (lf 14295916739) (lf 3473749) (lf 1035940071326974004)) (node (node (lf 16040583343) (lf 127554355527716) (lf 16040583343) (lf 16040583343)) (lf 1008928926708908190) (lf 900819990092513334) (lf 12885721152)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265096220299510841420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 13153910852) (lf 12550824083) (lf 12550824083)) (lf 107598678076773038304280612) (lf 1117012563415990362)) (node (node (lf 1433739) (lf 7969624018563054534664) (lf 1433739) (lf 1433739)) (node (lf 14161584323) (lf 8560262142076933308496) (lf 14161584323) (lf 14161584323)) (lf 1657385143260479536) (lf 105557411659816)) (node (node (lf 8043618172539877081226) (lf 81373255860236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8634058124478159274122) (lf 3293453) (lf 11543150636)) (node (node (lf 57727649128457) (lf 101165002440724) (lf 57727649128457) (lf 57727649128457)) (lf 122060287918230) (lf 3285391) (lf 7527136373262611120182))) (node (node (node (lf 13221798021) (lf 136353133035596) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 7969759141945038684196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258185) (lf 1035913683047612444)) (node (node (lf 14026940553) (lf 675614715594063880) (lf 14026940553) (lf 14026940553)) (lf 954875284611965122) (lf 2023603) (lf 12214255656)) (node (node (lf 14966579351) (lf 118756651761676) (lf 14966579351) (lf 14966579351)) (lf 5302214727) (lf 3244331) (lf 123156845821996)) (node (node (lf 1417261) (lf 118757322850326) (lf 1417261) (lf 1417261)) (lf 16711885013) (lf 3219847) (lf 1116992771199893558))) (node (node (node (lf 900799099506311300) (lf 9150639022727563657306) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015911276699) (lf 7969930279830390702118) (lf 105015911276699) (lf 105015911276699)) (lf 1925227) (lf 8486367050803601473564)) (node (node (lf 5704491029) (lf 6493992579054663139336) (lf 5704491029) (lf 5704491029)) (lf 57730333745223) (lf 2023655) (lf 981896874993221672)) (node (node (lf 29140078370853) (lf 96766955749396) (lf 29140078370853) (lf 29140078370853)) (lf 1008921229322191048) (lf 3195205) (lf 1116994970222805044)) (node (node (lf 96768634421388) (lf 107762474844186) (lf 96768634421388) (lf 96768634421388)) (lf 1843419) (lf 109960223064104) (lf 12483067962))) (node (node (node (lf 81000834017446539126980612) (lf 9933119508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864796144299262110) (lf 972891881070067792) (lf 864796144299262110) (lf 864796144299262110)) (lf 893005) (lf 1035913683048103964)) (node (node (lf 5972877321) (lf 972878683709308936) (lf 5972877321) (lf 5972877321)) (lf 119310502109321) (lf 1007675) (lf 123152013983784)) (node (node (lf 88858040197222780681601030) (lf 7969732111551181389844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728659) (lf 3391835) (lf 116554944118836)) (node (node (lf 4362477613) (lf 107763280150566) (lf 4362477613) (lf 4362477613)) (lf 193520556818512) (lf 1116992772206690358) (lf 8265060189303468556360))))) (node (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (node (lf 97318457409680) (lf 107763951239216) (lf 97318457409680) (lf 97318457409680)) (lf 1859683) (lf 12886007872)) (node (node (lf 112711552835717) (lf 1507451) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028272) (lf 999906875724578884) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 136349911810076)) (node (node (lf 32437539397651) (lf 7969876220142187741192) (lf 32437539397651) (lf 32437539397651)) (lf 972891882211803272) (lf 3227907) (lf 1117019159478976552)) (node (node (lf 1035927981531652230) (lf 7010510426915794632724) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12544308434414017740820) (lf 3440993) (lf 1053965465221333044))) (node (node (node (lf 2483200005) (lf 1008918473428697164) (lf 2483200005) (lf 2483200005)) (node (lf 11363716796102272647188) (lf 14496235590) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 128108608643239) (lf 16644104312)) (node (node (lf 1433759) (lf 6493920521460625080328) (lf 1433759) (lf 1433759)) (lf 1613893) (lf 974931) (lf 136347495333928)) (node (node (lf 156132597465100) (lf 7453160222693544607756) (lf 156132597465100) (lf 156132597465100)) (lf 44535388872717) (lf 3326223) (lf 9150449846254446313516)) (node (node (lf 58827831877675) (lf 7674728321559367811092) (lf 58827831877675) (lf 58827831877675)) (lf 53332287332425) (lf 3359091) (lf 112162400469046))) (node (node (node (lf 319495) (lf 1053958868151599188) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 1044936279626416164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8121032777) (lf 9150359765465805717532)) (node (node (lf 12013707411) (lf 96766150443016) (lf 12013707411) (lf 12013707411)) (lf 12027628456416746422278) (lf 991349) (lf 954868679756480552)) (node (node (lf 11208532131) (lf 7969786150348663422988) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 3424565) (lf 9150638997438796218412)) (node (node (lf 59926672416805) (lf 882806692101259286) (lf 59926672416805) (lf 59926672416805)) (lf 136903762026697) (lf 3473789) (lf 109963645616186))) (node (node (node (lf 352267) (lf 15033204832) (lf 352267) (lf 352267)) (node (lf 104466155389082) (lf 882806693846089776) (lf 104466155389082) (lf 104466155389082)) (lf 131407411765419) (lf 918820092602056732)) (node (node (lf 954848892909928580) (lf 6494001586253917896712) (lf 954848892909928580) (lf 954848892909928580)) (lf 44535120437257) (lf 1693419988264583272) (lf 13690830888)) (node (node (lf 11544076450) (lf 114359142055956) (lf 11544076450) (lf 11544076450)) (lf 1008921229187940496) (lf 3408201) (lf 918844280247222324)) (node (node (lf 11879702699) (lf 96768029491236) (lf 11879702699) (lf 11879702699)) (lf 1843405) (lf 136348502523944) (lf 8486421113790339317824)))) (node (node (node (node (lf 1335431) (lf 123158724870216) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 13154844740) (lf 3691421747) (lf 3691421747)) (lf 15504007363) (lf 1117002667811340360)) (node (node (lf 7527046280383705464964) (lf 936856482887630916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953567416) (lf 8191327254005001420868) (lf 12953567416) (lf 12953567416)) (lf 131407344877774) (lf 864785690750451752)) (node (node (lf 102814874558611) (lf 1044909887320539144) (lf 102814874558611) (lf 102814874558611)) (lf 1663051) (lf 3449251) (lf 16643981352)) (node (node (lf 57727112241189) (lf 7969741118750436147220) (lf 57727112241189) (lf 57727112241189)) (lf 14564368533) (lf 3391845) (lf 136347495727156))) (node (node (node (lf 11074084997) (lf 1035940071327170636) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 127557308317776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1908841) (lf 819740897712603164)) (node (node (lf 1140957193) (lf 666607516339306504) (lf 1140957193) (lf 1140957193)) (lf 55531042054213) (lf 1007667) (lf 918834384642424872)) (node (node (lf 86321998758028) (lf 90169349013516) (lf 86321998758028) (lf 86321998758028)) (lf 13758980293) (lf 3440925) (lf 9150503889449974857772)) (node (node (lf 102815948431523) (lf 972858889278636052) (lf 102815948431523) (lf 102815948431523)) (lf 5973385289) (lf 3408249) (lf 116560447045686))) (node (node (node (lf 1368199) (lf 126458065109076) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 828759099599880230) (lf 136352328261814) (lf 136352328261814)) (lf 136904835915977) (lf 85768618278940)) (node (node (lf 14161207443) (lf 9127378952) (lf 14161207443) (lf 14161207443)) (lf 44535120453701) (lf 2023543) (lf 918844280247222312)) (node (node (lf 11476983971) (lf 1044936278015803404) (lf 11476983971) (lf 11476983971)) (lf 16040845519) (lf 3359031) (lf 918834384642424884)) (node (node (lf 11068532857727317475340) (lf 7674728322658879438870) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12765696389844703002698) (lf 109960223064075) (lf 9150539925943575281722))) (node (node (node (lf 1400971) (lf 15435874404) (lf 1400971) (lf 1400971)) (node (lf 35738356211759) (lf 107764488126532) (lf 35738356211759) (lf 35738356211759)) (lf 130857655943338) (lf 954848889621086236)) (node (node (lf 1237015) (lf 8560036922513145774088) (lf 1237015) (lf 1237015)) (lf 57730333810761) (lf 136904835801273) (lf 1035944469373550632)) (node (node (lf 11544076420) (lf 6272631656766815633428) (lf 11544076420) (lf 11544076420)) (lf 6107586627) (lf 3375445) (lf 13422362676)) (node (node (lf 11745452199) (lf 111061680865316) (lf 11745452199) (lf 11745452199)) (lf 1679517) (lf 126452897726516) (lf 119859653066816)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 14497022040) (lf 12282388643) (lf 12282388643)) (lf 1053968771877191842) (lf 1117009264881107028)) (node (node (lf 1302673) (lf 7231754255613330292744) (lf 1302673) (lf 1302673)) (node (lf 5033730115) (lf 1044949469739221062) (lf 5033730115) (lf 5033730115)) (lf 7449944145) (lf 1116987273641295912)) (node (node (lf 8043492070650799079562) (lf 8560226073697495678984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8043708269824413548682) (lf 3178765) (lf 918828887084269612)) (node (node (lf 26940786647049) (lf 7969786154746709934100) (lf 26940786647049) (lf 26940786647049)) (lf 14564352151) (lf 3539301) (lf 15704342580))) (node (node (node (lf 13221601413) (lf 9150621000632472748108) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 7674593222366639472676) (lf 101717107859607) (lf 101717107859607)) (lf 7047274537) (lf 981870486713860124)) (node (node (lf 11879456909) (lf 82472499068936) (lf 11879456909) (lf 11879456909)) (lf 117111478853827) (lf 111830139851395718072385586) (lf 100062269456424)) (node (node (lf 12819095707) (lf 107761535320076) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 3408169) (lf 119858310889516)) (node (node (lf 129205167022243) (lf 8560262109091584475156) (lf 129205167022243) (lf 129205167022243)) (lf 8120967257) (lf 3506553) (lf 123157516910646))) (node (node (node (lf 4899282953) (lf 1053962166686482522) (lf 4899282953) (lf 4899282953)) (node (lf 1531963) (lf 7969876236634862157862) (lf 1531963) (lf 1531963)) (lf 136355080093896) (lf 819740900799725596)) (node (node (lf 1220629) (lf 127552476479496) (lf 1220629) (lf 1220629)) (lf 48933703852103) (lf 16712130791) (lf 1117002666804314152)) (node (node (lf 15235113123) (lf 84672327663636) (lf 15235113123) (lf 15235113123)) (lf 6510223437) (lf 3522881) (lf 12214255668)) (node (node (lf 792728653582860428) (lf 90170288537626) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698569883) (lf 954848891969896476) (lf 119859250413626))) (node (node (node (lf 42334217805837) (lf 136354877866086) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691405471) (lf 118759604551750) (lf 106115691405471) (lf 106115691405471)) (lf 7315742797) (lf 1008892085149630492)) (node (node (lf 819742003734659206) (lf 882806691161735176) (lf 819742003734659206) (lf 819742003734659206)) (lf 99135754527527676485861384) (lf 1121531562716496056) (lf 1008926169741606952)) (node (node (lf 56628003282983) (lf 7231862348601457147924) (lf 56628003282983) (lf 56628003282983)) (lf 14295916691) (lf 3490133) (lf 1117004865827602484)) (node (node (lf 1450033) (lf 130852890460196) (lf 1450033) (lf 1450033)) (lf 1843297) (lf 918834388602028086) (lf 128655746220096)))) (node (node (node (node (lf 1089541) (lf 954875277900152908) (lf 1089541) (lf 1089541)) (node (lf 837769598262853778) (lf 114362363281476) (lf 837769598262853778) (lf 837769598262853778)) (lf 107598678076771388835266596) (lf 15033491552)) (node (node (lf 1695883) (lf 81372987424776) (lf 1695883) (lf 1695883)) (node (lf 15235326147) (lf 8781695128555888640080) (lf 15235326147) (lf 15235326147)) (lf 1657385142991847472) (lf 112155286732840)) (node (node (lf 1286173) (lf 7231790286609372577804) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 3162383) (lf 819749696892747820)) (node (node (lf 10920940892388331929636) (lf 936849887495585812) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 135254427451542) (lf 3408241) (lf 918834386253217846))) (node (node (node (lf 7231862348606289805445) (lf 119860995244116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651925158) (lf 828759099465662500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258153) (lf 1116978477548240924)) (node (node (lf 14027202705) (lf 7674521149379438624776) (lf 14027202705) (lf 14027202705)) (lf 7822338331541218279556) (lf 1859795) (lf 864793387331960872)) (node (node (lf 14966841503) (lf 7969732107153134878732) (lf 14966841503) (lf 14966841503)) (lf 7449731147) (lf 3309867) (lf 1053936877919043628)) (node (node (lf 26941055131685) (lf 127553416003606) (lf 26941055131685) (lf 26941055131685)) (lf 15101272265) (lf 3375485) (lf 12214632502))) (node (node (node (lf 109960357789828) (lf 128657491050586) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015911211163) (lf 8560226090190170095654) (lf 105015911211163) (lf 105015911211163)) (lf 109412288176133265261609034) (lf 8265042150715703230492)) (node (node (lf 5704687637) (lf 828752500516749320) (lf 5704687637) (lf 5704687637)) (lf 48933166964745) (lf 16577781943) (lf 1008918473160097832)) (node (node (lf 55528357437477) (lf 12349243412) (lf 55528357437477) (lf 55528357437477)) (lf 8265082710607389065360) (lf 3162439) (lf 12482723892)) (node (node (lf 3154468903) (lf 10335338522) (lf 3154468903) (lf 3154468903)) (lf 1794261) (lf 116553870016519) (lf 126456320278586))) (node (node (node (lf 95117487743109) (lf 936830094608564244) (lf 95117487743109) (lf 95117487743109)) (node (lf 864796144030826654) (lf 1044949475108126800) (lf 864796144030826654) (lf 864796144030826654)) (lf 892973) (lf 1116978477548732444)) (node (node (lf 5972860937) (lf 1044936277747367944) (lf 5972860937) (lf 5972860937)) (lf 128106595131529) (lf 1007725) (lf 15033172008)) (node (node (lf 127005875364007) (lf 8560027921910960783380) (lf 127005875364007) (lf 127005875364007)) (lf 1744981) (lf 3440987) (lf 1035944469373550644)) (node (node (lf 4362477609) (lf 11140644902) (lf 4362477609) (lf 4362477609)) (lf 193520556769360) (lf 12214919222) (lf 918844281857867848))))))
set_option maxRecDepth 524288 in
private def p17169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0601e816a967f103c26f84c48107080c04181d88417002402e4205841602641024b3d959e154a59dc273042a098a353cb3b0d4e10fc3c74b3b889210ec352411588121072076c0c5022903a6076800701d10b1622a84f0857b0af400582c4967316a428884a0966f083c2a68222966b15dc2e2406788ea019a599c5710b1e106c2588382966313841d14b2f86e60e52596c5a90b36118a595c1b304d12ca62b9838495f32be41424b27836611b2592c501094613a2591c1b304c5019e034806716392c8657884e8963f01940318124963b102c231456586d60f4212fc1f104be159258dc0370119146628c8560963310342354b17805602321edc135019604520efc3db01a5051609a80f680f3077c0a2807880fb02c4012832700f92c5610380ab06c105f6032804703c604cc0be4b1386020182586c41516192c4620b84c4961f0fb40754ac5817e0822551c04d027602b22e6c01701c9172e09e80f68b9309dc05645c7881a11c22e1c2ff00bd17061c882c28b7b13bc22d45b380360b022d5c55d063e0ad228ec39105890b2614a82c883572afc20f407980f214740d5429f8a02155c142429d853e0a7426241f583ea09fa28bc02d156909162b585c4847b08f425e82448a07018c28b436f86de140a177c42f05dd169601c8ac480b3010c02c446389f2118a230c4f908c1117e27c845e883f132420f407d80c601f20d5c0670355042e032810a85930124164407980c601e2163c049058d01ee031807a8b230d5c5514227899a089a112c4cd044908a626682288713132c1c4438789960e1a1c2c4cb0709088e266822289cf131c27343d189f60f42275c4c709d50e0e265838288431324210441b8992106a20ec4c90839016e026805a8b1716cc2c845598b861702296c5c30a59141e2d585068aaf15642ab454d8ab2153229dc5590a7514ce2ac85328b13162c2c445778b1615da2b5c58b0ad514c62c585308b3716942cd45698b4a15a22c9c5a50b2514262e685088a0b16f4282455d8b7a1572280c5cb0a0117162e485008b83170428045a98b8e14022d3c5c50a0112de2d484b68a13169c25b40018a120002283c50700011416282800095eb013c57a45bb899a16ea56fc4d915bd2b2e0378aca959300e4564431780e20c5a048c06b0121023e035808e8303013c0c0431b80e20c6a0c2c04f0309060e0278182830f013c0c341bb80de06ea0dcc06f037103de02680f680c3012c030408d80d6023202ec04b00b9034e03680d2822f01b408b411580da045208dc06d02352ac60178ab08313013c0c4416d957605b229ac04d0a692c36209801c961715242a0c5a50a812ade1e18ab6960302a458045998056012c2cc4b09817e0d1c05645178a2e01f2583c1ed04110c66038831885971094165431d80e20c72291c09b0156081a28ac09b0411024e28a809282fb05f404945158a46145402c4b0587220f2a286c097014e081a165c50d05952c0e0fd81fd0d992c0605384928a43000404985210a0905260a481d895ff030c0b745178a2e024a573c04f15cd06a603381a895fb04dc1234afb83f20a222c1c03902d514fe27782548a3b14fc2c1851c811701ac05b81d301152be62d8855295ef036c3cb4af583d20602579c4e715e314042d785c30b8114e62d2853895cf07a45734aef802e001c0b5457d8b8615f2576c1ff050516c62d985b08ae3170c2b84aeb899a084411245bb8422088a2b2c13705010d3e1a784928a4f0d24056416f809a04ec0b745158b56145228fc0a9050114662de8518811700d404545178a3e16ec28b450d8aca024c28685268b3b148c049456381260b24291855f8b56158a02dc02d00b514ae2ce852a8a4b16ec2af45218b7a14820bec17d0a490466036811895730a040f582928b3302d402d4535818603da285c071157105f60be850b0a6908d62e1859882df08d407b416782ce00240b74ae985fa017a08ec06d01960472573c1470301017e025805e95cb0e4407545a3893a144628885a295c702ec1034ae180da047256fc3bd09e9054e0a8815309892b76084812295b716bc2a2c5c30a892b660fb82828a8f14041fe85470b812b5e26d824909e92b5655d801c8a9f17342a74ad38ae2151e2e185848a1f151c142850f0aa52af611285bf8a022af42a3457b898e16fa274c4c709d115ce2d9857282d300e40b4456f8ade17342bd4ad18a5e2b3e2d98546959b005c00c8416959707bc0dc450386d60dc415980010ab616ec28143f987f20d9e2d885b30b0d0d761ae809b06cd052e0a5814904d12b2606380e4958f030c072482f905e20de218843b106d20be4198433105d0bbe177891505b22432177c2ef122e0b744854ac581ca005c0b54ac3812e026c1fa42ef85de0b5c487409f813e029400e4ac188f613242108abf8a02164455ec5b30b892aee0a5814d09892ae61a5831c956f13642784ab58096016a559c34706c92ac602580bb00b90e860f68494873b0e8425d839c955f0d1c1fa4aad8a020a0c2e085c30aa116fe26983b709d10f3e27d831108ee0f3c280857b0b9a16fa555c4c709ce1074554c5af0b1f170c2c74aa78a0215042d285c6954b13ec18883d081a7034c08b4377898e134c274437586ea0ddc00e4189829e07bc0c44aa388fa0ca2550c1fd08fe0732272c4c709c920ae1aa83591055) (ReplayFast.packedGroup 6 0x22c22f3c3f707f20d6416680a5012a012c2f38365121523d6169890491df102c23a841c8bcf0fe416680a5012a0d942f34625897e12e41cf460991ea23ba2f3c35900820294051804f009623ac2f389150766286c3128425092a24622f3c04b06b20b340208b05120a0b4c22d891687f30d64166860907f2179c16a8041160a2386052809506ca287a2f3c0a5012a0d9451243f991c210bc1ac89df05be0fe44ef82df0c120d641668041014a0254027800f06ca29742c18a4b031a179a4efc04113be0ecc31349df86b20b344ef4a1b87660e9c30b8a0d89ba2f6a4efc0a5012a286a470c60906b20b34052809511c2277c17a82ed141a286e1b28a92941b01040528095160a0d9454149df859a029404a8365152d23861ac82cd014a025416a82e111c20d9454648e185be0b843048359059a01040528095160a0d9454e460986b20b3405280950c12238417089bb86ca26d249cc545045123861ac82cd014a02541b289ac8c130b34020845a87f30fe4275460585aa29ca300c2cd178d176e4ef81211271173e02689bb01f2259212ec25d043d143e2d784ed8a8a088a165cb8b09d508b644f81f591260484460404191c22f5c30484ef00820ef4166804b0022000c0fa88f9058614620fac2cd0096004400182db059e0b0c47b40f18a3223e2020cbd70c1213b427785db009e0134006800317aa035c020823d048603ac1358215078e180430285eb0a1e2baa020cbd7078602842ed8bd70c1213bc470804f009a012c02085cf0bea28444fd88c913720ce411680b301e228340fa8a1b03ca0b2a304cbd711c20f0c1de860914de22ba304c00d000603ac30485eb0bba037c52f4a6f85e6271e16d8a28915f012c46b82d9119d144e15a855d0a2518562418b948bb72f5c470804d0096003400185db09de185407583c314de274c45789c7179e0b3c47c4bcf809623da4e3c2e701f2271a457c8af13470b6c17389a2915f012c456c8af059e22b2537c00d000603ac026804b0c1217ac06f8bd1115118561de8bd68bc318542f0451985b60b9c537407b8a3201ea4e9c01100060b0a2edcbd712c20f0c2ed496189b6092427945db97ae23844b08be50bb60b6c02582d911ad176e02589d3121e112c025800d0006176c1de80eb0bc2037c45749d3809a0bcc5e789d297cb1364279496197ae17d4027804d0096003400184d9077a13cc30485dd0bd603ac06f896097c707fc1444be1831606344794bdf969e2f765c182228c172f6c3054bd9814a02840268bd8940713645ed4955809e280a45cc04f009a012c5ee88b901fe25525eec04f009603f407d88a297b70134309c373073d182e30983af0756182a309c613076a182230ac61502f217e25ecc39f06f20fd2470c8e117af2d3405280a1009a0fd426c8379073d2f560268bd117a7012c4644bd192be03e44dc48e1878623824e4c00d000603aa470c3bd001a000c5e388e1139203ac4cf49c9809a012c47d80f91391238627788e117a22f4c2ee48f5831623d25e9c5db001a000c2f080eb01be26b417089b497a3177402580110006242c48b82d3120a0ef41614bcf89de003400180f9077a03ac4b548e18006003c0b588e0979b028c04a820894bf013c025896b12b6065444f4a37961e2baa470c04f0096297c5e68a37032a23825e6c04f0096063c0cd88ea94bf013c025891714be06345264bcb8322063451f4bc98006003c0b54bc7814a02541b24305860a01825e2c29505a20b1a5e1c0eb17830fb40724bbb80562eea574c03115d12efe14d831685470dec15184c4977b00240724bbb816a01725dccaf909d52ede2cd85808cdf2edc06d80df0cdd2ede32780dd0ef917b62f685d101be175a2f6c0dd01b617b25dac373176713842624ba789022e9a5d8c02d00bd2ebe26d82c4975b12cc1134bab8816106a5d4c4a709522dba5d3c2ad0882106a5d2c47b02c2089c2a4854b0b2615dc20e84b107092e8e23d83a7087a0abc599432d8b5215a4196459189c20e6a122c2450b212e8604481d8973f00dc04845c780e201bc2e345bf899a16fa2d0c58b0b412e760bc8a54973713345cb4b9989ae13ca5cbc5a714cb2b3c11149c5938a293c1168a64972b057c2104929878613d2492cb9512520c844924b9586460c944e74b93968a0fea5c8cb3516e52e3e1e084f4971b15dc1c144b78aee12da5c5c5af0a8a2baa5c4c2250a9a16e42744b8780d601bc5b281d6970b10745c1c5930a912e0610780db04492dfe107822496fb13741cf45bf8b7e16ea5bdc4c715e211242734b7989f614025bbc43f08392dd606f8225161e2dce1d58b7186d60e124b0c95b113e2544116819112c20a2c4ae44638622118a5b7c38516db0894587c54d0af1004e0358013000a01b4587812e96d716a4288849a8b47168c2d44b698b522d9e2c9841a96cb001400a816a96c713f42ac4b578a9a2d5a5b0c211157913d626c84f496532ca42d34b5f966a0e0a5aec4fb0ab12d6e26384e50b5e2d662c78559095610725abc5b909cd24f6090893c8da307bc0a7818283971bb436d82ad0da1055e26685450ab2072c114415582aa055c2624b55898a055c1344b53817e0d8a5a8c1e7040d2d3e23d811495532aa42734b4d809a0e725a5c40b083d247e1918321123d2d260fe8aac968f00e40754b458b1217125a1c1f30301)) (q (ReplayFast.packedGroup 6 0x2cec13984db0492146c11f4c2182c21a62195c4f90655307e26d8249047d142610784d50a112b661358ad8980b2e0c1144b5f88861bd257dc55715f52a6e2658b5e952b30141bb4035806a02422b5c20f04450e061c08a9486570ac423b84cb0b8a169c54d856b0b160cac0e1860a950f2a1c2804c1d9836219a59bc16304512a9e23a8aa690632cdc280473f842a09cc132472d8e7e120c240872c8e7f1cfc2428830954f11e423b872a839f2a9c0e74c1b875203845f44c19806a0232113cb83044d305e0fb81d4982b0ea45f4cba917d12cc61bc8b30982715dc1c44c1180e60772607c54b0a9a15dc28084ad070d30362668b209817098c09b8116981313e42058475180f2afc20e4c05841e143a043c08703b1300e26e84c49803131c264878e97ff0044308460f8022183a5fec1e703752f4e1d4847b17a52fee107822697f3037c1124b1d88ea2c725fbc4dd07352fd626e842c97e70f045f8c4d907352d8627e84cd16c12fbe2bb859497db12fc25c839a97d704d4065811697d313a4565c5af0ae315142b88aca97cf12d41c24bdf874a2dba5ebc50f09d52f4e21d8a98979f16bc27545e78ab2169c2d78acf0bce139a5e2c409086211ec5b44b35966a0e1a5cec59f09352e5627788c8956b2ad41834b77803a08742b7c37d098915961b585650ade0e0a5a7cb330b5d0356079837d01a92d3659e8288930b26444c2818b12e52d2e005816a968b080c0ee436786ce13aa596c3ff093312641444b17959e0892572c4c709961e022f5c0110bd52b6e2d784e4953713e423a8a9a95970e1454ec4b504492a6e2058b2c90e311ec4384a9995e213aa547c4d30ead1e3623d84730f1922be2188bde887310e45ce481588f62a3a305c475115d18061a8881487f30e9430542ef85c21802118c2ef07f105460a8823093770f944dd4a9588ea2d2a548c431169d0516065814486b7109c1ad4a03877a280a0efc13903bd0f4625883d0951f05845bb4a898b3e127253ec1e9030d286e2c7853693c70b0c1f582c0846308c40c24147828e06124e9c47b083524f6260842a91eb130c12148e1827e0fd2457c2b11695205e239847d08f620c2322c93d13c5111e21e8644886b10f421a844710d9205616d84588dab205c24488188d9f1b3c21984490da91b3e36b84371029193e322881108921b4a322c44b088e1c0a315c2b1055e1b3a2b6c0b5162d157e02b870e867702c419d85028abb104400e451b829e2b2a248c4910a36190c0b086448a3705740af864e892318ac31d81630c5910a626e8428891f123c0558490872306cc0ea435b897212fc0a981e903050ace1718327004a02c419c8295178a15842af855d0ada0acc1d5835a80fb0a5419c807d0a36157c163430581760c12052c4810835004602680a500220e4445782df137922be026804b116d029600888e107220294170804d059a16f44df40a5809a012c45b8011802203e405288f511c20e44166804b115e2334169845b143522be02584ef14360b4c46640a5915e004416680f913a6029404a804b07ca0d944694a1b8096235a4d5c58507fd22be1c888f511c20b6c45784ef05b626ac45749df968a0ffa47ac01101f223d24ddc04d073a029405083df07e923d600880fb11e924662c4855491eb012c46a48e18022035c5ea45cf83fa0a2222cc45905ce0bb454b445995060bcc544439180220e4406b85ce8723012c467438b919a234c16788ce802311641c88a7d0022012c47088cf00962334025889f05a60e2c46b48e188b22f4a45fc2cf117d180616c88f488b3180422c8a108c0318041768459152228a2300c391143a116616a839112c629f44ef82db05aa0e4416688e087170fc422c804d09ba0e8c1c589c888b313bc22c439194fa00340018ae50c022a5450d8391059a29f448c82e1151e029404a89ba9233012c052809512312a5650d82db07220b6402588b5152329f4547c4ef1355286e53e8a1b12c92a1e2a6822887232f544e48391059a029404a83e506c90e4653e804b150e0e44454899d05b6267a543ca7d150e286c4cf4a87951e012c16d8a86951f29f450d899c950f27244544a7d80220fc45a642e989ce2b6c11242dd85ba0ba448045e585b629f2201c2f114e90fe61fc8a8505ea2a221fcc2eb05da2a6a177c2d505c20b7c5484011859a100c1fc8a9d05de179416d82d505be00445478401151528362418163122308a45c184208bcb100c54e82ef122217941668a0c92230fe42018a9d05de10041668a9905d60bc4543891115290bbe54e8403059a012c5ca82ef179e28344874bcf80960bbc1668bcf141a246a5e7c04b05de0b3416b8917141b28344e440118022000c1c983e7057d2f1e48782d112112e561fc8a9d08022d325c5c18b118928365068a0308a12446008800306620e4c15f489b92220c9444d4b05842a099254ec40313be0fe2537ca1505b62842525ca1d05b6287a50dc3911391277e1dc89c888b30b3422c49ab859a116a2f3c4a904490fe61fc861e8bcb179417882f31535179654982f5152d100e4b285e707f20b342018bc705b617945e4897a8bcb013c4c6818d0bc9100e16685e705aa0b7c16d83e50806274c4d5440387ca100c4e989a68807100c4e989a892330d944584601859a0f944e945e78096227a1fcc04b07ee0d641fc85e70c02) (ReplayFast.packedGroup 6 0x2d3623a8baa968b13346004af982ae2be20e4cb4d15d5055e27f81c902ae311a57cc5590b4e15445678c4305112b862648b589533080c10080ac94c30f042784a3d805a017215fc03b057d251e56e8ad115d5250e57c84e6907311cc23e8838927f02045a2491b8062017a2eec231120e177448d40b581e60e7a047c0b5011d20761b583868857137c21543f595c20fd20e6c3b71039069e0d381cc8faf2f44464444d889a2a622b7c4fb09fa1f5a14dc4dd0add070e036806f04d10706038829a837f06fc5308947038629020dfc1c1037e07144a141c1927e070451e4b4986f22eca572c1e703da11b2570c09718d907e60fc81a2954f04dc570429b85360072550c969137b26f4537c0f911a929961508316939f133457249cb83e6060a46fca6f11911776169890c8193004406485dc8767137c1d984c48193032446f8bcb146923a60ae85ba827f04fc1ce48bb84660e7a42ac2d905e623e21d9c21710a909f602780a304f90e5e1cb84c481930ecc064435f86920d7a42ac219003920fe1a983fe8767065c0c588e8875b20fc1d683b2907f206c42983a710d50eb61d683a9101d03265278bcb11e1031e06380c9098920c626280cd073d1fde2778a728fdf0d4c3f747f184220ea45eb427d809a028413e823c8e9b05e43a647ef855617261d38a8a84eb09d42e447878102080c0ec4747939e22ec16d89ca8e8b0e7c2e5839a8e731d140b187928e6b102c22f471989f221422aec2b10ab90f2626b83c90d47113c278455d855e20022a0cbb7154908fe11f8867047e21cc351823f0a8211e43a14541876e131c3c8874316420574382423f87da08fa207cbdd08390e0626e84c5081e157211fc54110d208fc38c854108ea13e426488430e7a169c567858b07011c663c4854187da1502351c3ed047d1a4e12a816713d105b601e816c8a8308fc26383e3164a2f4c263873510a21e0c5af8c22847f08fc43a823f10d6150411f869307c6132443c879917222182349c48308ea1d1a2a0c23f10a50e06264848302c62cdc1c08b2088531304214432b961e0e1a11fc23f0656219a11fc32b0d261e1c2a0823f0f6a1ce40b1848307c6215410784c9172d15061f1832b0d261fc439c878710aa058c24184c90b5230d42a087b516922a82349c32b0d461c64205847509f2132434946a386561fbc0b186a28fdf1324604843f0dfd1a4e2d48593102a1a4a2b9c58b15210cae1958873065613e43f783e30f2213342d3857310b614f41f6884a8e93083c5fc432b87c62c94264832b047e1fdc41f8c410e9220c43e1483f87da11d426485a7159e15cc41f8aa7041e29942e7c1630b9d2a9e29e87ae907f1cdc41f816318c91fde26487970e3a1e1423a83ed0f061aa41d5815f184e3024157842f156e1dba3f7c3ef154d1cc621f8ba48e5b2e0c40a460b889e2ada2e7cc210e390cae1f18b250b9e0cac3fa872d18990cae2e783e30fde1fdc264872d164a0cac39887490622091415883ed0e690cae264872d164a07f4195883b06ae2ce421f870c86571324592872d0b52164c205832b02c62054373860b07da30ca195c77906220cac61dc3ed0f051fde1f185cf0fde1cb463c47ef8fd61ca43f787f706220cac1f687ec8b9f0f8c5928c3b0b9e1fd4626c7430f2207f46264be78756037c2d38abd0ae62f9a5a4c1a5042a098c1358b4898ef07fc63b4b9181be2e4227bc3c309ed31de21f849c98671e0c4288c33087e1bd22e7cc77099230ec1f18b2518f2173c38e85a70ae60fac29e87348b9f0f8c61d8c7709922c942e74c7989922c9439b85cf8ab215442e74c7789921ca43fb8765184610fc3664c3b88e63102230c40b08c12d565aa8c3a985713e46154ba38b42128242bc4fb09f2215a5cecba317392cf61428b3d044931d61c38bef17550ca6188832898e7092c4944c7197de1082637c03301d52dd61078b7498db02a41af4c6b875e1daa634c2a106350a961bd82a495f72bec2804c6786b21fea632c0df045121e627c887896e713e42ac453d81be2dca0d4c20f1579050e0a185070a7a06a2625c3b117d1215627d84f910a92c9627c8c4a96432c942a68223095e12a45904c63895e088a1d9c8430766201a630cc5504c51f0626984d10f81317e1ab83590ecd314e1ab8c5298bb0d5c24d4c5b898e2a6262cc26504ce01bc62a4c5780da01bc1334c558436087400e4abd899a2af242ec4fb09f22172592c5b91649314e1da89de8e5b11cc3964c5182ba088a627c103154931362668c48989713ec42f4c2789f6309a624c559188f15441444c3f987e049a622c3bd10f1310e0e2822897e30dcc5f84b17962e128c2578b8889db2aac2d784b309d92f762548bdc9063058c4184c418e92120c4394c3f899a14bc2998acf0a0212bc1124bf1877a2fc25d6cacf1759104626f8411098930f60b181610d2d30ee134826503e206e258bc4c7162d30e62608262986f08545da4b17981a169c2548b168d47057c3514b85970a08a261ac4cd106130ce266884b18461cd2618c21509b61312617c4cd0ab12aa623a8aa917552e365c68594985b058c0b0868e8acb0ac42b24c2b957e2eaa1c1c3a7055e0e0a614c03d0585309e1b58a9a984b0ac45994be981be2fa24c0c96d130210944bc4c2382c63022609c15d0dd92db65b683888a37304c2ca423f842a))) (q (q (ReplayFast.packedGroup 6 0xd6e1ad8a8481e303c453a41f383e6061a390c2b107521c821b3c3b706ce0fea579cb4f09d509860fb8290810f09840438c54946310fc5184aad889e2e6254ec1df073d0d3e23e8c5c82ff05fc1a74a9389962eca515c4dd06e60e6a1adc35b152527e60a68582871303841c449cd96c616ba1a4c34906c9170601d85c081870e7c06187448a3b00ec28e49038a9a2a72434cc05152115060b08c051029117e188854108bd217e1de8ad6907f036c0d4481b89962ca240cc4d30fc3131c57947c382c213342d485010b261534259841c8da713345f3465b81b6037c32d465981b6037c32c46cf872e105c5668bbc8cc7241419189028b0f24944e641cb8b0e072c370462b85621da20e5c1cb0b0e0aac36945878c56072a2bdc307068b0d1418b455f8b4e12ac20d4521856231d2220c48108ee21ca18cc0c5022d0236019808c83eb0f7c1f584410a4215ec0fa8311077a21820fac3eb088215ec331838d071e0f7c1f283bd10d60eec40d83531036157c0fa83188abf206c515855f155e23420fac0a901360c6c1a280190016259c50f8a25022e023402e82d503e915ee1de883c8a433114220c66307be0fac1f2844110d220ec42f85210b0a161c1dd858f0a5a16c440c857b0f861b3c3f08af715b91b3e61b8407174e21ca290c3a5107e0eec40c444d82c2110c5c244418cc611041f5844d07760e9423b85210edd11361dd880288830f7c592844d08e60fac41a8441074a316a226c4c707be2c941d28477089a0d4c4ef444d88ee0f94263844d0dfd198e1ef8b250d0a1b3c1dd86628d9f0ef434384c707d619b423b83a5089a190221ac4350d9d231e5568b8b118e06344fc4b8b832e2e2a556c9e7118606444f24a05805e017a4fac1b303b5064e2668aac831f27d40c7819293eb27d446b818d1409032e39f8b3b04e6032c368824698070ac40524aab89562aaa0e4c0db03911cb637d81610e5a088a600c47b0e0d2ece06e8b28872f006400580e486b7247c173890c851b1034228424189b6258456b8c1f04820a341ad83968b4311ec21884090936168420d4ab3817e2aca5a8c0e1146e0e220e7c48500ee073a51ec1b308e126e607487d69363123c24a834d08e1254605b81d116a10c4e1898b1892470c0c09f45c38062170a164c339059e0b22293c36107ce0d920f6c0bf03da149a09fc0bd00c104ee09d813e812702cc0494921809602ec05642a186960a8248fc91f120e0b6c545491f859e0b5448a451389f2144a420c3b1076e210202cc05912bd237650b88c901fa26e23e9c0fd01fe2542289c4fb09fa1f4a0ccc91f134d06560ca89b1064a248a0cac3270642248209bc269026e098a0c9c9e5032a230a0c7c19b031e2312083c5130332041c0c985130332041c46e48e7817a28f234ec69d185a1b2246dc4d9077a13c20ccc5130332066c0c788e68327064c46d490985b60b3c48443d381760182197c32f07a62eca5ffc37318052fe61ab83fe962f038455e4a338c8a25a2290c0db162d116621782e108b1067649789d702422562083c195033a066c5194105820a041c2904be980de01b410a826897bb048449845db8bb6259249ec4bd12791c1e22187068227044c0d78c60822700740898c5897b706cc1c88bd783b6084e05b808c81b3084c06c822497a70ac45a64bcb97961e025e8c43b08661e2a5e5c2b10eed12ce25982229747044439f4ac182c2295623d84210b2e15346318ac094a711ec207454787e2151a4eec48313b9156e0d98b3a8a4b14942ad433386662c6a03dc0b1058e0c8c03d4a4f88f6290e2048b68947711d4615494389a6250a338c67101be194a51ac43110991186070863887b31034236431d83ee1182150c2a107b20c724eec163081d1fde3fb8a8a8e432ccc56d45b3801216ca389c03301211c1e0b0840e8d1b13ec2d3460997461082289c5130c122392289c5130322063452145139476065c529401580360054007800918c1023e1ee83e9022d00ae015808e852f1c8438981610d19016638389348047008c14b83250a2602bc02c49db93b6291c536818b14a9276e4ed8199031e293a4edca3f032628d249bc4cb0ab121b64ee8121126d1c1e09089da886f21b421b870308621c1a5dfc15d02be1e3a436c449087610cc38047118e221d540ae871e8e2305840af8710886f10fc21b886c976f13ec55e4bb386962efa5d5c3cd022d2d6e04b80a906c12c4e003801905812abe05e8b12827b04f4557414f829e07bc0c040cf82a6061c06780a701ed2b1e0168ac689db07b428a83a0808b0114023822e881f13b4252840e89db13b427344f789b213da2cdc43b08f613245ad84a50946301a140c34b062d07c60f882808a170df41cf44618816164c2cd846108390cf6285839a8127010c049415382a60612163c33d05320b1a5cec35908f62e725d2c161115d2e5e2068b26848b11f412249c995a2048a4ddc0eb17a9189e0708b7e8c2f0b5454644cf899e2ffc1dd89ba899f187c30b84cf009a012c0068003076e03ac5504617899e136430f804d0096185c4e483ab1541133e26c86270be60e9427084cf17d217e2267c20f0c36133c1d284e90b5e15145fc4b9187762f6a5afc0f911ad090e027804d098212e4121446188c205640d281d496b32c9c0d98c3894c31364530473588ea1cd2230c47508c1) (ReplayFast.packedGroup 6 0xec442545e980320dec3a2413b82760a422f0c1df0739174610780e105622ef222cc5d103a90bbe0708b6c817302e40ee42e588b20bbc48082e51215176642a88fb05c229d22ebc4d3041e037c1d88b888bab02dc04641838da2060a05ac37d016907a627c870c8307060c0f481d486c7026405583628ba713f43e840b589c202d22e8cc1903b1118623086ea84f70dcc13d4583877628aa13dc3bb072909e601981dc815b09e413d80ac8477130c11d83a28abb036c4af453f81e6039224ec43b093913a623e868c899f223460644bb89f221ca24ec4490e091236145839087f70dac1958aea87f3038417443c98916123405643c597d6091a1dcc4c916d10e061d282a701ae2cba191c37307010c8623e847b0ffd0c76086831c80f301e41dc8323064225221dcca71064e252a006c00d11360c84193889880f3253453d832514e500864a78021015e01e21d9cabb1681000e00184ba810f000c043438180060e020f6c00303d9044e001811286eb000c1d9436780062dda18ec0031531070600181c084eb000c13a42cb80062c22056c00301590076001801c8487000c1ba40fb80222c9a073c43f15a902961588243094a129c5c680a481430d2456d404f8762013a044c08903b50256288847b063a1272047c0cd02dd013e1a48bce809b06cc61c8a3c801f13ec40583df009a13ec40583e11026201c407880306ba0af4007404d89f60f74405400f86ae003a025c8050aba2042020c4c50023000c586400f8562223a006c663112d000e2f480110c2202540478003001e013c0068a0301d601045c7824907822f24026804b079217842f7862101be0584450895301fa25f204ac08f009e01040078b8f049205e42ff408f8006013c0068a0301d601041e0804d0096025445c89bc80830104027c5e9002218442f9808f099e03ec12880a1009e2e4430f861b0756037c60a8603146e1872050cb91011e02841f180e6809f003c027804d042a09cc12340fb811e133c0068003172226ea073c00d0006039c2f683f10c3e013c0258bd9074a03ec2f883fb12b6227c2c2818d127103ee2f6800d0006039c1b3842f14bd02860268b30811f03ec1dc800f0142003404783e507d21cfc2ec85d10baa175c2f6844907620b2a07dc0fb0bfa0ee42e985fb08920134025825111ba0e941e283ef09d617e42fb83490b5d0efe1d880dd0a350ee65e48003001a047c07283bf077225621dfc11f07ca17b21dcc003001a047c072804f00960d6e4ad818d113d082627d87e0820f260c453818d12e103ee07d822b04a103ee1df804d00962372064c2d51449028e5f789d2812b013c45c898e801f032404a853f1792003c2f4804b0146238c1ad8bcd11e5028e07d85e903222f3405140fb92aa003e00781070b0603ea083cbcd0bd2013c02588c6814717a402780a301fa29040c68a508147013c02689c1031a270a04ac5e9009e012c051809504122f240834377879a0c5a07dc04d00961f4c45b80fb113d0d6e027804b032e062c4764287841e2e2a13fc20f176d08f623d8431047909f648c828684871204390423d88122d9a064c0c9009a012c11e83bb11b908f6026804b001a000c07587d681932f54006800301d6181c2f5827d0c1e004412184cf07f208f406485f48487013402583b911b908f6027804d047a090c1358011009e0a145dc8553085e16c421584e909a21832064c3770b72155c54a828902b207dc064427d809e013413f835b048630c413e40c9809e012c064427f8146025410486070142013c026827f0bfe17a40ff89c48acb065c476441b881210c420d452589922f12199c333122e185c54b43338c020ccc4874447920a089425784b51669048649d812112cd0ad659084470c9e10fc36b4025864e009416782950592149415a406980c601a44964563862215921a0c29500920d042b14587924a161c493832713a91a5e34b81fd0d95293e27d8a4e983f28f41a68b26983b13f43f14c0f83660762604c09701520d922e7c5cf0d5230160af81610e39047608e812e954f04bc1f18aa6823b0f8c08e4be7817e0d925dec9050449146e158851b180512165de8833090a1d025dec48309021cba3e1c43f0f852ece20485409393042406d89c8961f2c3c5b847698ed231ac3bd4769876a0eac3b44a3b899228ea5d3c1ff099211ec6244b9d887a2e725c5c4d305d112861ab84a08bcf131c2f34b85877603a219bc0b1066d2d7e2398c5a969f0d3418b48e788fa239a594c47d0ef12c8621d864e8f9311ec23e87c895ef03a44af4ad588f61f0a32cc48d1631140e32c875e866f0c8c19b8502946f28dc5b846738ce6037406d87828ce719cc32a49c993922baa338c67101ba036c3c04a8589fa09b414f49bf81b62a4c25a8abc8ce7037c339496b92d62d7c4df41cd87620732370c47b0dc125a6074866f12d11ff61d783ab0ff92a0e22a84f288f311e43c8490988ea20ea473c47b106911e64258c1d0d010d262408c2483eb0fb40fa40cb8432032a199c2d91211069e23c81a6860302fc1a441358602239a08ec135023902e605c833280fb0b3c03e4a6f899a2c8248fc47518e924162658c0e91eb03ec5374411842e10420a4c167029205aa25dc03915a90d6e25d88f485a30d6c48f82df05ae0b44482435b86b62a0c17582e312152a0e54182f11201)) (q (ReplayFast.packedGroup 6 0x2c7c14280010a0e09c4137852b0216049403a83270b3a0d3c1a183fc849f093c443421b898e086c25284a316d1140e24085d0839b131c3af8a8f139a139a050c1cd076e0282272c48309021c5a23ac5e7094612bc174431588260c52226c4c9149d021e27e852480db01b40434143890218cc36d81430d5d11060af86ca83d312742268503100e110437381e908ea1bfa220c4e50e0e110448444e5906a12ec433847588822152226c3e907ca13942818807089a1b9c32086f50e1a03845e985211206165a226c84d0cda209441d80e1081611d422644e587ca139440345038fba201c28187d50f660c741f687f1105a1b9c3e681610b7d20b642686f5014a1bfa3f8c4810dce20b43e6882502c21fc23d9c5030fba201c23d88610e0e1bfc1db87b290c31f7423d88070faa156c4158846909b1204383450387d221341f287dd100e11ec28187d18e0e1b9a281c50309fa08443838641162e1bd2281c6c30a061f440b082b1122121363ea83e50fba201c1f4855b11ce211e38386bd0c82050c37a47dd900e1f54423886711ce21343ee84fd10ab0edc62d484d863a20ac3408c1b1095211e40388e7108e1f7427e821107ca212c58b884987d21a02423c8070faa0fa441584e4863b0e444fa893f00d6021418e8275183e1304008810f165520ae0d98bdb000e002c1ef88230982302c5954823947a307c18b4811890230ba405c8170fc1201e3c886a90ef2110c40383e91015203e1588782901b1e0c15883b115e5202e3c883bf8ef21aa422183bf100f1e243bdc3b709d616dc2c48bf8877f1de432a87910d52110c1df83e50f050c760d9804d04ce2d641a6831c814302843bd475996c61d623eac7d5100e198c24e89dd0e0e1a62365c41b0d961f82403c7d5093a1aa4602841b0cc6131c55f841b083a12945bd47d58cc61e44382874302ba201c1f487d48bd71274272c84b0bd613923eac7430f221c140ae86630faa201e43383b714dd1f561f286810f22127442585eb0fa9201615882ad100d200615884208fff195403b8778837700cc0dd473789f61cda272c0df09c9074609781d105211f5607084e597522b2c272414389a6050a195c0e10656189a250c47d09411f0605d81dc8f6b13ec62d476b86aa317c3b547b398b613f436143db89f220ea0ddc6f1011a02640dd43c5878a0992076c3db15fa03b2050c3b101410efe1df83b1094a0282393c987115606344ba46978d2e07fc39347ad95762c423d1c6f3087e21223a9c47d104d1c9e0fd87268dc311f4370475188fe11f4348474988e621c22b9c5730b4d1bae0fb8c108bfb0d542fe404b8dd6012a0d5c4c90355107e2e285a90aee164c20f84b108120e1c426466586b20d54332474790da258a39ac0f712d51cae2d9829d082d1c86236846f08260c5a365c4a50d190e2e27d886081931324521409d8716292c17380c880e3288451682e711a901be20a8011013a01bc038449591921b2c50740958862025204fc0990136125204ec48f0022119404e809e8de32f5c0ea46eb8dd6212415582af10651bae15682af1045180e41586028daf11f423d88328d970b54508468d8992301a342c4fb09fa1f5204fc41300e2027c24a4315862a11c233cc4fd0fb9198e23f847d08f61caa327c7c109cd187e2918be68bcb123c36a8a80867b1d1400c833c8bbb1794116451b89ba030a16ec9c7145d08c62ee823105ba146a28fc51f0c3e0e2a310c9a3134e0b544d6461f81f2187a0ccc8ad116106560ca81991349187e4b182d512c918762068bfe8c3722840c588a28c2f0064161461186b20d5436f4605954e0a42301c80106ae20322f6c3ef057917960ce818d0bd9100e20185e48a3f1d1c28f88bf117917fe01e82c08bcb29dc2f288fc8bb326c4236407188da11bc03880108acb2bd45a182908abf157c5f088e3032229022afca510aca28e2199c2bd01e10b9617283328a3f0b9c16a89d08a3708c45e34519817e2c52167c5d90a3103c607882cf0c0a23ea201c40311f60b5c47c440385be100a28cc8ff14fe0b6c53c42cf8a320b3c47b43f98156147a18cc4310812146a136c8d7172a235210dc4e70b5e16c42c7855e83c301bc03581da8287083c1fc406780ce1cd458e81e1028506be1368942826f086c0d78269026e0c622fcc5ff0c0617e41d883b70f5a0f943da45f98c0617fc1d888510c2217fc1db860307ca134c24e84e70b5e15142fc86788c2317fc1d8860307da2142301c6030bfe0ec43d785ff076e180c1d2849d07ca13e43d8847514761f8415384d10bea1eca301c49d09f211cc40c45ff8c0617fc3cb861118961eb2308c6030bfe1aec3dd870709020fac3d145ff8c22180c24e84d309ca16bc2a285ff0f2d18463018797093a134c27285af0a8a180c3a483ed108e1bc42b5c1610ad5183e263847316e518360ed8bfd03b9181e337895e8c07127427c8b5e8c0330b434e815f0e2917fe5c086848bfb0d6441345f997021e5a11dc4bd047502961d480a48837128c2fc406988f6106a032c06500d1041603281048bf7133457c4241849209022afc4c90abd1486240852088bf11dc22f45f989fe2aaa284c4cd0a1116fe27e85be8227315c08945f789ba0dcc1dd87448beb13741b980c3165d17ce3a983a90ea117c610782ee8bdf134c26887b88bdb256c5ee89d88bd7) (q (ReplayFast.packedGroup 6 0x267c27789b28a53196c32544df9452288c16a88d68953036c33d445988f613245ae444780960282220c0e100d90f1610a83c48857173c382874302ba1e4212fc0cb148d076612f81d887af13742fb83bb0a150f3e1e48b96877f10343c643758f2e127455441298066031409480e4862b05e44fd430d861a11ec3c8430d88f617aa0c7cbd1031d0b2604281d8852b2814220402b88f605843e184af115d009634985cf062a0dd410283fd061a0efc229845b0846059c12a8a3f0a420a242a885530a8a16c427384a9004a23c407f82250f21009616682ff124628fc5338a6b14d200a401282c9052a25142b085ab00550efe1fe8375040a0954536430d87fa0c541ba84eb0b72155c18682890a410c361fe816706190ee61f383a187d200021bac49d06290d361dc867e861b08141864315840a059c34b80cb061b095451f40238832008a0e6cb65039904062948100861303343a242dd8c6a036c35041fb8aae14cc14486eb024d01b62658446809b2c8c0d98b59009a0c54133834d074201b204fc1b316b201341a6809f074211620dbcb23036613042ec41b589920efa0c7c3750f1d056e00485cc822f045c16e412b8256056c46982d711a9056e16d82df145904ae51288cf05e2289a08bc11705c20b644694117944a0bcc4674115809608fa065c5cf03f5012e39f821500960f5c06584df081a1312065c55b00962e8c1ef83e10482114c21b816701d20004338897f110604540fd404b84e61cfc0658291167606d42ad820701760fa429183ef16a607dc1f682410256273c0db821502ce198c0f4804b022e137c20684c507160da45328b19090e056c21785a282b70904139828f085608dc1868309074a0a9c4b58a9b0f45045e0b38273052202ec10a8241079e114c0c7870e819709cc39f855b0ad608540e1811701a6001c00c815b09c2032a2b5c50d052107ee3818bbf0e81069e0fd815d034e2c2c47443fd87fa1b240fd87248ad31dbc2dd87c687eb10041fa44bd897a130c078823307450b7616e88d68abb1ffc38e452b8d6e2dd437c45218c021a743b1815d0e4914561cf839d06f22b0a253c3c300c2017c04b800701ed125e3998c130ef90bb601e80370c190b4e25382d305da233a22fc47b0ae50ca62058473154a117c2bf85810b1615a44e984970651025624480948a0f133454345038b662d02272caa10fa6139447a88b689cb1f4c44f44d1941624cc50382b3141106b60d681da894f287417088cc815702ac28a44759026201440141d7829e29f40eb4443800e185a220c5990f820182121c2430729107e330855d0ed9103e4948a8287fb07fc0fe8694824304844f043cf8da2272c13143cb8cca197a06ac21901a90efe26584cd0ef90ee621f863e875b2a6c25883b880970eb41e5804b057a180c1ae8a8a822b132423d85a70b16045439c8069187a2f2a0ccc62103310ea61ae89b2822b11ec2648115083e28d415888368637089c5484241842a09cc12042a385460c6a1c1c3eb05820e521c0c2af06850dd62188792869f085459140a3895612b40078383087a028a1a1c3590b910c9e41e82b110a509be0aa86f0822b13242d48593022a1e4c264826e850b0aec13d428387b211c42458a6484eb2c942ad856e84e3043c13440a188760282137c5a7175a1a32127cab9051d0736110800282870fbc0d740a1835e0fbc050814303d102860d783ed039a06bc1f480a08443006c5a5421b8f0e09d20e6c1e902b2166a050c5f309a602820ddc16703d101d60ac8074835f10ec0d783eb037611ec42341bb837606bc3c1878908f60f841d487b50f0906ee1f381ae810706cc5918c1f010609d20d7c43b077e00040a1c15914a5042e21d84810002056436540018216000441a410b8002042c23e849d08ea036c340410b80021e4206cc1bb0c1902de15883868003000423d87d10ef101d65918ad90721000600080d9042a1274022810b093a120423a821b01ae0a9c1ef807510562c9405b407587be277439b807482171204263821b055a1dbc08587e1094e13443ca83df0b0618743c283f1079e1e5a085c4fb07be1e12022c49d008a12742408707021503660a180d882b710341ba414389021c1c24e821b08ea0a9c06b814307be15bc05bc0b718b5050e240849d0217086c15886f481b31274240875f008a13f4263821b0a02316c32a82a70a660e941ef8b2f0f0a035c56e40b7874a2cba03ac21b18b60e0423a404589022032000c0d9008a000422181e90bf2042c26984e70b5e16e42a285570ad6050c0ad89f5072202dc0fb8b0700ea0a0a0adc4430e2e13942204143898e2ca43ac410b98021d3a06cc045000207a43ce84d308861d845ab856a808b1204000844304360ac436587070902110c2fc81cd180a20ac3c140018876000435784d30c6617e426384e70b5e1514022869f13ba189c34886db10562d8c360404580021abc0f486c50bf21d4434f8143105606bc360400188760364240810b081e056c0b2821b08ea0ac41548221049e1af4269881909ce13ec27e85ad0a9e011400086f507be0f9437b424f8c6a18bc1ef881909f618da085c1e901b217e435681e90c6212044ee88190a061a3c27e86c710561afa06cc1e90902138c34d824f103101d61358b588003134c27385b90aae16dc2c485b50a2216bc2a2852d01b2) (ReplayFast.packedGroup 6 0x5240bc86491766195a026c01715de061408340498026009c117812f01d201ec56b84f500922adc26c85e901d601341458b8702960e4408383670b32170c181816f0e8a04ec150839c809b136456b804c8293014433e865102c224e429b81a303ee05220cac5db0e8e01f4090407b95ae13d402480e9156e13640b3807b0516041c2cc85c3060624740ca80eb018106560b381518922054209dc91d066a065433480c18bb628cc3a382b3024101ee56b80e918ae01ec1328263028a15ac060829080f72b5c26c807a825f2b5c00980e9004e08bc26c812f0276013662b804d0bd20d9c3a284c306f209945f585e08277004c1178ab7004e13d4074812f15ae012426c828b0276052e577816f0e8a0e741bc81df02962d040b5802f060e0d1c20088e0827706f408383910b32170c181848f034226040c584d1132d04be56b84f500922adc0b3812f0516041c2cc85c3060624740b3813b02a325f44bd8977056625e209dc71102f2256a097cad709b201ec13280eb828a2a741ce40c18a46079c49084e480f7130c10e8744809306240a881f304c5009e00980d7004e2cbc3394027802619cc56b84d9045e2adc17c82ff002603ac166837307d60aec5f88745073e0cbc060814502a604bc09d80ff004e084c4634027804e035c2ee806511a2233c02482c7053201ec2b081d111d501ee02482c7053201ec2b0889503a30504282413b804e157c10986450276063444e890d122601ec48a413b94ba296452d807b128104be06b850281d72bbc0758672825b0df400c80070705023e134808f04cd04761be883081fb030c07440f9931a263c1718988802703e4130822707de004a075c3730e89004e26c80fd0a1603f400984d90c160fb415e84f515ae0474145812d07d204bc0b3823f07c60cf40758bbb17621812097c60b023a03f427a83ed15ae0a540978c6f09c904be14581d9168e0772096c11d0026182c1f682bd02c2204c1f4835d05a22eec5d88295047e2a9a08ec0130c161364278829107d207dc08e83e3025d0476096860b07da11dc1f4860b023904b630583ed01fa11dc5a384e481d70d7427289f3025a03aa097c81702c2215c09740fd8c160fb415e84f515ae051407e81d108ee0a441f4813b06ba2b9c168811d02c2204a0e8c0c702dd04ee56b814501fa136400980c701ee2c04216412f899a10bc0b088130bfa2ce208ec11d089a0af423a89ec823b0af44718a4900ae11d207ec4d90c160fb415e8ad7097e146c3a283e9025e2bbc1ae859905a2204c0b0850281d7113407e87fd0ff5031e066829a8027182c26c83e9018e004c272851500c1004e26c840d00262b5c09d83090989004e009840d09b2182c56b829507c617a427281451046047404080eb062e122c1fc81d107b103ae2068b190cb211c42458aa303a1031e30584d909e20fb420683e906ba0af42178ad701ae2ec40638b4718de03ac00485650a360de4103828303ba07dc1628b19090e0b44409832102c224e454442c5881a119c216420789b22b5c20680c70c160fb407580090a3615945a38bb107d204ec4638ae50a2a081a113c0f904c20fbc4378ad709b213c41f6842f08f6058416287ab0f42037c1588587096a089a162c3ed109e037c10783e9044e0ac4414859b0e6109861f782c5045e0fb43bf878b0eea09841d5836884c30ac426c84f107da0b142d4842f0692167c1a185ad04c20da61f4878884c3098425043438b860c0c1f487f706ae1e22162c60b058a204c02b83ef09b213c4305881307da1dcc15e877d06aa0ebc155890712461fda162c3ef06860fa430583ed057a0d743b4876b058a18ac545434389b213c430583ef07da0af43b3836900ae0ebc157890712460fa41a1878886d30fb43b842c58c160c7c15683ed06ba0af454540f981f2108c117c4d9058904ee1be8ad701ee143409d40ef841e13542a78509045e0da4077839e83b30a2c0ec812e8343263448e898b00fa262207ccab707da10bc2d581a101f20f8c42d884b07d22dd4433433d98d20cf20d0cad70f7e0fa456b87b7081220542ca85770f5e037c1d58385096a1cc207cc179041e13542048161102a16342cb854f0a76153411781a101f22fea1b3c017000e2b341b345ad89ea0a2c2af8aef168e05bc272414983ba00bc0a445ab8b560fbc21185a909b213c456b87570ef205e41f4878906ae29741ae82f907da295c40787908b570fa43c483ab187516a656b81f314fa0a422d1caef168d16764bb897d05c625ea2c3c2b118e202da292c52510ed065e1ef8674820f041c30d8197032225b207ec58701fa00322cdc3ab1041030e1b980c28a0727cc46180ff12b102c603880b111a502ce1f58503165d02c61758a1e815f02bc05980b1112502be46980af127512ce2e18bb1165d06ae28081ab0a9a12ca036c0df00d9162e1588a548b03135c351457f893a139a0aec15d0b7d137e00780e7102511361da83af10850b7616e80dd01be18b2169c2d309bd09765878b7e81a3034412e41d7828e075a189c48b06250dee1bd839e886310c4226406f881a01ba2b9c3bb0be9071e158806c838b07140e38c3e8ab7036c09144b786d612dc40e447787a60a4204fc22902b207ea026c04d013d118e23b84628aa711ec3a9433780860cda113c47b087e058411384208a83150425580e68a67))))) (q (q (q (ReplayFast.packedGroup 6 0x2de4374404d809a010c56b804907d60b744d480530c161b641f3844c80a72b5c021804907d60b7402689a900a60eac1f0807b07ce0dac19586b480a70fac045404d89ea010c56b84d909e20fac16e842f054e0134029805507c2018c045c6ef0d621bb45bf8083847a1522031c06300f71acc10782ef07560f9c37b4063828a0dac1fd832b0d6e1aac506891f011e1a2c0d986ba80ab133431786350c7618f410784d508120f8431b84fb096d014e26c84f10b862b5c02484e4809b136427885c315ae01242728ad700861364278804907d6182c07582dd0bd20b0c01b86d90b86013444f8a3305be2592026cad70086136402483eb0c16110c07b80a701521d1425f85e9058600240c08bf50926121c16e8c2912b20de426180050db20a9c31a863b0c6e12441fd8b9d00aa020c3ec404989b203f2021c4d915ae03f40248043076a1b64370860b075613642788ad7009a018c1ab86af0db60f7c029406395ae1364278804900860ed436c860b07561bd426c83b50db2013437084cd165e0be45f8887f0a8d01361da86d905ba036c07f8373165e18ec319863d054e0bfc17c835702a6168447584251215010e02483f70086182c36c835d06b228b2021c04909b22b5c02180fd0099014e13f86dc809b1b841ab86330d5e036c44081a88087136456b80fd009a010c16e82bd039626a2026cad709b213c4024805301fa0fdc266842f05f21b841b18b2f030e0b744c78881135e01342128b6a80a7133444886e113bd010e07e8042809b18f441f86b88093013456b805310861edc36f863901b62dfc56784cd07be0122029c3e50de9013637384d909e210bc56b86e101be01340e386b6809b190431385490a96164c2bb8705180612c405b4027801e009c1f486fe809313a437b40278026003c01383ef07da01241d586f480932b5c305804d01be012435c87010dc6083c1588b6c80932b5c1f180df00920c64295404980921aba026c3ed0de9009e007802707de1b641da83f709b213c41f682bd03961b6c1a9835d0fed009e007801307de009c06f837f0db20ed456b86af041e072c5b6404996ea1b72013c0df06fe1b641da83f709b22b5c18f83530bd2009c15f83a8804f1b6418f83f706ba1fba009c6a9001f2b5c009802709ae13c4227800f009201341e9891b177601845d8805f140a12cc09f80970012001c07b862500a61e243b4806305220774262821f04b603440df8a330c85018e1bc80d30ede28cc1c0864c80a713c42598bb117760f9c14a86730aba2472026c05307ca19cc0318057009a014c1f288b3075e1e0a031c4d709e2113c3b7405589ae13c42278ad7018e03dc2e580970152149c20240538f12013402484c915ae135c278844f00a612fc20683bf17da1d143cb83f1025a13e43b48b9280a71e240268ad709ae13c4227876f00ae0ed408e8359122a302407b84e4809b2b5c26b80fc80932b5c26b80fd15ae135c278844f0092204c02b8053009a22ca029c3b5075e1e241f2877c8093204c1e9891b00c22ec402f8a05096604fc04c80090cde1df42ce8181075e03e40c58996801f009c26b84f1089e004c56b800f1026013402483d3123601845d8805f140a04fc04c80090b3a060407c818b132e264c17189948093135c0248613009203a42724049809a135c2788ad7009203a402983e715ae135c278804d0092113c074881300aa172c5778443018e06642138ab3020d01564098bf706fa03dc604812a80a7113c40982bd00a60d742fe80571161014e26b844f00a6172c1f9811d03322bbc1b08427017e041a029c40516b603dc1be8bf28093135c278844f15ae17a406183eb06e62b5c0a28b2f070602cc2d980370aca0122026c4d709e2113c56b80d7008619ba024c5dd0d01003e56b802709ae13c42278013009219cc0098ad7004e135c278844f009203a40b0800f140a2562007c013004e2b5c26b84f1089e003c02480e910f6039a024c0c300870dcc1f58b2f16261d12007c4d709e2113c2178057001e2b52013c22f15ae1364013804301860dcc55b84d915ae2cbc17f81530e8a2bbc1ad89588087009c1178ab700262b5c074812f028a010c2cc85c3060601241178ab700860c0c2e1859915ae04bc0a2801301d2009c217807a8093030448e404389ea2b5c26c812f004e004c07480cf028a0124117804d0516010c4a8808b00e61c9c4ad805500a604ec12c895680ab0154575854b0a62018c093868280c708440bc8ba50f7d010e56b80e909b2033c021895b00a601563ef817917661e6a029c74d0eb5010e56b80e909b2033c0a281b50086256c3ca805302f21d52029c4fd0f2a05e4324822d031a117a021cad709b2033c55b8aeb008613f4073404d852201340b74043828a03a402188a3045a19f40bc865680870514074854b0aee1524288891d00c610bc166805512b606340c8804306a20be402981790cae176c212849e80a7051433e87b90bb606743a3849f02ea2bbc1a0813101ed010e4ad805500a6010c18382a7029219f442287b90bb604841c3817502e204120a4c05500a6010c0bb817902e6195c3d485db02420e1c082c33906da04144ab412f802603a409784e4827722940c6896e825f004c0748027045e2adc21784d915ae16642e18303123a03ac03d80c182ce03040a8407b923a06f40eb81a1032a) (ReplayFast.packedGroup 6 0xf7c000883910ba00f412a8a0f143210644f44019805a00740028019003e0dcc1f583ed071a2cfc00089e30062095450b841f14320bd4464401d803e115c1f583e5003e000c21a835d003a1b541f6848f153e0004301401d800a000c2708bb50e5600145da800309c20dcc1f682e5009a002c01b4019803213841b9838f073d00660f0800509c20dcc079802300760a74160801d02aa022400c402387da000c270837300460fac017c02f01b1008e00283ed005a03cc00184e1007e2b1c072803307d60f7c1518a0f119227a450c8935142612540cd8022807f03cc270823702de0f7c1e2402d803e116a00cc01901c9007e00f83bd000a000c270837307d60fb41ef839315be13c45da829d006e1044305802d05da0e0a01bc4170f5a00be004826e805b13842138625016a05bc1e2401f877a001400184e107da0fac59783df15be13c45da815b13f2036436784270c4a2bfc1e2400587d6001410c8217042a000c017801f077609ec1f6802d01c900be1f580050432085c10a8003077a00b45e18b2e803f0fac1f68217042a000c1ef8513006e05ac01683a5003e0f94017403787ca0004017400d965e000c0fa40058432085c01b800500d6007415c82b707ca003442f822103d200be1ae845b0c060ad4517400d80a600dc10b8219000a01ac00e83e5056e2eec15c800304aa0d7422d82cf005e003201ec81310ca314c4194005806e085c10c8005003a000c10a82210c19001610b80370009007e106801e806f085c10a800305d900be49e842902fe08ea016c3ed05da2cbc56480d8801b10d422885e4800b05ac0f04003800a000c10c8bc1001900161f5800300a60034001803b0072130401983df03ba00b4005800506e600bc1dd857b08d613841cf830701ea07b2017c003042a003401d803901c60f7c00083e5005a018c1ae838f05a1007e24e800118b613ac0ac850f16510036001801f07da0fac1f2805307be00dc01e802f165e09ec1d28159042a00fc031849d001900fe1ae80f10b7a0b9201bc0030982007c00583eb07be014c10a83ed07ca000401f807f0ada00dc13d8063009211ac1af809c80930a041a284bc808311b45a78470807f007c1f5800307da00041ef8053035a0774020827b07a600fa020c005042a13841b982bb00620e340318591073e03d411982cb0805007e1f68003042e086400f81e1003a010402984c1038211ac01383eb07ca085400083df0092018a029c4e106e60ef445d8ade8093014c02688df022e04ac277804880a70c0405c404d97761f0402e404980021a145a284870dae180c15a8b6a8083000c10b8219003e078400e802707d60854270837307be090c1f683bd0002018c020805f00920e8c11c8233051d012612a84948083085400080630432085c0f0801d09820e6402f82a506960fd428f4027856e09ea006c00d00c5007e001821702d5003627585af0a8a15a2001c003004e18741de83bb003d000e00183e5176a104c20a861d07da2cbc1f5804101e62d040f08001003a0aec1ae8baf051a10d400640418c4a2ed2013c003176a10540268b2f1682000c0268b2f06e60fb427081e10092009c15d8040809b0eec42f83e5176a105430e804902b205ac502803d07d60f7c21a84570096101c2b7835d05ca204c190868c8093217c1f2861d07d6115c21a804783d2180c1ae8a2e80070e3c001401f88ae0132006c603145d000e02a84e1176a105420980530092000c30e8373037a07340c181e10082007c01d802d0066038c1f581ad03b603b4232846900f62b7c562808b15fe0194038800d11a60634500400d801a27f4498807d13fd0036023818d11262364460800d11960794099833a80e3275c4f5892f118627bc4f289f10266078c19b406580ca01c44eb89eb13e6230c4f789e513da27dc4f8813303c60bac19f809280e302bc115808f00e20c1c36c407180e20bc4058408f918a236446888c11196050419f817c81170dcc270839e80f7000412a89fb141e27a44648a13126a063419286e480930dcc5c3804101c6012202ac85f00a613845da8413000618741b98055039a2ec422b81e1008200ec07183eb07be08c40f4806390121db43e289c90cc1015630e8373039a078402082bb005a114c1854053976a03cc1c7862480070dcc0e18b2b03660314094800303b5013612a8435143101265c38397000609e40724043816a0eec00c83c305f6009c12a8a19093a19c44af402789c20df407983a30032009c1ea80d4804f009c270837d01e60e8c05a82fb05fa0f0c1d2801901aa04e410c8017023209cc59d804b048e07bc0dc827512d6127435387a30e9226fc1a64027877602d200cc0f309c2142c5c280f3003213842e0850a8027053c53e81d4801f003c009802715ae0134317820f0c76010c02483eb0c6a0b7423d83e700aa18e2026c04315ae0fac16e804d00a6018c3588b7f0a860fac56b86b1041e1bb437784090bc6177c18f84d909e20f8437484fb0a1203bc0bd8455059a0dbc0b2831a80c7010c56b83e100c61adc37c8b7507ce1bf2031c04307c22b5c02483eb05ba11ec1f38063041e015437f40638d6613ec1b586b507562a4a02ac3ab11022af2029c04d00862b5c1f582dd0c161b6402983af055e1adc12e83e10df1014e0218ad707d60b7426686b10dda2dfc23d854d07c2)) (q (ReplayFast.packedGroup 6 0x68c0db828b0042298a008c4e3003e00a42298003002600cc126886f08721efa001c045003e00040018be900960f8c0d98011181e13b405583ef0e41000e025801c800300a403f805d00ce0114014801b000616bc2a28063000205640274063808a0174001849d003e00a427180e90cde114c4d0806304aa0e94025807080c700a433780e9136e0f9c420405d80ba0fac3ea405d8066112400f805b0b5e151401487910cde10ac114401f8052029c031805d00ea083400d85af0a8a01e400f8b29044605641d0407987ba018a03ac3e700c70174106801b0b5e1514019807500c6001401483ef08f101c6014867900e101d6014874318a21e42033c0290f21018e02e82150052006c2d7867900c6131c2ac83ed06190176022840d16922ffc042404f8cde08a2022c5f9003616bc014860f10e500ce0148704805f0f7c01c402980520fb40d780b9005310ec23d8045005206bc05087a709a60f8c104803880531274014804f005e024c0338029003616e42ab85af093a028423d87cd00f2085449b803300ea106a017c029014200bc1ed80a1102e0172017c01b0b5e163c24e8c03094a12ac01740938052127402780a103d2028424e801b0b5e163c049815911de20ea049c0670052006c2d7849d0142111c3e684470b1e029405b87d902b20ee203cc029093a028402787ea80cf13f403c402f803616bc158881106e900a601480a1104900a605f80a9017e0304017821504ae006c2d782350afa163c24e8033037a024c30c885108162d34188846300520aa40d2806704d20dc46274093817e0304017801b0b5e163c24e88ef10a100be10a803317d211ec00d85af0afa163c24e84471656024c1f18103005e056401c830f07a21072060c47b003616bc26385d30ab102fe050810a81772eec0ee860d0176082a05cc005006502860a1801b0b5e0f8422c8038806700740dd80ad003a028423d8032816f120440040b5855601f2059c7cf16c21e02058c0b10bf630fa058c157024e14bc2988acf0aaa08a40e28288805f043c0d9802f147a11bc164840d09d9022627c8088815f22ec26240ad87c200e2054c3e30071029e053807f80fe1efa053c3ed0f221efc2eb884a813b136c279409b81e201f2049c01113e9023e23d86d2811b0d5403e408b855e01f2044c47300a50216186801e8107057c0fc407f893a01fc11584d3035e139c2d7854517021a0203fc22b035e1e4203ec6d909be1dba008c081010a0d3c10a80ad1656307c0878010804f009c2068c1e80f71a245f1871480f311ec02e4071861a316a037c6110db101ae254878880cb059c12f405d898e0172031c00102b215142638559165216ec3e4405d95e2006a02dc01b0c9d00ce019801a80ab11fc0ae4047902a2e0c0234053957a12d440d401f803616bc263855909f600e200dc05307ca014c002801f0035014e24e84eb07621e0c425857f0946039c37a401b90ce006c39e404d957605b40b4839480932c0c39481ff0d31011e073816118c5004e0a3801280870f241e781f107b101060b0858a807f2f8c21f847b02c22b842a840398072216a01ec9ab0077037c2b840398f0a1bec07384ab095e1cb201bc7770ca601dc38d40338b5e131c5ae40319086037c3c4402f80de28f2016c3c1001d009e0d9821a80470f0c007401f893a0edc275401d89c6009200dc01b037a10aa00dc49d09061b2a00cc4cd13bd0036006816a8017006c1f5800500160fb42c183e507760dcc28d83df15862c6c2fb83d70c160514577800104a20164343400b87be001400e801f0032028400d83eb071621dc15386d7001500661f683df004e006c15b83bb07d600141b980190366208c26084b904d205141cf40198036009c00e82bb056e0fac01180190001008e3c7867f10b21f6c0118946804f007443a80050bde12ec24e83eb1015007e1f28005003e009c1f681ae804f007c00e801b054e21dc2928799095e13ec00d82a7004e020c112402781b60fb40cb401f803a006c5a282bb056e0eec1f58005003e1e3c36b87f30f7a083c54287db00462cf455e826b09f6044c42c402381b60fb433f401f803e009c01185ef0f62218c107843305d2036c1f68676804717bc1298022804f20bc3cf828701b60fb4333402388fa0edc267401f8f12063c3bd8772803b0eec002800f18e5006e13d801b07da169200dc005004631cc002857307d609ec1f6801f0baa076c0c4802307760f7c1cb801d05020c5c2bd801b073900762ea8001003a01ec05f85168047007c002857304f60eec007820308a6145c185401f87da0fac13d8005077607742b6808d012e14d446e801f001e094446e401f98e6094a00ec24d10ee01e437283150f49006e04d805a801b006c20a800c803305ac0a6800d83620102005c437019221d2002c00b00060014006801909c20dcc1d9401984f60fb401c8bb50d9e0eec1b9853f16f900361b984e100060014005800d04421eb2006c373000a2cfc00583eb0bfe002c1f685a50019002e1f68019003a0eec1f58005000613841b983e507be0e4c5da802f026e007c20b800b06f60e6c09e8ac31569007e1dd837316fa160c09e8ac7060d00761f58005000613841b9802704f62ed41f682bb008607841918036803300b400c801f07ca0fac15a8046803300b400f8b4507ca000c00c83ed07d6) (ReplayFast.packedGroup 6 0x2ab400d800501d225cc5028038808f001400d80250cde012c2558046809b0014337404b800a006c01280e70cdd0116096801b004a0014230401580022e3c1ae83310002302400a8293049e258455880bd06ca0d7430f80bb0626115200ac01b000a03a433980148073015c454403786ae319a00dc01b07de001415e83e9003600dc1f7835d013500de01b801b052900de147829303d62b8c00d83ef0526146400280b2805b00b4000403581fe1852010c47b0116028c01040258002003c1e080230f1203e43548001001e008c02b8025000a0e943c88783011611ec019c07d1666159a012c00100460092013c05701e2245a012c0d301e21a9200fc05701e222d200dc0230001000e00d88f90036000c53c401380720992006c0df00760402005c001085e13dc0784003820e29d2000c00500060004005804a8003000406a80a116c10006000800d004e007c00980d50065004e00080df0025000600683e9004e03545b087d90002029c1d58052801b002c006806300aa012a00fc0df003d0086079808b01a60eb200ec26d11a6044c467401b8036041408b88fa8037046c47f4015825e266a005c0450016000c0318541017d002e0508005802a002c15a800b002a0014128845b143100460688a8c801700441dd800506e6146c00a800b07d6029405c80bf08a610dc2048015017e132405b8167083a222c55f4011877600bc1b98b2f00160fac00a800500b60f5c26e85f70b0605140b680c7019a0cbc2068251016e00445aa8a450622007200bc0f9011a209a00ac3bd001e00141258ade800b00141b983ed005e0fac00a83bd001e2b7c46d842f002e132427d86630b8a1404298855700421484067826b00360a22010c4fb09c21a3420380ae803712440fe807b1392156c14b81031609005e00a83bd001e00141b984e1009a00bc27d83eb040a198c1fe89e7110a31242904015800a0094010801700120dcc00283eb07da02442708abb02aa029405f802f167603bc00d801480430fac00280a5168a0fb427083730042056401a816d009a05a413d83a507da001401784fb07d60f942e281290b1204ac033806a80430fac00280a507da2d1405f802f09f6008408185c5002a14c4092812301b600da010c3eb000a02945a280bf07da00840488b9f0e262cbc1d2827b000a00bc27d83eb07ca17142c4806500ba0214033c0c507fd019600a83ed005e13ec2d38acf07d60f94038806700c901c603f812b166d019603289ec802b0fb400283eb002900861f58005014a0fb405f8075002b0054010807080eb001400dc0b70035019e27d85c50a62058c03b8789024e035c032832d050a0312010c07502c600bc27d806680370fac00280a507da02fc01784fb0042006c04280678a0e048406b8064804302945a280bf09f60204010821504ca1cfc134826b034a073c03c402180ce036c0108ad1166d02060528109125616fc01b4065854e09ec0684033823a16fa014c0b500650076042801d00fe069c014404f856210c2022c04f0089016e21b845304a20192027c3e9004e04541288167016e27a2022c027004900ce0798c26804f0fa405483ef008a13ec0138011009e0c4405f84fb009e132407d8244804f00cc05f83ef009e120404981b31656099c106826b004e030c001805b02b2305c0c9403387de024c0868039006606cc20680eb183e11c40408377044227d2019c03902060fbc05f801107da013c01980ab0231024e0548095002202fc1f7804f090202e42048045012604c421b80c10b3e163c4e980fb87da02aa060c1b30182126c250848703ee0b2407d40958172011405f8095000615d41f6853d006504c61ab804480432b74093802100ee00a2097c8a902222672096c3e507d200b4050412b80fe036c03a4129923a141c01b4121899206aa08ec0bf02c2000a08dc10f14fd04661b5832880fb0bdc03e411785b201f2089c2d700f9044616a807c821f0b6c03e410b85ce01f2083c2f300f90416170807c80af015c03e40ff888a01f207ec3af00f903e61ac807c81eb0bc403e40f3874e01f2078c44b00f903be1e6811a8073044401c40278b8e009a076c47b18ed03ae2e383ce81cb136420740e38992117a06cc47b0c11035623d80be81a710f403e40d1855a01f2067c29f0a41032e50884ef144d0326169807c818b0d4c03e40c39736000a060c21d04e101e614f807881670ccc03e4001800202ca05fc00110e90196000806480d700040354037800200da05cc00110ed02de00080ca8157000419340a780023072052c00109090286000867081270004314408580021cba03fc0010eed01e600087e880eb000433540718002191a033c0010eb9018e000870e80bb000439d405b80021fe2027c0011079012e00087e2808b000443540338002214a014c0010f9500860008722803f00043e7401d80021b9200dc0010e350056000865280270004379401180021e5c008887901ce21d2008c0010e150036000874a80071e64000c003005219e4000801f0066131c224805b0b5e0fbc473855880070034001820502ce00041f781e88007007c001801109c6114c006803302ce09444ed4011829e06140f98014801b01140d98001023e007c01984e3086e114c1f1805b0b6a14e4008831d00262e84164800c802705640d981bd08ba07dc10081d3033e))) (q (q (ReplayFast.packedGroup 6 0x1e241d5826502061e5c1f787910ac61de200dc0050ce60052007c0190ebe13f45d387908017001400a80230f12006c00882dd01ba0eac00781ff001603e402e8a3112d1006e00280230f121e0c0218019075607fc00583ef06ae1de200ac015009e017402d40158036010c02780270032015c07880151762235a013c3a500b500560ff80f1002a0f4c4cc401d8da600ec00e401b8036008c002801903fe15041448551109600ec012c3ab10cd006e00c85410051005e02984ad095e2dba005c27d07fd000601680008013009c000400783fa07fc344400381d206d4001803910fa312400383e71651001e14485510a5a049c0398545039208a40ac83e7102e27d43e4400381d22572000c0550002006c0318003009a00f403b800b1431000e0008007000a01dc02b88c88003018c02e802f000e000c50a8001000f006c00383ed0012018c033830515d22abc5d88a1507de005c4cd899100e201940234009801200f4036400780c601740318025026a001c303801b004a0d4405e8365000e0d74189805100c60e9426480d308f600c4421871913bd00c60458032804b285400280e901f200c44af401780620d7400b8a1501be00da00dc06700c6017422a400980c6016402e80670012000450a400980c60164004805d004a001460480f70886006a02cc00900d6018a00dc01b00c500762c28b2c802f0d7462f8a148013018c02e805500b21e2400486b5041e005c37e400980aa016400e806f07a60184502805f1762026400483ed030200c44c2406f80de00741f780630fae147404d4017800a005a037c055005e0072032c35d00dd0166031805d003a015407c8a15005f0fbc1ae401d800a0192003c063009a2eec5d8806100be2abc0178097000e28545d5805907d60072032c06500e901de07482dd12bd01d602a806315ee00c407c8a15155e26e2023c6df03fe011a038c0b5018a210a037c0f91429007607c83ca800310bc00e80f5021e0002007c00f0a5100060658000803b0074000406d813a0002035c4a70001019e5f2800080cb24a4000406389ea000202ec3c30001016e2788000809f1364000404d878e0002025c00f0cb9012600787ec808f003c3f24045801e1f9a021c00f0ec900f622780008073003c102402d89de0002014c00f0fe9009e007824a80472984000401b80020e94064842f09de032c1368111141d006600c801a8043003c0b3842b00920814444401f801e059c2158049040a290200cc0190046190200cc00f0002006400f85810e121aa407086cd099a1c14434847b0042173c0ac86e703f62de4056401f801e1aa4070801f0dfe1b3407980270dce02b427d8b71016215e434c854d013d009e07980b5018a0e2456983fe8047007c37f83ef01521b9c011847d0051008e00083ef0dce02a400c85810e12013c3824019801e0e9400f86ff06fe1b3435480190076008c2a88498804700041d2801f0dfe0dfc354806d003200341e1810a803f007c37387050d520fa401140258782000200fc705003e1aa2011c6410036008624082b10881007e00286f507ce02b437f84fb011d006e00286f4803300f437a40179086022c4218789006203f45b640158002015c00f88a909de22ca008c84b001e1fb43c1803f0de9003e00080110032005c0028023002a003c24b83ef01d219bc010401580020064011802502c2003e000801901e2005c002802d108603e400a800f09de015c00d8a4d155e239200dc001003203c400b8005005a210c07c80150492003c27785a315de28140138c090e6900460008019002e00140168843002a003c27780250022207c0b0843f004603e41ae8027140a2932008c0010046000400c801b087e005c002802d10860d5c007801509de0d7415e80108037005c02640198002005c002802d0dda0064011801a8033001400c83ef05b9006600080230002005c0028015005a210c376847b004a003c27783a501f2006c06983ef01d2220c00c4017804a005c06f8001095e12b40128bdf001d005e01280df00020054124803908fe11ec00b871f0002003c01283a504ba02b433140178002003c1d2802508e611f423d804304ba02b4016800108f61b8401180168087000400a8249004a003c1d28043015a28dc5b885790a9a0894114820d02b21eec3cd848d1645010e000801504921e7a01cc001001e0e9402980248043000400a800f09de0a5400f401b8002005400784ef000a0d7415e806f0396034c546401786ba005c0008015001e13bc0788027176226d200ac00101ca000455680050072010c00a80210de90056000801b0072011c5568015008a010c00280e9133e023402d804b0c720f9c319405b80022ab402380150072011400d800501d2267c04686db07ce210a025c001004a003c1d2808b16a21b0a023c001008600e4556801b004a003c1d280050482190437a86bd011617c2021c01b007218ec00286ed004a038400d800515ed00e60238001007200045568043002a00940b0804b009a016c07c8b8f000219e4012800f074a014c3ec8553146e02b202dc0011732006c00783a5000a03a4299404d800a212a025c02502c2006c0264043803600940258161009a00940258161008501565c78000808700040028241004a003c1d28293051e09dc215884b0c46080c044804310e5012e00080470073) (ReplayFast.packedGroup 3 0x643c880090026001c01e80210856038c3ca4007802a022c0218013000e0024000842f003e10ac38e80d901ea003a00ac0050f05004e00a8009002600f4021879500d2165c2c785570b3e03b424384890f2e2bb41358b59010e1d7a00ac0050f060ac43bc801509f602b200acba70085004e002801301161e0a009c00508f61e0c0048001085e015c07e8013052a17b44834013800a1e0c074867311020eb2007c0ff006a286c041400b807a00260028009002a037c0084009801200143c1800b001e010a005c4cb0036002c135821504c6004c27d80190086008c0d9871d08fe2bea011c01b001609ac10a80130046)) (q (ReplayFast.packedGroup 2 0x140148009085e0124001808b000e2b0400c4003800a002421780490002001c01e801900820112000c00f00520014003800f0002212c43380df0756005c01d84ff0aa20072000c001001e2122000c005003207fc08f80090002004400380e1001e000c0128968801b03f402b800c801f001c0158018800f) (q (ReplayFast.packedGroup 1 0x3400340038032000c1f78005001200a4024800f011600f40008007009603842a0400f800a00a423d8009085e001c0b084210b2e153463280488007) (ReplayFast.packedGroup 0 0x14005800110de0064003803f0005001600280190022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17169 : (runProg 6 (evenMask 217) (s17169,get4 s17169 0) p17169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h110 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s17169 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,(R (R Z7418 u16 16) u80 80),Z1210,Z1210⟩,(R u110 Z2482 110),Z4374⟩,⟨⟨Z287,Z6155,Z287,Z287⟩,⟨(R Z1605 u127 127),(R Z7768 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u62 Z2789 62),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z6856 u99 99),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,Z1862,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5178 u84 84) u114 114)⟩,⟨⟨(R Z964 u84 84),Z7094,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2151,Z3738,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1296,(R (R Z7464 u16 16) u80 80),Z1296,Z1296⟩,Z2586,(R Z4674 u114 114)⟩,⟨⟨(R u71 Z327 71),Z6734,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1703 65),(R (R u56 Z2904 56) u64 64),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z657,Z6895,Z657,Z657⟩,Z1925,Z3384,(R Z5229 u114 114)⟩,⟨⟨(R Z994 u28 28),(R Z7135 u28 28),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u107 (R Z2240 u99 99) 107),Z3828,Z5459⟩⟩,⟨⟨⟨Z88,(R Z5768 u114 114),Z88,Z88⟩,⟨Z1390,Z7518,Z1390,Z1390⟩,Z2680,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z387,(R (R Z6764 u16 16) u80 80),Z387,Z387⟩,(R Z1761 u114 114),(R u121 Z2962 121),(R Z5104 u84 84)⟩,⟨⟨(R u1 Z814 1),Z6967,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1996 7),Z3531,(R Z5301 u114 114)⟩,⟨⟨Z1079,Z7204,Z1079,Z1079⟩,(R u107 Z2274 107),Z3874,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5837 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1490,Z7639,Z1490,Z1490⟩,Z2741,Z5000⟩,⟨⟨Z459,Z6801,Z459,Z459⟩,Z1828,(R u121 (R u107 Z3060 107) 121),(R (R Z5142 u84 84) u114 114)⟩,⟨⟨Z879,(R (R Z7073 u16 16) u80 80),Z879,Z879⟩,(R Z2079 u120 120),Z3644,(R Z5341 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7302 u16 16) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 (R u110 Z2382 110) 126),(R Z4150 u84 84),(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5685,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z7437 u16 16) u80 80) u99 99),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u57 Z2509 57),Z4474⟩,⟨⟨Z293,Z6359,Z293,Z293⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7801 u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u56 Z2826 56),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z609,Z6861,Z609,Z609⟩,(R Z1867 u99 99),Z3323,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z969,Z7099,Z969,Z969⟩,(R Z2162 u46 46),Z3762,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z7472 u16 16) u80 80) u99 99),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2660 u99 99),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z6738 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1718,(R u57 Z2941 57),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z683,Z6912,Z683,Z683⟩,(R Z1945 u46 46),Z3433,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1044,Z7148,Z1044,Z1044⟩,Z2254,Z3840,(R Z5467 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5777 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1427,Z7542,Z1427,Z1427⟩,(R u56 Z2684 56),(R Z4937 u90 90)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1788,(R u62 (R u57 Z2970 57) 62),(R (R Z5121 u84 84) u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z6993 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),Z3568,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z1092,(R Z7252 u28 28),Z1092,Z1092⟩,Z2285,Z3878,(R Z5536 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5849 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7690 u28 28) u99 99),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2764,Z5007⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6808 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1832,(R (R Z3094 u28 28) u64 64),(R Z5149 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z7078 u16 16) u80 80),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2083,Z3675,(R Z5353 u90 90)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 (R u110 Z2390 110) 126),(R (R (R Z4186 u63 63) u84 84) u127 127),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5696 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z7446 u16 16) u28 28) u80 80) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2548 121),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z298,Z6675,Z298,Z298⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7813,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2873 u120 120) u127 127),(R Z5062 u84 84)⟩,⟨⟨Z635,Z6869,Z635,Z635⟩,Z1879,Z3335,(R Z5193 u90 90)⟩,⟨⟨Z976,(R Z7118 u28 28),Z976,Z976⟩,Z2177,Z3778,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5739 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R (R Z7484 u16 16) u80 80),Z1369,Z1369⟩,(R u56 Z2667 56),(R Z4908 u84 84)⟩,⟨⟨(R u7 Z338 7),Z6743,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1729,(R u57 Z2945 57),(R Z5092 u84 84)⟩,⟨⟨Z705,(R (R Z6933 u16 16) u80 80),Z705,Z705⟩,(R u110 Z1961 110),Z3456,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1056,Z7158,Z1056,Z1056⟩,(R u12 Z2258 12),Z3860,(R Z5488 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5785 u63 63) u127 127),Z141,Z141⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7584,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R Z2713 u114 114) u120 120),(R Z4947 u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z6787 u16 16) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1820,(R u57 Z3020 57),(R Z5128 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z7038 u16 16) u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2030,Z3615,(R Z5317 u90 90)⟩,⟨⟨Z1105,(R Z7273 u99 99),Z1105,Z1105⟩,(R Z2320 u46 46),(R Z4058 u90 90),(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5858 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1559,(R Z7742 u28 28),Z1559,Z1559⟩,(R (R Z2770 u118 118) u125 125),Z5019⟩,⟨⟨(R u12 Z499 12),(R Z6829 u28 28),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1836,(R (R Z3118 u122 122) u128 128),(R Z5153 u84 84)⟩,⟨⟨Z919,Z7084,Z919,Z919⟩,(R u57 Z2102 57),Z3708,(R Z5363 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7406 u16 16) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,(R Z4306 u90 90),Z5634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5704 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2576,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u71 Z321 71),Z6725,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1672 1),(R Z7827 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2894 56),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z649,Z6877,Z649,Z649⟩,Z1921,Z3373,(R Z5201 u90 90)⟩,⟨⟨Z983,Z7126,Z983,Z983⟩,(R u107 Z2222 107),Z3803,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5748,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1379,Z7497,Z1379,Z1379⟩,Z2675,(R Z4914 u84 84)⟩,⟨⟨(R u71 Z364 71),Z6751,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1743,(R u121 Z2955 121),(R Z5097 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z6939 u16 16) u80 80) u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1984 7),Z3512,Z5294⟩,⟨⟨Z1072,(R (R (R Z7192 u16 16) u28 28) u80 80),Z1072,Z1072⟩,(R u107 Z2269 107),Z3864,(R Z5494 u114 114)⟩⟩,⟨⟨⟨Z164,(R Z5826 u114 114),Z164,Z164⟩,⟨Z1461,(R Z7614 u99 99),Z1461,Z1461⟩,(R (R Z2717 u84 84) u120 120),Z4969⟩,⟨⟨Z446,(R (R Z6792 u16 16) u80 80),Z446,Z446⟩,Z1824,(R u121 (R u107 Z3047 107) 121),(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z864,(R (R Z7068 u16 16) u80 80),Z864,Z864⟩,(R u56 Z2047 56),Z3620,(R Z5329 u90 90)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z7294 u16 16) u80 80),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2332,Z4114,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5871 u63 63) u127 127),Z268,Z268⟩,⟨Z1590,(R (R Z7752 u28 28) u99 99),Z1590,Z1590⟩,(R u62 Z2781 62),Z5038⟩,⟨⟨(R u12 Z548 12),(R (R Z6841 u28 28) u99 99),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1856,(R u62 (R u57 Z3129 57) 62),(R (R Z5166 u84 84) u114 114)⟩,⟨⟨Z926,(R Z7088 u99 99),Z926,Z926⟩,(R u121 (R u107 Z2121 107) 121),Z3715,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨Z1193,(R (R Z7412 u16 16) u80 80),Z1193,Z1193⟩,(R (R Z2475 u46 46) u64 64),Z4330,(R (R Z5652 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5662 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1222,(R (R Z7419 u16 16) u80 80),Z1222,Z1222⟩,Z2485,Z4414⟩,⟨⟨Z289,Z6163,Z289,Z289⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7798 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2790 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z599,Z6857,Z599,Z599⟩,Z1863,Z3317,(R (R Z5181 u84 84) u114 114)⟩,⟨⟨(R Z966 u84 84),Z7096,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2157 u46 46),Z3756,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7466 u16 16) u80 80),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2613,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u71 Z328 71),Z6735,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1704 65),(R u57 Z2938 57),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6896,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,Z1928,Z3385,Z5233⟩,⟨⟨(R Z996 u28 28),(R Z7145 u99 99),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u107 (R Z2241 u99 99) 107),Z3829,Z5460⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5773 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1391,Z7520,Z1391,Z1391⟩,Z2681,(R Z4921 u90 90)⟩,⟨⟨(R u65 Z415 65),(R (R Z6779 u16 16) u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1762 u114 114),(R u121 Z2963 121),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6978,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1997 7),Z3563,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩,⟨⟨Z1082,Z7216,Z1082,Z1082⟩,(R u107 Z2276 107),Z3875,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5838 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7650 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2744,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z484,Z6802,Z484,Z484⟩,Z1829,Z3071,(R Z5143 u84 84)⟩,⟨⟨Z882,(R (R Z7074 u16 16) u80 80),Z882,Z882⟩,(R Z2080 u120 120),Z3645,(R (R Z5346 u90 90) u114 114)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7303 u16 16) u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 (R u110 Z2384 110) 126),(R Z4151 u84 84),(R (R Z5586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5686 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7439 u16 16) u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u57 Z2512 57),Z4486⟩,⟨⟨Z294,Z6395,Z294,Z294⟩,⟨Z1637,Z7808,Z1637,Z1637⟩,Z2863,(R Z5058 u84 84)⟩,⟨⟨Z625,(R Z6864 u99 99),Z625,Z625⟩,(R Z1868 u99 99),Z3326,(R Z5188 u84 84)⟩,⟨⟨Z971,(R Z7100 u99 99),Z971,Z971⟩,Z2166,Z3763,(R (R Z5403 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5736,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,(R (R Z7474 u16 16) u80 80),Z1341,Z1341⟩,(R Z2663 u99 99),(R Z4904 u84 84)⟩,⟨⟨(R u71 Z332 71),Z6739,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1723,(R u57 Z2942 57),(R Z5088 u84 84)⟩,⟨⟨(R u110 Z685 110),Z6918,(R u110 Z685 110),(R u110 Z685 110)⟩,(R Z1949 u46 46),Z3446,(R Z5262 u114 114)⟩,⟨⟨Z1046,Z7149,Z1046,Z1046⟩,(R u12 Z2255 12),Z3854,Z5468⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7557,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u56 Z2685 56),(R Z4939 u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z6784 u16 16) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1790 u43 43),(R u62 (R u57 Z2971 57) 62),(R Z5125 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z6995 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),Z3569,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z1095,(R Z7265 u99 99),Z1095,Z1095⟩,(R Z2294 u76 76),Z3879,Z5540⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5852 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1553,(R Z7692 u28 28),Z1553,Z1553⟩,(R (R Z2766 u118 118) u125 125),Z5010⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6813,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1833,(R (R Z3097 u28 28) u64 64),(R Z5150 u84 84)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z7080 u16 16) u80 80),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u57 Z2089 57),Z3677,(R Z5356 u90 90)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7402 u16 16) u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 (R u110 Z2391 110) 126),(R Z4266 u90 90),(R (R Z5607 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2550 121),Z4562⟩,⟨⟨(R u7 Z317 7),(R (R Z6716 u16 16) u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z7823 u99 99),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R Z2875 u120 120) u127 127),(R Z5066 u84 84)⟩,⟨⟨Z644,Z6870,Z644,Z644⟩,Z1900,Z3352,(R Z5194 u90 90)⟩,⟨⟨Z977,Z7120,Z977,Z977⟩,(R u110 Z2180 110),Z3780,(R Z5410 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5741 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,Z7490,Z1370,Z1370⟩,(R u56 Z2671 56),(R Z4910 u84 84)⟩,⟨⟨(R u7 Z341 7),Z6744,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1734,(R u57 Z2946 57),(R Z5094 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z6935 u16 16) u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1963,Z3458,(R Z5271 u114 114)⟩,⟨⟨Z1058,Z7163,Z1058,Z1058⟩,Z2259,Z3861,Z5489⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5788 u63 63) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7586,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4950 u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z6788 u16 16) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1821,(R u57 Z3022 57),(R (R Z5132 u84 84) u114 114)⟩,⟨⟨(R u65 Z853 65),Z7039,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2041,Z3616,(R Z5320 u90 90)⟩,⟨⟨Z1114,(R Z7276 u99 99),Z1114,Z1114⟩,(R u110 Z2323 110),Z4062,Z5562⟩⟩,⟨⟨⟨Z247,(R (R (R Z5859 u63 63) u114 114) u127 127),Z247,Z247⟩,⟨Z1580,(R Z7743 u28 28),Z1580,Z1580⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u107 Z535 107),Z6835,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1837,(R (R Z3119 u122 122) u128 128),(R Z5155 u84 84)⟩,⟨⟨Z921,(R Z7085 u28 28),Z921,Z921⟩,(R u121 (R u107 Z2112 107) 121),Z3710,(R (R Z5367 u90 90) u114 114)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7407 u16 16) u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2432 107),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z5641 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5707 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2581,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u71 Z322 71),Z6726,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1692 65),(R Z7828 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u56 Z2899 56) u64 64),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z650,Z6879,Z650,Z650⟩,Z1922,Z3375,(R Z5206 u90 90)⟩,⟨⟨Z986,(R Z7129 u28 28),Z986,Z986⟩,(R u107 (R Z2236 u99 99) 107),Z3806,(R Z5425 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5749 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1381,Z7499,Z1381,Z1381⟩,(R u56 Z2677 56),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u71 Z366 71),Z6756,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1753,(R u121 Z2956 121),(R Z5098 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z6941 u16 16) u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1987 7),Z3515,Z5296⟩,⟨⟨Z1075,(R (R (R Z7195 u16 16) u80 80) u99 99),Z1075,Z1075⟩,(R u107 Z2270 107),Z3866,(R Z5495 u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5827 u63 63) u114 114) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1484,Z7619,Z1484,Z1484⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4981⟩,⟨⟨(R u12 Z452 12),Z6793,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1825,(R u121 Z3048 121),(R Z5138 u84 84)⟩,⟨⟨Z873,(R (R Z7069 u16 16) u80 80),Z873,Z873⟩,Z2052,Z3632,(R Z5335 u90 90)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2334,(R (R Z4126 u84 84) u90 90),(R Z5575 u114 114)⟩⟩,⟨⟨⟨Z269,Z5959,Z269,Z269⟩,⟨Z1591,(R Z7754 u28 28),Z1591,Z1591⟩,(R u62 (R u56 Z2783 56) 62),Z5040⟩,⟨⟨(R u12 Z550 12),(R Z6843 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1858,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z932,Z7090,Z932,Z932⟩,(R u121 (R u107 Z2123 107) 121),Z3733,(R Z5375 u90 90)⟩,⟨⟨(R u56 Z1195 56),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4346 u114 114),Z5653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7421 u16 16) u80 80),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2505 u80 80) u128 128),Z4422⟩,⟨⟨Z290,(R (R Z6305 u16 16) u80 80),Z290,Z290⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7799 u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 Z2792 62),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z602,Z6858,Z602,Z602⟩,Z1864,Z3319,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z7097 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2159 u46 46),Z3759,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5716 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z7469 u16 16) u80 80) u99 99),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2632,Z4702⟩,⟨⟨(R u71 Z329 71),Z6736,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1706 u99 99),(R u57 Z2939 57),(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z6909,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z1931,Z3388,(R Z5241 u114 114)⟩,⟨⟨Z1023,Z7146,Z1023,Z1023⟩,Z2242,Z3830,Z5462⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5774 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1392,(R Z7525 u28 28),Z1392,Z1392⟩,Z2682,(R Z4931 u114 114)⟩,⟨⟨(R u65 Z418 65),(R (R Z6780 u16 16) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1764 u114 114),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5116 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6982 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2007 71),Z3564,Z5305⟩,⟨⟨Z1088,(R Z7238 u28 28),Z1088,Z1088⟩,Z2279,Z3876,Z5530⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5841 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7688 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2758,Z5005⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6804,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1830,(R Z3092 u64 64),(R Z5146 u84 84)⟩,⟨⟨Z884,(R (R (R Z7075 u16 16) u80 80) u99 99),Z884,Z884⟩,(R Z2081 u120 120),Z3651,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7398 u16 16) u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 (R u110 Z2386 110) 126),(R Z4162 u84 84),Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R (R Z7444 u16 16) u28 28) u80 80),Z1235,Z1235⟩,(R u121 Z2544 121),Z4494⟩,⟨⟨Z295,(R Z6555 u28 28),Z295,Z295⟩,⟨(R (R Z1654 u94 94) u128 128),Z7810,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2864,(R Z5059 u84 84)⟩,⟨⟨Z628,(R Z6865 u99 99),Z628,Z628⟩,(R Z1869 u99 99),Z3328,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z973,Z7102,Z973,Z973⟩,(R u110 Z2173 110),Z3775,(R (R Z5404 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5737 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R (R Z7479 u16 16) u80 80),Z1358,Z1358⟩,(R Z2665 u99 99),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z333 71),Z6740,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1724,(R u57 Z2943 57),(R Z5089 u84 84)⟩,⟨⟨(R u110 Z696 110),Z6926,(R u110 Z696 110),(R u110 Z696 110)⟩,(R Z1950 u46 46),Z3452,Z5264⟩,⟨⟨Z1053,(R Z7153 u99 99),Z1053,Z1053⟩,Z2256,Z3858,Z5469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5781,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7559,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2686,(R Z4942 u90 90)⟩,⟨⟨(R u65 Z427 65),(R (R Z6785 u16 16) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1818,(R u62 (R u57 Z2972 57) 62),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6996 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),Z3570,(R Z5313 u90 90)⟩,⟨⟨(R Z1098 u30 30),Z7266,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2295,Z3881,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5855 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1554,(R Z7695 u28 28),Z1554,Z1554⟩,(R (R Z2767 u118 118) u125 125),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6814,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1834,Z3105,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z7082,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u57 Z2091 57),Z3691,(R Z5361 u90 90)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7403 u16 16) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 (R u110 Z2393 110) 126),(R Z4274 u90 90),(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2551 121),Z4570⟩,⟨⟨(R u71 Z319 71),Z6718,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1663 1),(R Z7824 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5067 u84 84) u114 114)⟩,⟨⟨Z646,Z6874,Z646,Z646⟩,Z1903,Z3353,(R Z5195 u90 90)⟩,⟨⟨Z980,Z7123,Z980,Z980⟩,(R Z2186 u122 122),Z3782,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,(R Z7491 u28 28),Z1373,Z1373⟩,(R u56 Z2672 56),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z361 71),Z6746,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1735,(R u57 Z2947 57),(R Z5095 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1973 u118 118),Z3505,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z1064,Z7165,Z1064,Z1064⟩,(R u12 Z2260 12),Z3862,Z5490⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5819,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7595 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z436,(R (R Z6789 u16 16) u80 80),Z436,Z436⟩,Z1822,(R u57 Z3033 57),(R Z5133 u84 84)⟩,⟨⟨(R u65 Z854 65),Z7040,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u56 Z2042 56),Z3618,(R (R Z5321 u90 90) u114 114)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7278,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u110 Z2325 110),Z4066,Z5564⟩⟩,⟨⟨⟨Z262,(R (R (R Z5862 u63 63) u114 114) u127 127),Z262,Z262⟩,⟨Z1581,(R (R Z7749 u28 28) u99 99),Z1581,Z1581⟩,(R u62 Z2777 62),Z5034⟩,⟨⟨(R u107 Z538 107),Z6837,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1838,(R (R Z3120 u122 122) u128 128),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z922,Z7086,Z922,Z922⟩,(R u121 Z2117 121),Z3712,(R Z5368 u90 90)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7409 u16 16) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2451 u127 127),Z4322,(R (R (R Z5642 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z7461 u16 16) u80 80) u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2582,Z4642⟩,⟨⟨(R u71 Z325 71),Z6727,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1694 65),Z7844,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u56 Z2900 56) u64 64),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z651,(R (R Z6886 u16 16) u80 80),Z651,Z651⟩,Z1923,Z3378,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨Z989,(R (R Z7130 u28 28) u99 99),Z989,Z989⟩,(R u107 (R Z2237 u99 99) 107),Z3823,Z5432⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5752 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,Z7508,Z1388,Z1388⟩,(R u56 Z2678 56),(R Z4916 u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z6757 u99 99),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1759 u114 114),(R u121 Z2957 121),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z6942 u16 16) u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1990 7),Z3521,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1076,(R (R Z7198 u16 16) u80 80),Z1076,Z1076⟩,(R u107 Z2271 107),Z3868,(R Z5497 u114 114)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5833,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1485,Z7623,Z1485,Z1485⟩,Z2719,Z4986⟩,⟨⟨(R u12 Z453 12),Z6795,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1826,(R u121 (R u107 Z3058 107) 121),(R Z5140 u84 84)⟩,⟨⟨Z875,(R (R Z7071 u16 16) u80 80),Z875,Z875⟩,(R Z2077 u120 120),Z3633,(R Z5338 u90 90)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z7299 u16 16) u80 80),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u126 (R u110 Z2377 110) 126),(R Z4142 u84 84),(R (R (R Z5576 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z6111 u16 16) u80 80),Z270,Z270⟩,⟨(R Z1603 u127 127),(R Z7759 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u62 (R u56 Z2786 56) 62),(R Z5042 u114 114)⟩,⟨⟨(R u12 Z555 12),(R Z6844 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1859,(R u62 (R u57 Z3131 57) 62),(R (R Z5172 u84 84) u114 114)⟩,⟨⟨Z938,Z7091,Z938,Z938⟩,(R u121 (R u107 Z2125 107) 121),Z3735,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨(R u56 Z1197 56),(R (R Z7415 u16 16) u80 80),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z4362,Z5656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5671 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7436 u16 16) u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2507,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z292,(R (R (R Z6311 u16 16) u28 28) u80 80),Z292,Z292⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7800 u99 99),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2825,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z605,Z6859,Z605,Z605⟩,(R Z1866 u99 99),Z3321,(R Z5185 u84 84)⟩,⟨⟨(R Z968 u84 84),Z7098,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2161 u46 46),Z3760,(R Z5399 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5732 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1312 u28 28),(R (R (R Z7470 u16 16) u80 80) u99 99),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2643,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u71 Z330 71),Z6737,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1712,(R u57 Z2940 57),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z6911,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z1937,Z3390,Z5245⟩,⟨⟨Z1032,Z7147,Z1032,Z1032⟩,Z2253,Z3833,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5775 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,(R Z7529 u28 28),Z1393,Z1393⟩,(R u56 Z2683 56),Z4935⟩,⟨⟨(R u65 Z421 65),(R (R Z6782 u16 16) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1787 u43 43),(R u62 (R u57 Z2966 57) 62),(R Z5117 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6988,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),Z3566,Z5308⟩,⟨⟨Z1089,(R Z7249 u28 28),Z1089,Z1089⟩,Z2282,Z3877,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7689 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2761,(R Z5006 u114 114)⟩,⟨⟨(R Z488 u76 76),Z6807,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1831,(R (R Z3093 u28 28) u64 64),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z7077 u16 16) u80 80),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R Z2082 u120 120),Z3653,(R Z5352 u90 90)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7400 u16 16) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 (R u110 Z2388 110) 126),(R Z4182 u84 84),Z5603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5692 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2547 121),Z4506⟩,⟨⟨Z296,Z6611,Z296,Z296⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7812,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R (R Z2872 u120 120) u127 127),(R Z5060 u84 84)⟩,⟨⟨Z631,(R Z6867 u99 99),Z631,Z631⟩,Z1871,Z3333,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z974,Z7103,Z974,Z974⟩,(R u110 Z2175 110),Z3776,(R (R Z5406 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5738 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1365 u28 28),(R (R Z7481 u16 16) u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2666,(R Z4906 u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z6741 u99 99),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1726,(R u57 Z2944 57),(R Z5091 u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z6932 u16 16) u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u110 Z1955 110),Z3454,Z5266⟩,⟨⟨Z1054,(R Z7154 u99 99),Z1054,Z1054⟩,(R u12 Z2257 12),Z3859,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5782 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7578 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2700,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z6786 u16 16) u80 80) u99 99),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1819,Z3018,(R Z5127 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z6999 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2023 71),Z3572,(R Z5316 u90 90)⟩,⟨⟨(R Z1101 u30 30),Z7267,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2316 u46 46),Z3927,Z5549⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1558,(R (R Z7741 u28 28) u99 99),Z1558,Z1558⟩,(R (R Z2769 u118 118) u125 125),(R Z5015 u114 114)⟩,⟨⟨Z493,Z6816,Z493,Z493⟩,Z1835,Z3117,(R Z5152 u84 84)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z7083,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u57 Z2100 57),Z3707,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7405 u16 16) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 (R u110 Z2394 110) 126),(R Z4294 u90 90),(R (R Z5631 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5701 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z7449 u16 16) u28 28) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2556 u114 114),Z4582⟩,⟨⟨(R u71 Z320 71),Z6723,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1666 1),(R Z7825 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2884 56),(R Z5071 u84 84)⟩,⟨⟨Z647,Z6876,Z647,Z647⟩,Z1919,Z3372,(R Z5197 u90 90)⟩,⟨⟨Z982,Z7124,Z982,Z982⟩,(R u107 Z2219 107),Z3783,(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,Z7496,Z1375,Z1375⟩,(R u56 Z2673 56),(R Z4913 u84 84)⟩,⟨⟨(R u71 Z363 71),(R (R Z6749 u16 16) u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1740,(R u57 Z2948 57),(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z6938 u16 16) u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3509,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨Z1067,Z7168,Z1067,Z1067⟩,(R u12 Z2261 12),Z3863,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5824 u114 114),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1447,Z7608,Z1447,Z1447⟩,(R (R Z2716 u84 84) u114 114),(R Z4960 u114 114)⟩,⟨⟨Z440,(R (R Z6791 u16 16) u80 80),Z440,Z440⟩,Z1823,(R u121 Z3046 121),(R Z5136 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z7053 u16 16) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u56 Z2044 56),Z3619,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1125 u118 118),(R (R Z7293 u16 16) u80 80),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u110 Z2328 110),Z4082,(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5868 u63 63) u127 127),Z267,Z267⟩,⟨Z1582,(R (R Z7750 u28 28) u99 99),Z1582,Z1582⟩,(R u62 Z2780 62),(R Z5036 u114 114)⟩,⟨⟨(R Z540 u76 76),(R Z6840 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1844,(R Z3121 u122 122),(R Z5165 u84 84)⟩,⟨⟨Z924,Z7087,Z924,Z924⟩,(R u121 Z2119 121),Z3713,(R Z5371 u90 90)⟩,⟨⟨Z1182,(R (R Z7410 u16 16) u80 80),Z1182,Z1182⟩,Z2454,Z4326,(R (R Z5649 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5711 u114 114),Z35,Z35⟩,⟨(R Z1282 u90 90),(R (R Z7463 u16 16) u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2585,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z6733 u16 16) u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1695 65),Z7848,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u56 Z2903 56) u64 64),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z652,Z6893,Z652,Z652⟩,Z1924,Z3382,(R Z5216 u114 114)⟩,⟨⟨(R Z992 u28 28),(R Z7132 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u107 (R Z2239 u99 99) 107),Z3827,(R Z5458 u114 114)⟩⟩,⟨⟨⟨Z87,(R (R Z5767 u63 63) u127 127),Z87,Z87⟩,⟨Z1389,(R Z7512 u28 28),Z1389,Z1389⟩,(R u56 Z2679 56),(R Z4919 u84 84)⟩,⟨⟨(R u71 Z370 71),Z6759,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1760,(R u121 Z2961 121),(R Z5102 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6955,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1993 7),Z3524,(R Z5299 u114 114)⟩,⟨⟨Z1077,(R (R Z7200 u16 16) u80 80),Z1077,Z1077⟩,(R u107 Z2273 107),Z3873,(R (R (R Z5498 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5834 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1487,Z7625,Z1487,Z1487⟩,Z2740,Z4995⟩,⟨⟨(R u12 Z456 12),(R Z6796 u28 28),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1827,(R u121 Z3059 121),(R Z5141 u84 84)⟩,⟨⟨Z877,(R (R (R Z7072 u16 16) u28 28) u80 80),Z877,Z877⟩,Z2078,Z3642,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z7300 u16 16) u80 80) u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u110 Z2380 110) 126),(R Z4149 u84 84),(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨Z285,Z6151,Z285,Z285⟩,⟨(R Z1604 u127 127),(R Z7761 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u62 (R u56 Z2787 56) 62),(R Z5045 u114 114)⟩,⟨⟨(R u12 Z561 12),(R Z6846 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1860,(R u62 Z3181 62),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z961,Z7093,Z961,Z961⟩,Z2136,Z3737,(R Z5377 u90 90)⟩,⟨⟨(R u56 Z1200 56),(R (R (R Z7416 u16 16) u80 80) u99 99),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4366 u63 63) u127 127),(R Z5657 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17169 ok17169)
