import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 819740897712701468) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1008922872817385556) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1044936278015803404) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791339) (lf 981884780365135912) (lf 12550791339) (lf 12550791339)) (node (lf 128106595131529) (lf 1103496267982045206) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906463915) (lf 891813891356016662) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288604689) (lf 6711214091) (lf 3288604689) (lf 3288604689)) (node (lf 105564995961004) (lf 1035922480349102124) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714443) (lf 1103496271471706186) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 8781695104366632828964) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 102263642062906) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 1008906380142968886) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1745097) (lf 7305658325498614562824) (lf 1745097) (lf 1745097)) (lf 3211543))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 7379535384781250838556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1103464381204840456) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 855765297221861396) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 918844280247222312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980291) (lf 1103475378200330276) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 828753601236353050) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 954857688331354156) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 102262634922036) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709085556881) (lf 5534689829625983565832) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502318700) (lf 8781695105466144456742) (lf 25502318700) (lf 25502318700))) (node (node (lf 1279038238836817932) (lf 109960491892808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592303) (lf 8043735281518988918842) (lf 4362592303) (lf 4362592303)) (node (lf 122610245001371) (lf 999900281473581064) (lf 122610245001371) (lf 122610245001371)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 918820092602056732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106405347334) (lf 1103463281961631756) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394278) (lf 8560036929110215540756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 9060122635) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 123152013983784) (lf 3288719403) (lf 3288719403)) (node (lf 12249124497688531386380) (lf 1103496269055787046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449747505) (lf 104465953177632) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525670533) (lf 116553870114827) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 116554944118836) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 210014103650366) (lf 1071964475802632260) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375612447) (lf 1008926172627337306) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327646) (lf 954868682172563520) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461)) (lf 3195179))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 918828887084204072) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 1103478675661520916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258153) (lf 7674737328758622568468) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695883) (lf 85768618082315) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 134703731900490) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6494001601647080685604) (lf 679987) (lf 679987))) (node (node (lf 1543675913) (lf 954863185621057590) (lf 1543675913) (lf 1543675913)) (node (lf 12886417590) (lf 837769594302578742) (lf 12886417590) (lf 12886417590)) (node (lf 1827027) (lf 882780298318970888) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 8781695128555888640080) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 126452897874022) (lf 2214830097) (lf 2214830097)) (node (lf 141300197695665) (lf 1008916275747618888) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556703776) (lf 828747003226963980) (lf 193520556703776) (lf 193520556703776)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 918820090991247388) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1008926170010091610) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 675621310113693716) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 918836583665713192) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012041) (lf 134701180551200) (lf 15638012041) (lf 15638012041)) (node (lf 15235375275) (lf 7305793441184017317910) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456909) (lf 9060679720) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 954863182198259764) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1103512764549021776) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 8560081975002093977638) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 981890281211904064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 7527136375461634375738) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (lf 3326231))) (node (node (node (lf 1335435) (lf 3260747) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 8264979100320919928860) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289221) (lf 1103475376321282056) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 999880487445200916) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 109959216431144) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 1103489671851704356) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1044936278955327514) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 981890277923356724) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229322190992) (lf 6493920521460625080328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 891813893100847152) (lf 2105533) (lf 2105533))) (node (node (lf 103914386186381) (lf 112159514984524) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309039) (lf 981886980059775034) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253801626) (lf 7305793433487435923464) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8486457122796149047324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007083520195) (lf 1103478675124649996) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 882806691967041556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 774704907143184412) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 126451891093544) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1103509463463952426) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047094321) (lf 114361557975072) (lf 7047094321) (lf 7047094321))) (node (node (lf 116558232961156) (lf 123154631229492) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 119853479051316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 936859785516154954) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 119854821228555) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 981890279936835648) (lf 1581121) (lf 1581121)) (node (lf 6376087631) (lf 828743704692031500) (lf 6376087631) (lf 6376087631)) (lf 3391789))) (node (node (node (lf 1122439) (lf 3539297) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331913224) (lf 1035922479140667432) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57729796874249) (lf 1103490770289606676) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 101165136347158) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433759) (lf 9060122664) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 918828888695078956) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 134705745166440) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8191102056431446442020) (lf 2007251) (lf 2007251))) (node (node (lf 153933775536136) (lf 1008906381418037302) (lf 153933775536136) (lf 153933775536136)) (node (lf 1531963) (lf 864791192066850870) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 1044909887320227848) (lf 2023647) (lf 2023647)) (lf 3195149)) (node (node (lf 4362346513) (lf 85765396955164) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119024) (lf 954875277900152908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 855760899175350284) (lf 15101305041) (lf 15101305041)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1035913683047710748) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 119854821310554) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7305586274501646270484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 59926403964941) (lf 102261292744744) (lf 59926403964941) (lf 59926403964941)) (node (lf 50032947060803) (lf 134702925594656) (lf 50032947060803) (lf 50032947060803)) (node (lf 129757540335786) (lf 8560181045397803286550) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14027202705) (lf 94561490010123) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 100063611633716) (lf 3959873587) (lf 3959873587)) (node (lf 6510223433) (lf 5534653800828964536328) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 909828290939273254) (lf 974903) (lf 974903))) (node (node (lf 8043618172539877081226) (lf 918844284206678088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 864793391090106426) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 7305703361494888349704) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522841))) (node (node (node (lf 1597603) (lf 3440973) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 1103489669972656136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 828752501322055700) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 112158239719464) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 1103509463061299236) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 101166075904032) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 94566053412875) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 109957874253876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107603027) (lf 7305577260705321746440) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 8560145030894435418160) (lf 1941725) (lf 1941725))) (node (node (lf 990895282651873428) (lf 1008922871206674443) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691405487) (lf 1035930175722520634) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 8560181037701221892104) (lf 14832853205) (lf 14832853205)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 981870488727535644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 1103496267310956556) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 1044936278552674324) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 1103490772168654896) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657384043480219696) (lf 1044939574134423584) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3691175955) (lf 8053489671) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 123153356161076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650685190164) (lf 8559964864919107715080) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3350935) (lf 1071971072872398928) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 123154631262304) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 105561170149440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 7453151215494289850380) (lf 14967070927) (lf 14967070927)) (lf 3522861))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 112155286732840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1103509461987557396) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249672) (lf 1044917583901622294) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187857) (lf 102258474024971) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 954857687056285740) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 1103509464806129726) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 828759099465662500) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 100063611633675) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 918834387595395126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 2023575) (lf 7305649318299359805448) (lf 2023575) (lf 2023575)) (lf 3326221)) (node (node (lf 87046201075363972919820304) (lf 981870486713860124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 1008918473428697164) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 8560036924712169029644) (lf 6913040483) (lf 6913040483)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 8043600157037493141532) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926090784102505085681668) (lf 126451891093604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 59926403915789) (lf 981890277923356712) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175256455500754599946) (lf 134705073340448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893005) (lf 909811792090497050) (lf 893005) (lf 893005))) (node (node (lf 1812111379) (lf 837764092583575563) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 954865381221548084) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 6493884492663606050824) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 1071957877524906022) (lf 2023607) (lf 2023607))) (node (node (lf 15944730714125) (lf 109960491728968) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 7822338323837052616762) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 855785093397463048) (lf 122610379350171) (lf 122610379350171)) (lf 3277083))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8043681221830785957916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 1103503963624030216) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 828753600833699860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1008926169741606952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 134702523793446) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976913) (lf 101166210138144) (lf 7449976913) (lf 7449976913))) (node (node (lf 5704687637) (lf 102263641554996) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 112156897542196) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 8781316786604770230280) (lf 14698586323) (lf 14698586323)) (node (lf 7449862207) (lf 909834889216999492) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302559) (lf 116557293224020) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 900825486644019264) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 8781695088973470040072) (lf 15101305037) (lf 15101305037)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1035913684256079900) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 134700106776596) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 7305793440084505690132) (lf 7047274537) (lf 7047274537))) (node (node (lf 1433745) (lf 954848891969896476) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 819749696892747820) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 104465953628222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 936857579513495584) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 837769590141796363) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7084387493895012302902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804037) (lf 738665108095631368) (lf 14832804037) (lf 14832804037)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 123154631426144) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 954873080219074632) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (lf 3309873))) (node (node (node (lf 4899282953) (lf 3408231) (lf 4899282953) (lf 4899282953)) (node (lf 11745468587) (lf 6711312424) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1103478675795738646) (lf 14027399365) (lf 14027399365)) (node (lf 1908936) (lf 7453232285785140805654) (lf 1908936) (lf 1908936))) (node (node (lf 5435957261) (lf 109955994943499) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 1008900881242652716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966989007) (lf 1103512763743715396) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 909828290805055524) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 954865384644313146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 8265123229802647207990) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716375) (lf 8560027915313891016712) (lf 16577716375) (lf 16577716375)) (lf 3260687)) (node (node (lf 6644080675) (lf 774704901304713244) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7674638245168773726220) (lf 15504007331) (lf 15504007331)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 837755296490618908) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1035944469373681748) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 7231979437793722482700) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 109960357789828) (lf 3408241) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550758563) (lf 100062269456424) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1103509462121775126) (lf 15638077641) (lf 15638077641)) (node (lf 16040878283) (lf 999900282413105174) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436088337) (lf 9328951336) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 837769590141796404) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 1103509465611436106) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 828755801064947750) (lf 958517) (lf 958517))) (node (node (lf 120409073885339) (lf 102262634921995) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 1035927976699265078) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843401) (lf 7453232278088559411208) (lf 1843401) (lf 1843401)) (lf 3227927))) (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7527109337371195686940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 134699301470216) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 882786895388737556) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 954873077803057192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698520779) (lf 1103478676735262756) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 828755800259641370) (lf 1941709) (lf 1941709))) (node (node (lf 14161191059) (lf 981879282806915083) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 900825483422728244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322191048) (lf 666607513789169672) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 828759099868315690) (lf 2105589) (lf 2105589))) (node (node (lf 1279039888305586188) (lf 981896874993221643) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592287) (lf 8265096210403906191418) (lf 4362592287) (lf 4362592287)) (node (lf 120410684874907) (lf 1044936277747367944) (lf 120410684874907) (lf 120410684874907)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 918820093944234012) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106338197510) (lf 1103472078054785036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 828759098391920660) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980976582794) (lf 123154362793995) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 123153356161064) (lf 3288719399) (lf 3288719399)) (node (lf 12249124496039062568972) (lf 1103509463195516966) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315726417) (lf 107764488110112) (lf 7315726417) (lf 7315726417))) (node (node (lf 85771907383428) (lf 119855827861556) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 1035944469373550644) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 119853479051275) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 8265123235300205346880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 3244331))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 981879282806915112) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 134702523645972) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 8191246162823429537812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 85770967646236) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 864785693166534700) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 134704134553680) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 828753601907441700) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214780937) (lf 954863185889493046) (lf 2214780937) (lf 2214780937)) (node (lf 1515702) (lf 7822284278442500816950) (lf 1515702) (lf 1515702)) (node (lf 1728711) (lf 891787497707929608) (lf 1728711) (lf 1728711)) (lf 3293449)) (node (node (lf 4362346525) (lf 126451891093515) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118384) (lf 1035937872303915080) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025212113) (lf 7010456379322219577356) (lf 123710025212113) (lf 123710025212113)) (lf 3506485)))) (node (node (node (node (lf 548875) (lf 3506497) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 981870486713958428) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 6493929535256949604372) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 954865381221548072) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 134701314785312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130857723248842) (lf 7674728322658879438870) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14026940557) (lf 8053391371) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 981884780365135924) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1103509466953613406) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 105559827677195) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 52232909905947) (lf 8781397851398063046664) (lf 52232909905947) (lf 52232909905947)) (lf 3408153))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 11074289796) (lf 837755299309240348) (lf 11074289796) (lf 11074289796)) (node (lf 954875284611965122) (lf 1103478674856214536) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805324288199) (lf 1044916484389994516) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 954875276826345512) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 1103490771363348516) (lf 14698504387) (lf 14698504387)) (node (lf 909415) (lf 8191210137324945391642) (lf 909415) (lf 909415))) (node (node (lf 12013756563) (lf 94567060504620) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1008911876090232884) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322158224) (lf 828743704423596040) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 936849889374634032) (lf 2007277) (lf 2007277))) (node (node (lf 103914386137229) (lf 112158239719435) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 981886981401952314) (lf 4228309023) (lf 4228309023)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954848890963263516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893181639) (lf 134702523580428) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 891813891221798932) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 85770967089180) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 819749693805723692) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 134702523875376) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479568) (lf 122058139484192) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954848892909928580) (lf 6711312395) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1035947767908483124) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531287650685304900) (lf 7453160220494521352200) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3195139) (lf 1044946176573243466) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 119856096542810) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1008911876358930496) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 7010429357724455305228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440941))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 94566053412904) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1103492969312894996) (lf 13490512069) (lf 13490512069)) (node (lf 8121032745) (lf 891795194289324054) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695903) (lf 3489988619) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 918828890037256236) (lf 3288719401) (lf 3288719401)) (node (lf 6375989323) (lf 1103489673596534846) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8560036937906308562980) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 100062269456395) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 900819987743703094) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826967) (lf 6125057697579801018376) (lf 1826967) (lf 1826967)) (lf 3244301)) (node (node (lf 6509830161) (lf 864776894657396764) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620096901296) (lf 954875279242330188) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821457) (lf 828752500785184780) (lf 17248821457) (lf 17248821457)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 85769960456220) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 1035947769116541018) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 7674521155976508391444) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 102262634922024) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 134703328296992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857051963562) (lf 8560226081394077073430) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 936845489248239752) (lf 94567328546860) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12550856883) (lf 864793387331960884) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 5682227753418909384712) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 936849888703545382) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 1008916276754251848) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 7527172404258653405242) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224209946) (lf 7453277314084833198088) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8265006121918684200988) (lf 56628540153895) (lf 56628540153895)) (node (lf 954875284410613892) (lf 1103490769484300296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 7674584206371291693076) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 1008922871206674472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162635) (lf 1103512761596231716) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 882795691481792544) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 94567329103916) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 109959216431156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704933443) (lf 7674512142180183867400) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 8781541988576371720240) (lf 1941693) (lf 1941693))) (node (node (lf 990895282651873420) (lf 1008922874092453972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691405471) (lf 102262635266106) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 8560199052099731406856) (lf 14832853197) (lf 14832853197)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1008892085149630492) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 1103509461450686476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 1071957876316946452) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 1103496269726875696) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 891820483057057824) (lf 974965) (lf 974965))) (node (node (lf 3691241495) (lf 9060679732) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 126450683117620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 828747002958528520) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 1044957171689521246) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 918844281857867848) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 7674512144379207122956) (lf 14967070879) (lf 14967070879)) (lf 3178801))) (node (node (node (lf 2751537157) (lf 3506533) (lf 2751537157) (lf 2751537157)) (node (lf 10994466657705893576714) (lf 116553870114856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15638012103) (lf 1103512760522489876) (lf 15638012103) (lf 15638012103)) (node (lf 1908966) (lf 828752501456273430) (lf 1908966) (lf 1908966))) (node (node (lf 1140957193) (lf 102263909990440) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 8265123224305089069100) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 1103490773510832196) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7305703376888051138596) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 100064887242806) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 8043735279319965663286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967005383) (lf 7453223270889304653832) (lf 14967005383) (lf 14967005383)) (lf 3162383)) (node (node (lf 1335331) (lf 1008892084880736284) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1008918474770874444) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 828755799320117260) (lf 6778806339) (lf 6778806339)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 819740900799725596) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1103458883646619656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 1008911876090232872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410416455883) (lf 134705744511008) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 936833390257373210) (lf 892973) (lf 892973))) (node (node (lf 1812127763) (lf 837764098019508268) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 981886979388424244) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 828739306377019400) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 8560145025396877279270) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 1035937874518523976) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 8265060181606887161914) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510733439131) (lf 882806691161735176) (lf 121510733439131) (lf 121510733439131)) (lf 3293467))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8265042150715703230492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027628456416746422278) (lf 1103509461182251016) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 7010510426915794632724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 119853479051304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1103489671985922086) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976881) (lf 1044926379994693664) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 109960223064116) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 112158239719476) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 5682272789415183171592) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652382) (lf 936856486981271620) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846491) (lf 116556286296075) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 918839883811356736) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 819749693805658152) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 1103472078591655956) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 7674728321559367811092) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 981870486713761799) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 819749698234925100) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 134702926594110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 1044943972181000224) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 837769595577647158) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7379535399074901999670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803989) (lf 747672307484590088) (lf 14832803989) (lf 14832803989)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707))) (node (node (lf 2214846493) (lf 126450683117579) (lf 2214846493) (lf 2214846493)) (node (lf 141300197744825) (lf 981894676641169480) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818512) (lf 5682272791614206427148) (lf 193520556818512) (lf 193520556818512)) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 8053489704) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455598217) (lf 134702523662358) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960227) (lf 828759098526138390) (lf 16040960227) (lf 16040960227))) (node (node (lf 2214731785) (lf 116553870016523) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 1008900882584829996) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 1103496271203270726) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 1044936279626416164) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 981884781036519478) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577519767) (lf 8781388844198808289288) (lf 16577519767) (lf 16577519767)) (lf 3293455)) (node (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 981901273710936148) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 8560081960708442816524) (lf 1859779) (lf 1859779)) (lf 3211583))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 864776894657495068) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 116556286427220) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 7453340366678639755276) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 109960827576454) (lf 3441009) (lf 109960827576454) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 100063611633704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 1103512760656707606) (lf 14027399305) (lf 14027399305)) (node (lf 16040878251) (lf 1044936278686892054) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436219409) (lf 126450682626059) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 864791188308672564) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040714439) (lf 1103512764146368586) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 120409073901723) (lf 102263910498362) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 100063612010550) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101239497) (lf 7674593206973476683784) (lf 15101239497) (lf 15101239497)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 7822257242551085383708) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713432342661) (lf 1103472077786349576) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726957799) (lf 891794094777696276) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 109957874253864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410416439491) (lf 134702523777060) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941677) (lf 882806692369694746) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 981879286095626284) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 918839882200645684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8265082710607389065360) (lf 6051198663690790535176) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 1044936280029069354) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 1008918476045942860) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 954865382295502906) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 1071957875511640072) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 8043735265026314502172) (lf 127005875298467) (lf 127005875298467)) (node (lf 113812943986883) (lf 1103473177566429196) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076843046387410583718) (lf 8560081965106489327636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980775231620) (lf 9329115143) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 126450683117608) (lf 4228259887) (lf 4228259887)) (node (lf 12249124497688531337228) (lf 1103512761730449446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315726385) (lf 108863999754272) (lf 7315726385) (lf 7315726385))) (node (node (lf 954848892909928580) (lf 119852807651339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 116556286296116) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (node (lf 17248813248) (lf 1044943977549987910) (lf 17248813248) (lf 17248813248))) (node (node (lf 4228112411) (lf 119854821228551) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 981890278594658368) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338139) (lf 6272559594774731063308) (lf 6510338139) (lf 6510338139)) (lf 3309867))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 1008900880973791272) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 1103486372243030036) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 7674755343157132083220) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 85769960259595) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 864785694508711980) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 134705074077790) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7305658340891777351716) (lf 2023669) (lf 2023669))) (node (node (lf 2214764553) (lf 981884780365135883) (lf 2214764553) (lf 2214764553)) (node (lf 12886417590) (lf 8043645207327418089526) (lf 12886417590) (lf 12886417590)) (node (lf 1728663) (lf 936823494652723208) (lf 1728663) (lf 1728663)) (lf 3326217)) (node (node (lf 6509830173) (lf 126453166309478) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151800) (lf 109959216660552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 7453178237092054122508) (lf 15101321425) (lf 15101321425)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1008892084880834588) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1008926171352268890) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 828744804740546580) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 981886979388424232) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 12348989472) (lf 1663051) (lf 1663051)) (node (lf 130857723248810) (lf 8560172038198548529174) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 11879456905) (lf 9329115176) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1008906378532012084) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 1103512766159634536) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539944263818) (lf 105561169854471) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 8265006138411358617658) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 828755799051681800) (lf 52232909840411) (lf 52232909840411)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 837755300651417628) (lf 94569074278532) (lf 94569074278532)) (node (lf 7822338331541218279556) (lf 134702523547656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288167) (lf 6125057704176870785044) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460059277) (lf 981896874993221672) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1103496268921569316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 747687700647411744) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 94564711235595) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 105559827677236) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 7010429355525432049672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007261) (lf 1044936280431722544) (lf 2007261) (lf 2007261))) (node (node (lf 846763051944411276) (lf 112159515148364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 1008908577824047162) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 8560172030501967134728) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 8265123215508996046876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 1103486371706159116) (lf 15503794375) (lf 15503794375)) (node (lf 7047274597) (lf 936849887495585812) (lf 7047274597) (lf 7047274597))) (node (node (lf 385055) (lf 85765396856843) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 864785690750517292) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 1103486374122078256) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479536) (lf 127555697704992) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 116558702747780) (lf 9328951348) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802505322663) (lf 119854821228596) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531287650685304852) (lf 7674521149379438624776) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3252619) (lf 999913478834339920) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 123154362826848) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 1008911877701107776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 7231790286609372577804) (lf 15101321435) (lf 15101321435)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 100059182432296) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 1103496267847827476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 936831191234117654) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695919) (lf 100064618266664) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8043735273822407524396) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 1103490773108179006) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8781397866791225835556) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 100064887078966) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 900819989085880374) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (lf 3260685)) (node (node (lf 6510092321) (lf 918820090991149084) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 981896875664425036) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 6494001588452941152268) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 7084369465202851627036) (lf 24741763391493) (lf 24741763391493)) (node (lf 55531042054213) (lf 123153356193888) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 8191029990041315360788) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 918839882200645672) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175202411205714526218) (lf 134703462531104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941613) (lf 101165404782618) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 819749693805658123) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 900822184887795764) (lf 12282388643) (lf 12282388643)) (node (lf 6510223377) (lf 6124949611188743929864) (lf 6510223377) (lf 6510223377)) (node (lf 2023655) (lf 999900283486847014) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 109960223293512) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 900822186766958650) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 7674638242969750470664) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 864776897073512476) (lf 56628540137507) (lf 56628540137507)) (node (lf 954875284611965060) (lf 1103492968507588616) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 127008828350631) (lf 8560027921910960783380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 116554944118824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 1103475378334548006) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 1044925280483049504) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3557007381) (lf 100064618266676) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 981896874993221684) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586627) (lf 8191020976244990836744) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 1044939579503476798) (lf 1810621) (lf 1810621))) (node (node (lf 8117414155484147122316) (lf 116554944118795) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372719) (lf 1035930176930496570) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 8560226073697495678984) (lf 14832853149) (lf 14832853149)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1008892086491807772) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1103512759985618956) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 7305766418486741418004) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187975) (lf 918820090991050763) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 94564711301164) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323533) (lf 1103509463866605616) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 936856480001851424) (lf 958547) (lf 958547))) (node (node (lf 10256632915856606773254) (lf 8053489675) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 8053882932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916693) (lf 7453178234893030866952) (lf 14295916693) (lf 14295916693)) (node (lf 3482023) (lf 1071984267011932264) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 123154362990688) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 918844283200045128) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569))) (node (node (node (lf 2751602697) (lf 3539301) (lf 2751602697) (lf 2751602697)) (node (lf 10994520702000933650442) (lf 119852807651368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512009) (lf 134700240994326) (lf 13490512009) (lf 13490512009)) (node (lf 15638249672) (lf 8560027923010472411158) (lf 15638249672) (lf 15638249672))) (node (node (lf 2214731789) (lf 105562176487464) (lf 2214731789) (lf 2214731789)) (node (lf 4362477609) (lf 981879283478380588) (lf 4362477609) (lf 4362477609)) (node (lf 14027448523) (lf 1103496271069052996) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 900822189115768890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 954863183272247350) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14161600663) (lf 7674584199774221926408) (lf 14161600663) (lf 14161600663)) (lf 3211535)) (node (node (lf 2617548835) (lf 85768618180636) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 1035940071327170636) (lf 5570617411) (lf 5570617411)) (node (lf 1892579) (lf 8191120057635816423436) (lf 1892579) (lf 1892579)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 819740902141902876) (lf 55528088969221) (lf 55528088969221)) (node (lf 97926681115941660810297348) (lf 666607519493423112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 747678904554356756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292772) (lf 105559827677224) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893214411) (lf 134706147213344) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 828752501724708890) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 918828887084204043) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 1008908577555300404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556937) (lf 7674476113383164837896) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 8560226090190170095654) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279039888305635348) (lf 109960223457352) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592315) (lf 918836585276473402) (lf 4362592315) (lf 4362592315)) (node (lf 121510733373595) (lf 891813890416492552) (lf 121510733373595) (lf 121510733373595)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 900805694092541980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1103512759717183496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 7674593213570546450452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1035947767908483112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1103490771497566246) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944145) (lf 101166881308704) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801122309) (lf 112155286732811) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 981901273039798324) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 675614713043927048) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652350) (lf 999906881764573252) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214846487) (lf 116557561659476) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 918839885153534016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 837764092583575592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 1103473178103300116) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 8191237155624174780436) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 981870486713761803) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 837764095402262572) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 134703329247300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 1044949469739221024) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 900819990092513334) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 7822257256844736544822) (lf 12886417590) (lf 12886417590)) (node (lf 14295802005) (lf 792708304429383688) (lf 14295802005) (lf 14295802005)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 6509830175) (lf 8053882891) (lf 6509830175) (lf 6509830175)) (node (lf 141300197744817) (lf 981894677983346760) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818464) (lf 693631310576697356) (lf 193520556818464) (lf 193520556818464)) (lf 3391797))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 918834384642424872) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1103486372377247766) (lf 15638012101) (lf 15638012101)) (node (lf 16040960171) (lf 855785094336987158) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473609) (lf 123154362794024) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1035922479141126188) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 1103509465343000646) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 8560226089090658467876) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 102261292744715) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 981884782378696758) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568218308758) (lf 6494001586253917896712) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223)) (node (node (lf 11208532131) (lf 774704904525938716) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 981901275053113428) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 882806691430170636) (lf 1859747) (lf 1859747)) (lf 3244351))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 900805692213329948) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1035944470581657684) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 8560145011103226118156) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 109960827576452) (lf 3457393) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 900822184887795752) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1103509462390210586) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040681643) (lf 1071957876451164182) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 8053391367) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 918834384642424884) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 1103509466014089296) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 900825487650652224) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 1035927977907241014) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15034122440) (lf 8191102041038283653128) (lf 15034122440) (lf 15034122440)) (lf 3293463))) (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 11544076450) (lf 8043618171436002656284) (lf 11544076450) (lf 11544076450)) (node (lf 117111478853765) (lf 1103473177297993736) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 936830091722489876) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1035937872303685672) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 1103486373316771876) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 936849887898239002) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954868679756480564) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 6124985639985762959368) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 882806693846089776) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230805) (lf 112156897542155) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341807) (lf 954865383637680186) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867162) (lf 8560145008904202862600) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 954848889621086236) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512067) (lf 1103475376589717516) (lf 13490512067) (lf 13490512067)) (node (lf 9076870068535266164902) (lf 855785094202769428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253969) (lf 774704900767711243) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8053882920) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1103478677137915946) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315529777) (lf 111063023042592) (lf 7315529777) (lf 7315529777))) (node (node (lf 116558702747794) (lf 123154362794036) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 1008926169741606964) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 119855828107354) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 8486484164185122619456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338127) (lf 6493920523659648335884) (lf 6510338127) (lf 6510338127)) (lf 3375405))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 10920940892388331929636) (lf 94564711235624) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729259970569) (lf 1103489670777962516) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 8560226080294565445652) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695879) (lf 85771236081692) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 900814490185564204) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 127555697811560) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7674593222366639472676) (lf 2007267) (lf 2007267))) (node (node (lf 153933775552532) (lf 981884783653765174) (lf 153933775552532) (lf 153933775552532)) (node (lf 1573049) (lf 864791190724673590) (lf 1573049) (lf 1573049)) (node (lf 1827015) (lf 999873890375434248) (lf 1827015) (lf 1827015)) (lf 3178765)) (node (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151792) (lf 1035937873511891016) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 101164465258508) (lf 141302345490641) (lf 141302345490641)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 85768618278940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 1035947767908565082) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 7231799298206673846292) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 1008908577555300392) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 16443179040) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857723052202) (lf 7674737329858134196246) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14026940553) (lf 94567060111404) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 100062269456436) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 5460866824533992112136) (lf 6510223437) (lf 6510223437)) (node (lf 974951) (lf 891813892429758502) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 105561169854475) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 864793389747929146) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275530) (lf 828759097586614280) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 11544076420) (lf 7822284264148849655836) (lf 11544076420) (lf 11544076420)) (node (lf 918844288368394372) (lf 1103486371437723656) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 6493992585651732906004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 112156897542184) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1103503965503078436) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 792723697592205344) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 94566053412871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 105561169854516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 7231790284410349322248) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 1071957878195994672) (lf 2007229) (lf 2007229))) (node (node (lf 990878240020267148) (lf 981901276059746388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405495) (lf 1008908579166224442) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 7674737322161552801800) (lf 15101305051) (lf 15101305051)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 981870487385358364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165251) (lf 1103490769752735756) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 999900282278887444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 85771235524636) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 954857684640104492) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1103489672657010736) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260282928) (lf 130854232637472) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237015) (lf 126452897726516) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 123152013983796) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308434414017740820) (lf 8191029983444245594120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3318163) (lf 1044949475108126800) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 123152013983755) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 1035933474257403968) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 7305577262904345001996) (lf 15101321423) (lf 15101321423)) (lf 3506477))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 105557411659816) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399367) (lf 1103503964429336596) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 999881586956828694) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 954857685714108460) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 1103496270666399806) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 828755800930730020) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 100064618807350) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 918834386253217846) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630359) (lf 828752500516749320) (lf 1630359) (lf 1630359)) (lf 3293453)) (node (node (lf 53330676293649) (lf 954848888546983964) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 981896877006602316) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 7822239228152575868956) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1035951067651424352) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 8559964871516177481748) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 59926672416781) (lf 954868679756480552) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175256455500821782538) (lf 134704133701664) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 893029) (lf 855768595756744730) (lf 893029) (lf 893029))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 918836583665713204) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 6272523563778688778248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 1044936279760633894) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 109957874253835) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 900822188109135930) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 8560081958509419560968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244315))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 864776898415689756) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1103496267042521096) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 6494001592850987663380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 116556286296104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1103478676869480486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976937) (lf 792724797103849504) (lf 7449976937) (lf 7449976937))) (node (node (lf 5704491029) (lf 100064886702132) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 1008918473160097844) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 8559955857719852957704) (lf 1745107) (lf 1745107)) (node (lf 1153055660864929980) (lf 891820490707484740) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 990895282651824268) (lf 1035944471588290644) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691372703) (lf 900825485301841984) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 8560289124092278980616) (lf 15101305045) (lf 15101305045)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 85769960849436) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 1103464382010146836) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 8560145015501272629268) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302673) (lf 954848888546885639) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 94566053478444) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 1103512762401538096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 1044942872669356064) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 9329115188) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 126451891093556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 8559982879317617229832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 123153356161035) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 954873078876897352) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 4899086345) (lf 3359079) (lf 4899086345) (lf 4899086345)) (node (lf 102816082665643) (lf 123151745187880) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147913) (lf 1103472078725873686) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 828753600967917590) (lf 15638249672) (lf 15638249672))) (node (node (lf 3288473613) (lf 109960223064104) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 981879284820557868) (lf 4362477585) (lf 4362477585)) (node (lf 14027448519) (lf 1103509465208782916) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 918836583665713163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 954863184614424630) (lf 103916399583387) (lf 103916399583387)) (node (lf 14966907031) (lf 8191093033839028895752) (lf 14966907031) (lf 14966907031)) (lf 3244303)) (node (node (lf 2885984291) (lf 85769960357916) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 112158239916108) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 828759097855049740) (lf 15504007363) (lf 15504007363)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 7084387479601361141788) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1103463281693196296) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777123) (lf 101165002129428) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42334217674757) (lf 3506553) (lf 42334217674757) (lf 42334217674757)) (node (lf 90673421184014633310388236) (lf 105561169854504) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 120410282221763) (lf 1103473179177041956) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 8560027925209495666714) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 954857684640038923) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 102261292744756) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 114912724066449) (lf 8559919828922833928200) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161204) (lf 8560289140584953397286) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1279039888305635340) (lf 109959216431115) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592311) (lf 918836586618650682) (lf 4362592311) (lf 4362592311)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 900805695434719260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736542807803314182) (lf 666609718516678668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 8191102047635353419796) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 119854821228584) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 1103492970520854566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449944113) (lf 1044931877552914464) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525670547) (lf 116557292929076) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1008922871206674484) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794259) (lf 6051207670890045292552) (lf 1794259) (lf 1794259)) (node (lf 210014640521278) (lf 1044942878038360132) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228128799) (lf 1008926169741606923) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327662) (lf 954868680830386240) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832803997) (lf 666609712812425228) (lf 14832803997) (lf 14832803997)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 864785690750451752) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 1103475377126588436) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 8560172037099036901396) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 1008892084880637959) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 837764096744439852) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 134703463465030) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1044957166320730144) (lf 811059) (lf 811059))) (node (node (lf 2214780949) (lf 918834388870463542) (lf 2214780949) (lf 2214780949)) (node (lf 12886417590) (lf 837769592960401462) (lf 12886417590) (lf 12886417590)) (node (lf 9003002017000365523092) (lf 101164196823048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 8560226109981379395658) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293663) (lf 9329115236) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 1008916274405441608) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 6051225687487578062860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565))) (node (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550774955) (lf 954863182198259752) (lf 12550774955) (lf 12550774955)) (node (lf 13490495625) (lf 1103490770423824406) (lf 13490495625) (lf 13490495625)) (node (lf 15906660523) (lf 882806692101259286) (lf 15906660523) (lf 15906660523))) (node (node (lf 5435957257) (lf 9060515880) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 94566053871660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 1103512763877933126) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 8560289139485441769508) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 102263910334522) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 1008906378800791606) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843413) (lf 828753600028393480) (lf 1843413) (lf 1843413)) (lf 3162391)) (node (node (lf 11476967587) (lf 774704905868115996) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1008922871475208276) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 909828289194442764) (lf 59930430971973) (lf 59930430971973)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p32157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1922863c77901a1407e0248069203d431623b8080a187044427b80eea183044485fc4f901dd01f6011801b00f942f63a780a6810f013c04350bb811e1f6285cc8170eb942de3ca8818a16b0fcc24c47bb8f760342809c2c9202542ce08890aea1632064412c8a5104942be04b82d501dd1dce03080d10ee6228c3ae807b000608ba856c06d05ae03ba855c4650a2d429e0e2808d214d42a606d80ed0605429e08d90a586561f62851c037014d428606d8304a13b138403083f32139427e030909d88be10f23bbc0d10eee1d8403d477d8efa034284dc55d0b0d426606b80e906051d36030874c8e931d2422050978ee60342117c22f0475223e455888f0dc51eee3dd823e8fff21fc3ff509581ae03a4182502180260344810874a8f8b216c3e2509383fe0ae2848c3e706cd423e23e842c9043200c410508d87b20c123a7c74f01a1422e0299089855607fc11247758eea0342811c36b01a2408c0ba5087a0e60f4a842c3d906b540be0fe902ea1071d843b5427186d609c2806c06d2019420616c83c2a0ff023c138507d84ce1efc44e50698dfa41a283dc39d079941e645c87f191561fc283bc057045540ae02b902aa0bf01a482f5071821241c241fc83f10061dc23b7c7c510b61dba83ac2d70609410e0498109055e410a839c899101141c61578302a0df0b5c124471d8e3a41b63908897115622a23dfc8890f7d41ae226857c8e3f1bf4298871ea01b0b5c80650698e121c72833c02d003208aa832c8b9109b22ac426506385ea0f3244cc89b11311dee3bd80d0908722ac42150618e060c34190505f821a40d27fbc5c90fb11fbe7fb87eea0bb0c3418f505b83a20f1a82cc64f1f05415e18883a506dd415637e830d06de1fbc45b88950e39414e27d80eea0a3141c2ea504d8e06413280bc06b03aa405a826c30d2099413e13980d120421f027e4c04d1f911ede44987b68ec3224c3b047d980c61f62826c31f1fd20dba825c8b70fdd1da645287689f0f1b8c3908f87111941263ad873ea08f1bf43ad9000a08b3dc4435504380a602f281cc08f00ca07ec81c827320831ed4818c8a50f811eee81887b68f67019481c47518376065c06880a50e9f1dcc45187668e93208406887510ef908763d987bb0e921d3c3ae881f0439206e3bb80d08e9b03443b987770e921d343ae881b043b087403d503f81a210f43bb903d9126206a81dc7bb10b6207a81cc1fb047540de1f984429f4701347d147d5914a1f5281ac04b00f940ce04c84f501dd1e0e4498782a063224c3bb47d981a21ddc3a6878302a91dfe3a787d8843b001421e421991461dfa10ac215043a086456a502f85c601b419d82488f3321fc3cc501ba0361eca816c053205707f4115502991461eca3cac8a50f29205e4518816a04f03443bb874d103610ea812c0d120471e54810c8a50ee920a63cc887f1051063604a818ca03f041c03e501d823a05723c2c78510fe1ee280dc8a30eb940663a787baa02f0cf40ae422f8f7603443a7877a844f089c00d822ea02b11fc0414191812a0642809c1fb047106460928190a0230be406887d311461dca807c0d701b20f1a806c1fd0491020e0348082a01715740a448878d9a1d563aa88869fa33dcc38d407f809e01fa45ac73d0eb722d43ad88a7914e1c827bbc09503210f063848f76877f0f0407483be8fdb14443348fd08eb31d643f64fe99fd21fba3abc20704121be238fc54d108e1c7c3ab889ea01307942ee500781621372802c16f0339400e44a875b116a4006384873e9fff225c3eec8ab0fb91d4e44c875310120f327fec2e907993fb639085df1fda22a27fdc6d90e7d3fe67d780329fef1d6c4024ff58e221cfa7f9c1ed079d1f9e45b87e69fe3176c7f7c8431fdb22ac43047df8fbe0f3c3a988089fd722d47f4c8b70fb53f9e1908fb18e423ec43ef4fe588a2102a7f1c6fd0e3d3f863d1884591362112425c84b116e1e7a3c7c7570f1d08a602b82289fbf22dc4254fdd8ea61fac1984fdb8f463f6644d87de9f1f1b9c7c74fd787261cda7eac2df05093f4e35185b30946135a7e8c71b1f9f176c296c8991136218a291c52301b614b27e6c711073e0cba2b9c5770ae604ba7e5c069021a01f27e4c0690912020a2f3c4010bcd3f1e08e81429f8b193432e8bf89f87050c016822a9f830e341c34fbf81ae036c2ea4fbd87221cda7ddc06f0e2a114a7dcc81d0c5721fc3c2462188a6188431586f89f6f038407380329f6b1bfc3068fb38e4221bc7d8c89b11593ebe10082030df13eb628380ee9f5716e426c4fa980d201f27d3c5b909b93e96572838d17213e8e034848701013e8627c852a9f3f01a424080809f3b145c40b88a3106d3e6e16d86b48bcf026427e84ac8bc7179c2f187369f2f02641fd8f969f3301a427b847108a501fe034810f08f601fa7cbc4c709ea12b27cac721079a22a445588069f271a9c3748f918b820e5439b4f8f87263e362e087369f17163c7c4c72110963e1e45b88a69f0b08141424f838dfa1c743038f81912e21b6455886c9eff0a747bec7210f9a22244574f7b8d4e16e439b4f798dfa1c2432286490c961aa47bbc71d1eeb1cf47b9c8951ee322dc45a4f6f825a062a7b6c6fd1ed71c3438f453d8a7614f40194f6986220e641b64f67840a0b741284f658d3212fa38dc6fd0e353d8e286851117e5) (ReplayFast.packedGroup 6 0x22642a686d91fc5470e0f685e0a383143c34c84c0a37b46f419051bf8282157a8dec6db1fc546ee28485daa373060c8dbc53f0b4d46d61c68736a36741cc1e751b185e60a828d7c13b034124163358904a35b09fc3464373914e0c348258372a35709fc1c051a9861a0dca8d2c091011646928d3d06d1fc5469628784c0a347023404591a183ce067a8cfc8991fc50dd618883a506e946762988594a0b70b7c1be905aa337019440f903d2032206c004823aa33316cc2d5519780aa02fa8cac769103137e607f80f301fa37e28c9c3f308c2464621e918fa17201ea7dcc06311523ee40aa421984321d9a8c6c19b0145462e16283cb0759462601e80fd04ca119c03d51878bea1a2a8c2c5bb036d460e02480be8ba3174429f85a4a303073c0928188a2ff1a9c26d517d8b3e3dba8bdc0db0bea441a8bcc2d9060545de0868f9f809e3e7a8bac1cf02b945ce29f85af0b9a16923b7c2c903f61dba8b8c0f9008612ec053516f8312063409685a4a2db1d7403d516b8e721b3a8b4c1110605459e01d807aa1bb17f486e46318c6218dc37c51658b7e1cda8b1c10d215712140424405832e42aa201c40508061be2811c08f0596408a8b0d01b0475457e16c83d922a9457627b8452a2b713e4242852aa2b305242df81b2a2af14c42c7515582220c128a9c369078d45462368452a29f1394411514d80d60754077514b87be1cda8a4c05b0865451e3518690a28b405c8a1c0191f5144de1e183c5071e44da8a0c2db05fd44fe16d8302a27b03b4292513b8b7a1cda89cc3c5226f0c4c1c3513585b20c12899c3b301dd080e101822aa2630b640ec90c0a25f07647d647af83ee09cc3d78222a25b1ad4895c5f50d2144a61f7843aa1c7075403590e2a24f427c21851258a0e441a891c34f068e1be27d6c2e71f5944862fa8644a1570a34855511f861a0db288ec4bb014943ee1e490faa237120404151198aba10c288bc31f0fba201c1e6511589ee1492889c60f0ced44461ed8736a21f412c453510d845a442e018842ea1e71a8c87951098f7a208421f510785ce1ad21acc1c302360d62882c0230449440e1b483bca20301ec80d9012a1ff14141fc8452a1fb01347d450fb864e0d7287cc61521ef0fbc21e50f58d4a0ad215bc1d520390ace15b8733056543ce11282030d2143c634b8866a1df0b9c1e150ed8d461cda875cfb30c1543a62eb8586a1cf042c26980c0a18b0fe421850c3828642f6016822ca16b1a9415c50ab808207dc3b7c0a30ede09ca853c721214720341e7509f87fe0ff437c47c385ce0f123d7c7af0f85425e3ad873aa0ab012c7d45039915a21942ed5037906a22b23dcc7b90c56055281ac71906b53fde38c835286b31e0c0aa435186a21bc41ac4fc3823605527b2c1cd1fed22de04590bc845f019411747bb80ca1eea459c70d20a91d4607a87508c4301bc310421d80ce0872138c08f04e122c607f90aa915f024485a48ab859e429a454c4eb206d229602b8fc2914701bc862489b80de430a449c4e3213d222604590a290ff0b2481c407b80c201ea304c6ff0c11182e37f860a8473019411c40a78116029a139c08f04e505de046817682f302340bc443f80ce10fa21ec0670879028e04580a2892b024424a443b80ce10ea221c067088511060338440847b019411e424180ca090211dc065047508fe032823e82ab018c0aa44938122124a24bc091092d029604580a490fb143c7b243238e060c8a190c70306410c9638183248aa31c042a8454f8e02153a2a6c7010a990c7e381831e84eb023c13a4499812212622a5c7010a95183637f860c8c0b1bfc30246078dfe181a43dc06b206921de44d887a8fd7226c3f5478d91361e32437c89b10dd219e45588a8905f22ac41747c991561f223d0c8ab0f411ebe44987ae9047228c84b474791461d1a407c8a310452036407880c8ff3203c3fc47e5901e1f923e8c80f0fa11e9e40787a68f23203c3c8486590ce2192429c86710a5211e4338846906b219c41a47a590ce1e92438c88910f920ce444883290bb2224438474b916e1d2a42dc8b710ed200e401885c902b200c40a47b190b61ec242cc87f10b11eae43f87aa802722940094813914a204a3d6c8a50f591c864598720915b22c439048a991521c82448c8af0e41223645687208dc72244371474b911a1b8a009c74b00251d1e3a38012a1cb0dac0e282cb0759404e032901282eb06ec0ba506f80da41ba82ec70320b93f5604b8fd4895b026425640c581260312060c09301810926036824884a301b4128424d80da0932125c06d0495093e036824e850b025c1424f85812e3e12229c06f08a50576035815c810b01a404240bf812602fa05ec0930179030e04980c28abf1c142af408180d202027b7c0951edd062e04a818a831302540c4418f812a063a7d1c10f1f453d9e0368f66a1c70b9c82950e19f5e08b286fc28704494076035901c82eb023408c819502e943762fd8032a1b7134c29347cd8fc206be44487cc835b06bc39a81ac8fab0b1408083cb05f11f063ea87c0a1b31754400c53f0b550fa642d880087c70fa439483e29057200c41550d78ece1e4e4518792a1ab022c07b82930082028a869c2bb21a3042418250cf812a074c860477985ae0c0a068c0d10ef221fc42c85caa19b01347e550cb80d2013404050c98a06)) (q (ReplayFast.packedGroup 6 0x15406248c98132025c89548c585d21b32442c703253512466bf8f0d08b63c3a247c86f110909be1198f1684db1134322422d8cba19ac4814173921a19844ef409d813a26144ad870d11e61bf448d893720d9027e8b0807a813b02744bf88c909220d8c49988e7013e16e40b989cb24fe25220b9c97f11ce05bc49980990126005c04b8029012a1a8c4ef8fab0d2214742fa89a113ca19c43288957045a087c74f409f812602544d680a1013e25a44e5409f93be26b406f80dd012600ac00b927f137a10cc1e38417074a380a04ec49106c6257c49489ad24fe272c49988c50132024c0448017012e00a404a89df12ae08b410f8e9d1bd63be4777817102e6027c04e826d04de123a4b4c16f1bc124a607080d30132024c2de86a31251257e248893311920c444de870112be25a434d8099012e1a8c34885ef0bea3e1c38989e492e7194430249698132025429785312332272a4afc0e101a614a44af4963852637ca4afc363092227644d689bd0056005c28789df0866105c79d49258132025c34780e101be026404b912c91a3143436548c9892225ca371d22b0bb912461b1926b0132232424886e3124a23444b48963250e49dc37e8093012a05bc39087a712ce257c0508ddb0342057c0cf49678b7225224b1d27f12ce05bc04c8093002e025c04a8ea31bc20284146895f21e63a724a4c099012600ac00b86a325511b8e4bf8969129225fc4d9896906221c3437e89630e6217042da89a5138214c404c80970d2227442f784170dc6211c2a549638726024c0138017012a05240da49498e1a25fc1c98093012a16fc0da81311292245e95190608923232448b84909253136c95384d889234a3c24848cf8b821362248c36309221c3437e8093012e233c7f188970fba219c82e8299051e37ca248c8d10726124248bc363122e24944b1927f12ce05bc04a8f6a924b232438686fd1249245e46486fd122e1c34492cfe3112e1a6c43349218d521cf248bd277026e4712464c91711922482489ce1f1c32065c6e448c9922e0d8c93f8925122616fc2db88c902de24a2489d27f124a244c464816f0afe24a6464809512523dae0f28e9492271bf40498095072606d40988f6b12264aae44b87dd20c1248648983110dfa248409c83210fca22847b552a989b6136428e8430a54f108c29552a586424a8e3f288a11fc54a86303929f90ba1f82479d29311e54a46185813506414a26185832092ff0e4c0498095252124de34f897e89231bf493b8937251249ca247c48f0922408294ec6fd074a0f0294dcfb120b94a66896868ea52f225c3ee905ca52b1bf483692938cd61c6a948c5bb0365471637e88ad111a211c8e2528f872606b2946c6610c0d4a2e09c832122b24a12944c093012a04c409c81b50b7e258a93fc099012a16c493f5287a2e6259a942c5310a994a0e2a69281864245663f28848835b024c0138017012a45640d6527f8a7216aa30fc61f0df149f644887550d9549ee11582ba910f221c448526191222174302519389d2464a7eec017005208aa6f4c8910eaa1b3a6f1cde91bc5388625b854e86631c341984de9a4c238840cc8de89d2f3f7445d4de39bc63a5a70dc7e51c350cc61988fe324f31d6445052778d3e25b293ac52b09b149ce1868fe6a4e317142c8526f81320254400526d8e621ccc0d9526b804e03740ae526985d21b3a933c7551121472e8e5888ca4cb47cc2a552638e6a0faa38ec6fd0e39386e450871a9bc7386c0cd8de2a4c306540cb8dcaa4bf0b74102824aa4bb01540604aa3956a2aac2098aa2a4b71c0c3ee886705320c9292cc20b041a1be292bd1f7072a02fa92ac4e907e6110c8588498a4a70444294474780ca07d43a3515187f24542928c4ed07e61864221524f8c321102926c5b3236d492e16781cd10354926028810905520302923c1d106fa0622922c70f0e79490e7cb85a70ab217a42c3524185aa0c0a91fc697240d48f62988590a47712d42588dcca4730bcc7ca52378d9a1d5444e52358d261a8c256518f89c6117c8c78440a4671634249523180ae0522917c7990eda0292916d083014548ae43288aca453025c16f80eea44f1a8c346522585b20f12911c12b1eed488640383cea43f016c115521d80b600ca90dc5f70e2e1be283fc2fd07221a9c05982b88f830b0417c87c120fd48662788611087947ee27e91faa42f0df47ea442d8afe160c216430782120302180c30701b20c0290acfd91011484e1d78313070148461d28f6d1ee61cfa907c5c1017606da906d20b14f619845aa520b8cd6197453c520984663c2a903c5f10c0d481643288bca4071c2438f414d823e06220a3c14d0032051a4f1c697114d241648289e2a4030b7c1e251ff8e0222428fec10b0a5147ee2008452886b1a9439b442b8856007421a51f991221d5436851f7821603028fac30b0fca0c7a8f9c8471159276e2e285dc920b276c44b8904a3e31b7c30249db93b647be34b86fd10cd47b620b84c2a3d714e42af51e9873a0dc28f3c6991119479638c857ca3c71c641aa49058e12241438d51e186160e7c19851df894645ca8eec7f31fb241828edc27f1f8147662e185a6a3af0e5c1c151d58b66128c2d251d38f4a22b28e8c6bd0e75164e2e28592a39f211c44f8fe2a39b213c8e5c8450a9947263848fe2a38f21844318843238b) (ReplayFast.packedGroup 6 0x8400a87050292307a985c45500d601a46a384590cf23542889d30b2225274e748806d00d2274c693500b80de01ac01080150292155433b8ed38e2a15f2748ced308ce402c037806b260a3a42983c293014d3b4e037832d1da6402e22d832d00d6402c70781631c45402e4e9845f08b60cb422a806b26224c32461c5c3118601bc03587150afa155496d43f78afa1c641b1432d80420054805832c87eb01ac03481c1039634f2196c32d263a0fdc22a83f508c24c14983514b87c2452a983c0e701aa4c1a1fac06901ce03541fa531d87ee117c22e8069260a34da401c8030b954c6e0fa82388c371aac30d4d218d560e7c92243f79a420fda98cc38f03154c5e3f28324a62b1bdc378857ca6271c6c7ffcfff06414c3e0fd822e9cb7008400a8e5aa5634a7c30651918d46149a3d9c2c90f6534e607380d51a713b4e769806f00d6058c7445113804200540a1509ba00641a276ac38d031106ae06a80150355397602088b69cb70e540a143df87be455271ec253256138ce70d92889a731344293464783060c4c1c143298652274c3234d359d92117c7624d2d9da6117c76a4d218aba4b6a4e9c57f25b5230e22a86768c8f0ca432388c3260a274c4ea845501ce03540348d210cd236b422b852b1b69230e461864713aa19a40378069260a36c2690c4552135307644b87dd2511230e32389d286530ca41fbc06900de34c40358e1102c63892194c3290c8e11541fb92b908be230a4e9c07911f9230e46192bb1c65230e0368e3d04aa23f21fbc4550652116c22f857f07ee009472e43f78afe17940128e5a865301a469a864706510fd62958d32865b11542bf8024865301a422a85610ad20ca42bf85e51a66009472c432980d211544ea93011a664644271845d065a0fd488988c30652274a1fac0690206348a196c06b00d234840de8d22865301a469583f500da349c0358d21183a307c02f8329065a34e4184861e87eb01a40368d2701ca035416782c31a5a4234694432d903640f4221800f07ee0fd43ec832d261d0ca630c82d1103640f4221800f07ee0fd43ec832d06524c3e38d874b1129191e03485d70a22191c98793011a654c3e2eb86470a22115407380d500de01a4987852b1b5d36ae22c8daaa61f191c22a80e701aa14ac98752cfa59e3622987c0690a22115484d8dab08b219e46da53098b421752323c51108aa01ac323909b2612116c9879311a572058c7454751811a1d42987d09b261b039c06a852b1da94c2607380d500de4c242958ed8a6170e4c1b3530981ce0354037806b0a56058c74746478a22115407380d5260a191c23093078a56399a730c7dd0649191e288845501ce03540378e608c87191c37686429cc314ac730530588aa19e273fce7f02c63b0a981c45b1e754c0622a92b8835706ac05e4e6b80de01ac73581611c494bfe384873aa5fb128c34552fb8d4e02ec26e52f9873a400297bc38f07854bd61f98492a5e7225c978c7dd063d4bbe10d905ca5574aac83452ed9e6e3672975c7df20c1464603780691a6e117469840038022000c8c84edb80de01ac0348d5108ba3522748ce9102c63b6a974c06f00d235a422e8d629cb301bc974845f08ca3962974c06f00d24b7e69884571a5d4086035806925bd054e34a873682a3054c0a890209e6f117c2328f36a5cf1d7440b843aa32b46540524025804a005421852e582be35a2971c1390aa123b619588eca22f0c2c88b52e18fba201c783c2f507a53606037806d00d23604772cee504be3c1a96fce0d25be34ac03580691a8b057c6a252df80d638340348d5e9c1b4b7c0b181651c194b7e70f81611cd11ee63dc8240a5bb35340af8d32a5b7008400a8148a5b3058c7654d6780d601a46a78d6702be34d296bc6ab0e754b561cf8ff525a70f34968c80d117d4b3e1298d96a41f0e5490752cd8fba0c824c9c99303da261a709c16302ca384a965cfd910c54b261c583e69257084c10d892aa58f25e409c8938a2b301b40348e2b1c3a09746914e459c8a34a412e8e369dcf45648304d759dce09746ba52c582c63b12961c25904aa3bc2960c22f257f004422152bd84aa36d295dc015004608aa95cc0e701aa14aa93dc72f24f54ade2448084a56b3ea400d8248a5671a1c344863ea31706fc8c552b1858608ba10ec21d04754abe18992ad871a0e0a86bc0f9038e06642c6911d21ae49da954c5b5036d4a9e0fa92a385a208ea94dc0491f0d40560279014a51f141422952878d6217d431f528387f612b293bc119033205da2cfc59f1eed49ae3ab82489f1b0e3c7c652138b1a05e27e1c1c31f8510262a084090df147c606a80d307f6016401951c5859209028b0c0590aba10ca895c1a5029943ce0e481549f7b16cc24d85d09f0f041c0404f6ba36641a277cc11f1eed3a8e1c592129d3f3a7c09a8139148d3a7e507813716813a7674e88cb0272236274ec137026a24fa70cc89710da1812701c38b0e6d37ce29b8ddb8e321be24d2c69d134927663a18fbc93a3012c04149cb8dbe0c8a4dec6d90db64a0a4d9c5bb0bd926b629f85a523f615f24d2c4130cc618124d0c8830da126160d981b100a203024b4c4a309b5257e35080a112b7224441984c492933f6443791f1064124de2e2858e925340dc43e491b872a1a9c05d82b8921b1a7c10b82ef054923ce1cf83ce91cf))) (q (q (ReplayFast.packedGroup 6 0x1c146f9524f89e2493a88ec0f92239463601f918c84e30b2c13852e389d222ba454c06711510f0637e83c09b2716d46c94d3d83a634f26aac1d31aa906ae01f81aaa47f170497d4779821a1de28dcc64d247d46961cf8ff4a2fb07643e151758b6a46e28a2c12522e940de086914491470434451488981e622222cfc1d30b3d3e160e9917c9deb0b747c240038c32000a6c9c1830b5135ce0c185a70dee0e1a4dfc08d011e46a2493c50705c203ba418c8311ae6096477a483184a609546c944c18a1e176a14fc29f0e061a5481b86a5053e20c42e193010e061a54048808b234a130c49389bf098226d448f89bb261619746a749bf8d2a4c048d2857f124d26c60f1819e8983105c2604831853e4c0434a8831124e469441987030d2a2242418c831053d265e10f82a290634c0434a857f136226fc260c0910116160c4cb850d08221304418884525c526fe98087030d2a02440458417206e130a4d8d3010e621c9434a80910116023c352891f136a087c15187cf106a130428485ec924f4c0439886950122022c04786a5124e273c10f82a30f961f1c3e78fd91fbe20d4261840d082e26c44df855f02620c924dfc08d012214bc29c8595137d4c2e048808b011e3df415086c1112220cc26053099efa0a82980d3010d46269a980d3090d4a4c02984c695011e022c10f82a3260b1f443818720a6031a8c48e52e986260d4a946c21b25190a7e14f86a512220bc4475429f92aa23ac33586950116023c38486a51222252c10b829f0f96226438d52db913241a295cc653042e1a7c90352a385ae093a93bc1fd0499495e005843aa4871a5c30252358dea1912915d2350d19471607e8002a3231bdc1ab443f87de10fa10ec2890fa9000e001821ca307141c0ec85d4a22707ec8e2510580ae052a7d6c65f1f59195e32f86570cd230625f3c45f1b192a9e5f386550cd62a9a5f3caa90cb22f9a86dc10d0609435e6b48d5102be34da805c7190aee0d5a7e8cfad17ca19ac5524fad8cda19a45634aa1882e10545504bf9980e105c5fc4f87891e1b322cfc12d0b3d3b9603481071f593b6e02484871f0d3a4608391829cd714e42d34e1983a605322fcc5f90065353e3848fd10e7535361e383c507160e1a6a5c627251d34be77282591a5d34f627f93089a771a8c2fd84a10d15279e4f38d3b13f2086c4fe4d3b8426085c50749e793ce27d410f89e89a73047419c815c9a371c5431f4d1383aa0f12688c27f0569274e16b824a9053015405e479387de138c8b8876b0bd340f421d4553821a4ada1fac69d0c0906a638585f11c321c6a02fc6192545009602f806b004a274c22a81a908be118495c86791d250bfe2e081b6835301a4012806b00be11549808edb1a99017e01289d300be06a4230806b08aa059433c8e708353402c2f2806b00d200944e9805f08aa308469e8d4f07ea34e42f581a91a260bfc68841a989de01ac03480d5002a39ac92b81a91a8e12bc2668d3b07de352c08c81950b1a124c414817685ff01ac0348025201630844e98d390bd617946a783f51a7a17a402f845501c6008401f80f50cf2354422c8d4705fe0a1c1ca838d231a3a740c487670aa634ec3c9924324ee16346a542ff80d20094035806d1a82274c30a84ef18423a4407280d51a3634fc71e82ff1a8534e622a8d392615402e035802500d2402c6a684551db719e476d500b804a274c230806b08be4c147494d618b7a157a012c05f02c2009402f89d308aa01a40af8d6108b219e486b4f578a62152a012cf5700be402c22a8161004a039c06a80690afe14ac6b250d780d235a2805c15f00bd3d6639d8f731fc53d5e02f815f1ead38f60fa8e3c9eaf274c22f930525d13bce91585e09aab16840c54d178dd21b942be45eb8bd217ac39b4d13811a022c04780e501c601a401080231aaa344c68b8377050a0e540c44d55811a024406a8069002a06a492b84cd1aa93b56432880a9d23017c09890209cd7039c06a90da9cb741cc8344e5985e60f4a6c6cd8d08ca119c7ae4d8d9eae11a47ac4d5388ce33ca4e9c05f13a6354c0988e6a9ac71a5c3904d5380be05944e94d318b6613620d4c0e301aa008400a81a91daa02f2697c2551de5346e00a910485ff452c17f49d380de01a402f806b118735240af8d628357066c0d543f7811e07ec00941ab81ea0292022c04521ad017e22a80e701aa017c29581aa865b16f429b855e83573a44196806f00d206ac6ce8d9b08ae367a194cd611aca115c6b141ab8652170c0358e91065a396402f845500de161c2aa83f680bf3a44196832900de01a402f8d6300d235840348d2308b2230c6b4405f93a63a44196832908aa01bc03481c11a5e30b46958d9d1b3613bc22b83ef1b3e17a4698805f1a3606ac72d405f8ee2039c06a806900be008404580f500861df416782c90a4e36646c684af014a064c0cb92471aa534c6034806f1b3a13bc07380e51042110c30786190d6a3692697ce91065a0ca422a806f00d24c3498e8d2f1b5234c48898db10b86402a72dc5eb25b61cda0d5ce5b0355444e034806f08c636bc2f584552322444c39b519181ce03548c84d2f8afe34ba96dc0e701aa13542934d2f865a3a4422a806925b634bc22c86791a6d4c7601080150bd216dc2dd81451cb14c4622b8d4c9b5711746d54e5980d23964699530d80d2) (ReplayFast.packedGroup 6 0x105ca465499842e2ac2a4bc5cd22e9525600d8148a92750fc4535491873e523e3ad931ea91b10545ea548b8a42146c0774fe588423f922fcc7150df217de2fb85f8a91310842af510d80b64432a43c6e10b2152162989001912e22544268f7120021642a41c6ff2651400e3849002a9031a7c37f821f111a517e4378fd9064a0c7c09886df28be157aa3fc3971fe951f62a085f7270951ee2e2927120ca3fd2a3cc2ef158d20fe41f8516a8ef1bd468d5475901e1d9a53fc66514fd51ce1cf8b78a8e302dc17f546f90de46e2a36c1311fcd51ae1859366a8d305ac0d8546790de218a85ec0572179519636c8590a8c70bd433086cca8c3219c4038e58a8bf10343054feba34a3fac9d8545d9fe6516e90a8320a8b34ec41098aa4a8af084c5575455827250a2439c4171eae21cc30654538a1a12faa28c1b10366513e0288148a89b0b94935544b86164a2a7bacf751fc551260758524a88f03ac29454238d3619543559422888f1504223840aa88b0bc436654438a821be2a20c48d233937a61798de8a87f3f7c2c8543d83da1b8aa1dcff11ead50e642788451ead50de02a81b4a4030e1c9008382a86b04e47f3543390ce22e43a054318b8645d2a17c89d10e21872a16c5090b86176aa15c139250909b638a826ca8530c2c7f35427889a346a8e7c411239e3d5a7e7cfcf1fc53e267c4923ca81b0ebca0652718a6249c2a12c7110e79508e1789408853b0bc414e542185de0f3293ac0930132034c0709274803f025400f941aa83f505c1c053bd8a1e4ef2a0ec50f0d9541b637e906ca8370e0c1c28097282d506604a80970709505e18c831b00653f9e3818fe6a82b102c019541387021a1437c54118a1e40e2a07c70925494c2e9858590a81b1c6497453698a5e1b849b452d3a5a61cf2a05c213063d502691b9068a80f1aac32a86caa80b4d7c1cf92d2a6d34da42af540382d61652a00c21327614e463869390a7ff201c1e953fd83ce4fb40d153fb843e3ed29fcc29306493e0e3848f82a7ef079437153f582d64eaa7c1d0691f06225c36f92f0a7e7171482453f183ce17729f7c1e503394fb638191d294cb087c10d8a648fbf04d40f187dea7d73f644e553e9843e086c53553e780f205a2637c6fd18dd469e37e91a6a7cb142c2ed53e382624dfa99bc1e7266d4f8637a8380a7bf0c4c6f953dd80b210ba983c6fd260d31be9c8888d0db631ba9edc21315814a869508324a7b30c4c1dc8380a7af079c47953d58b6214e48ebc05b00ae157a800d00102d6475a8fac70323e94f4e1cf8f94a7a31c0c43347538ea61c6a9e7c69f10cd445e10d911694bf087c10d8a5ea00f170480353cb8fca4f2a9e6c53124c94f2e36d831ea79304e49aa53c78dca1b9c31f5139831644e41c253c584262ad297dc10d25f54a06940855090b7216c44a50598be21c2c82c53c3872e3ff29e0d29f06494efe3849390a77b07b477953bb8b461be2932c70124c94e1e9c38f6ca77305ac0ce53b784260c92327c70b0c9d4ed602980c4a767087c9d8c30b063d35ce2da838f1ae54c5e98b8720a75f087c19251f5a3ea1c829d6c50101dd4eae1c58313075e0e0a151cf7d05454ea609d9354a74f014c05f53a586164e529d1c1e7214d4e861cf90a6a73f4a7c191539d85d20ad29aac9bd26a94e6e29f91e48fbf0e7c3ef43d18f4e20340f3838d1f820e040b5839723420f4404d82e905714e6608580bea72f04ec4de937ea72b084418f464f8c9e1c6a9c9d30b0a9d4e4638191a6a3e747cc2a850a3a14622fa89cc18b22714e3e18983bb07014e36384870f18314e2e1c081d103154e267d98606a70f0c2c97953858e2a1be29c1c4f50a554e060b78a3ca6ff4d1c7f1537d83ca3bca9bdc1e514694de607583c483531a5c0d451bf83c64dd28cfc5bd085246fa3f9c7f30e12467a9bbc6fd0dfe2d524cec0251339261e0128986a6eb0e7c99153738dfa1c0c4a9537185be4dbe0e883c29dab3b541e9536d82d646a2994c69726514dae017801d02914da60988320a6cf04e419053658e124d829b1c5410065421e8438fe2a6c304e438f535f8e220e7c39e535d826205ac0da535b8e2a1922939c70324e521ce4238872a6b305bc50752db8caa4b5c96d88baa6af073c092818aa6ab3f8c9a9c897261b1f74421930c8fbf1f7c94453518cba1b329a7c1e703454d368e981a2a69747cc2a752d78e1e4b5a9a4c2530c394d1e7308896a68b14c449b534380660c6c9a0c5430df14cfe3798159025d4cf62a1812ea677171484d5339a42a0f4a99bc3d320e61c6a99acfd9109d4cce00e822aa6630bf415e532f8bc214b629690689fd346a47f4905ca007400c7f1532d873a2eca995cf71263d4ca632e906ca64f016c26e451f8a3e4c9621284dc983b30747b64fff861604ec7ff8f6ca64746cc7b64c6f9fb20c82632cc6f18ca1ce463953218dfa1c045a2531f8d56491298ec39d209924ee012893a9c9f393470f85d91c9d41e683c873ca61b1534985c6e106414c1e38491a6a0db41b483452118e224842811c1c5204506a632781a8a4f71cac93d461b8e1e186a137c65b04dd492e032924aa31f03fc8c74fb983963ee2946c69725192f9e2848be69dcb024c7724d118d4a3442980c041260d0fde03283f6a5f70b5c95a4dab88c236aa909c1c7242525a62d989689be7)) (q (ReplayFast.packedGroup 6 0x20543b850ab821e42aa51dc04d045528e651d85c514714a9610282dd049141d608690749f8f012c7e3529d80960522922d19b087a48260058011045d47f616d90a11f35474627984e70bb50cce0318065066547162519198a2db0b9412750bf9fb64012822c4ff09593fce5d683a516fd3fb62de84dc9eb70edc1f14e9789561692741d31f208a46e2737c10509ca4042735c05b111d398e26691fc9cab218445c91d10bb538fe30c86131e8938ee16191c49c531c4474b8ff49c2b0e3c1c186eb1c171a8c7c64e09834a062a3bbc0610eed359e087806903b242fa4f0c4e907e610ea4dcc285041a1a2a4dbc1251aa926460e58154930f05940b18e0a92f3143c7f648e991d2201a4b7c5b11cd5258607e807a8e8f09543a3439b87360f32494c5f5235923b60358d6711da38a40b18e1491db05840b28e6e846b1a64494415182a215a438387190e2a26744f08581046905460a88021002a23b44c387190b020d840a4902091db1c6438388fd1fc62284406815100da01ac03481ed1fe60f4c1b08d5f1d7239a412c88ec929f3a0c96c8da0927f060c49cc38f070524d6246868a91d31fc430b48c182764a2230bc30d06dd0cbe188832e8a6705ac82b423788b63d6a0d4c5bf1fad05460a881a90b0226720d4c1510e2a00940d48581133506a638c8151046e0094383858112ba0c2c0d48533065a04c4952453382a200942c089910d32054438c82370b0200949c8895c8353160420680250352265211bc5811275054638a87190e0e15a40a889e1046b254c4b7830b11fa26e49b9806f00da01ac0108015029204e411a8237138e45d4471928903ca1f6c7048e251c3a3dc430c832b248908de09c85c5285614c471f8e630c2e210211ac96f01ca038c037806d13020f1c83083a50fb638ec72a8f710c3249120a8c5690e2a1c6438386f111fa0394071806d12c224d449f894f1fc6225c44f88430f1e21940a88393046a0f1c49c83a511d20d8c9044235a2ea250c2e2948482a3008400a814911fa24fc460806d1d3a232c2a685512012079429985c70bc2059c0b48e1d007a03fc11b823502a1258638c8979279225824bcc7070e2a25e47f188970fba51ac4db497986161c1c47e8fe3112a3dc444b87dd0ad219548b686ab25ae4a742e28979135e45d474e9288a2db1c1c6cecfe3112e1f749b349d582c24b924e6c06d00d61bd43768356928f35fc30c8d9c8e8f00ec3a3916c91fb23f44a389cd04361a5c4ea866b1f0546ae1c691aaa95746b413f93e0a35b1a948d654a58c76536a8bfc0bb22fd4ffe2da94a493671d0c4d94ee583b23b92688c38d1a214c0607b930092d31a8c4b4518d81ea4632706c5af1c194fe62da94aaa6ef1c0c9bb415180c6054281dc61924a240ec11f5339852e4fe292dd33920c10a5e14b925b27fd4fe6433888d100e3f649fc83d2a79f1bfc9e751f38e0247caa9bc2fd05f603baa9ac04b010154ce17a8f94aa6304ec830552fa00a3f6c83051b3a3661c6aa96c30d2a5704d49524fe18a6204dc2a68fe12009516ea2d94f0aa5317147fa55279d460ebc15383e6a66302bc9985525809e020aa91c68d1dea1922a90c0930132136aa8fc095013216aa8aed1fb22ba135aa8ed4dd29c9546e37786f1025d0d661ac8796803f0e3c04a809701ba037c89b801ea97b16d4a5e4d4382ca057c6a155198c721be2a8bc39323095456298854ea97b52f42d585d103a603baa89c4f50a49544638b8644aa1f06dc0d9811f2461543618b8f76aa1700cc0bf941aaa1351242ea54438e32510aa1cd439268938362e691b69a8b38346af8d451a55541e18694feaa0b3dc4369873ea68309ac88f4f238e2a4d02777c095012e0e1a394c729036d258e79189631ddd223e04c888eaa07175469e950183b20e0aa7fc39d06dd53f61b38352a9570604a554ddb8a7e376aa7dd0d90b5153e616a82db0d19512606b9448a23b010c88e54f783a23dda447c3fb0065101e20384ac8b171fc4447858b06dd4c863819320a9eb0b8c12554f38e224782a78c39d079d34d669a8d5ea9df05f42d348f7804a4b0c47b54d98076463aa64c71729ba1be2a61d4c329b14b0ea648d6f25863b8aa76c21320b953ae5e0839d174d53a61ab81290df1539e22e84691b39539638c9340a9bb0c54a6e54b180da0394a5850e780aa439aa71c3390df153862b885650df1535629f94bca9935354a6454df89f61492a6ec3170065536e172824a9eeb1c247ba4f598e123d62a6ccb91074a2da2a6bc1810b55535612f82531afd534e6d18f2d04b23c5aa68c7190a860c5c37c54cf9d9a368c0b18e84a99b170c6a750798176233a1b8c39d20f20dc21b9c70306e5532e1ce836ca9933c149618d8ea98f0c7484f54c580b20522a61c39f073a2d82a60c15b23c952fe09081230df11d2e3a58f0504ba363a8bfc5c122fd52f62da85a4a977150420554b9a52e41a2a5bc11f036552d61ce931ea96714348fc54b180d6038c1e18350a95f1a6439054ad815e06caa55c5470b4d47e634c91f88e97096c1328d7e8c2f185c3a55133876244caa54c17b0709529e35285bb13b14ac61ca80af05fa0ae2950c21f25413a2e38a86409d134ac418f4d479d16351c22f8e88a94b060c2d554a381b2035c1e254a19602087c5ab549fa9322baaa4ec5c31365526e1cf83cca91b) (q (ReplayFast.packedGroup 6 0x1b046e955fb8d92371aafcc0ff00f557de0df8dbeabeb0d046e455af89e21102abec33b1b914c3e047930e9f473e8c35f8dd69acf096c12982591bae370468786c11f46374a04fc4e909c637446e980991acd0006309957d0002002404f49b7837206f40dd8dbb1b7a04942d089b71eee0e3c17f51779b7e06ec8a28dbca06f40dc6eb8257219a370281bd5d908ee373c8bb8dcd021a023c16880650c3213c41f78dbf1b9240dc6e5808508aa121c21e95af1ba557ce30c83ef09e2110aaf8d1dd0c2d187e312861e88db11b46a555ef872a02bc0db5421a8424854a0549138332244a996d32d17a157b6af68b67074a2e3aaf6c39f073a2d7a2b1c56d0ac61be2af5ccad195212ec6214a49871a2922af4cbc1146e04ec597457b8af61be2567c4dd00ba17040a349fba9ba478a4fccacf13f604e44fc4acf826a04dc56754ef8b6a53baaf3c5c109ad39fe73f8d9a9ccb579c73284b71ba5579e25d84b11ba1579639687230e0a578e2f68586986b30c4ac08c34abc340c413855df86ce312aae0c0510295560602a870507f65602abec2d104ba1dcaaa0c36718c51d1e1f98746a9f753ec309861519fd53ee66286111979534e1b391e2a39b0d9c6164ded86be33a268fc0552af9346668c8efb1e2e09546d14d199a32097412b8d6e9a333b8c1318d7e94933f040e883809423292409c8a109a2b347c6f68d1904b634526f6c25d04ca37b268fcdfb2a82347a3a5c74b29a53bae0e9859903193b862a58f710db21cea6bdc25704ba35ea76acead04ba3562722c26304ae356a54dc6f50d0a35324f9c531239a163a4f5c9f303da07944f549f39536078c4f94d6b8baa53ec0774d379c8a35ac69b82591c8135b609581889ad7570412d8d2684c33bac1308ee11ad63bac1308ee11ad935f6087953494df29bc52f8a9c84c33bac130826304ae35f26b5c25b1ad517760f68ed50bb957760f6945aabb7117c22b8dac810f043404355d9821a0212aebc01b006210c2aeac5372709574e37e8f94aba3143c2f055cf82763f9aae6c1e3115a1e940ce55cb8a6204dc2a655c9812602542df953e845b04d46374173845a05caae3c70911695716186928a91e723cc8d255c38126025c85a54fb81c2037404c809529f5570612e82651c6d56fe1c58eeeab7b1a944644f918d4e3e4291cc69b247156ee76081631cf9516e186945a9b1b192c2308d8c9dc3097413282631dc156e681e89e0ab6f0c4c77755b5812e0254ad9c3131f8148d63789234ab6337043008dccab5f2084aa755ad812e025485bc38b070922a645490b7242556ae219848aab5314fc2d653478cca086c9a39068a33300c4017831c9a8700bc2a291991a861692ad3c38d05520b641c381d101dd5476332951cab4b060ca9f449b8d4e0beca9b948b09363eaaad1c27f071a3444ad0c2bb021202faacfc30f02660c82474c39d11d253c29a8c69726a14bc661d92f11a0d567686683eaab370b9c346527ba4f62d12ac5c45f08ca562aaccc5c323a93e067c091b8ab17562c67e52f188be33f293dc417167502769528e8a80531bac3978029012e005c0498eef24f60272304d2f10dbe1822acbc0ff01fa334a11ec1f504aa08f29edc67919d1386e3868e1b27612b4e85c844094ef29dc5a7821715a5299653293db15f1565610d89f6ab271b7c18f559183064eaa7c1c6971f05563e266810b09ea149aac6c27f1d45562e67b805b2af9562616882c319ad561e0fa9585858608eaac1c0110475204640b8810ab03133c219557f8e1a46ca862c04f218955f638290c4aaf719745eb5579949604e450955778c9a301aabac69d12b555ce09c8b56aae31134562556f8e2e0d6a745ce8b26b6113433c556d8e220e9445a54138d4a4e762fa868c9f0b086ca5c4f359e2e3a141958f3486ff0dfc7c294129ed30e647b483cd04d64e72ab5c48d230d4596382839522c955a68cc95679c32169213dc27b1f81442e00d910aaacb01440625563889a18faa8ec21b1f055406a8e80329b27128c6c95279874a1c3432d832f24f241a2967c1d32a013bde29f8406865f08cc1974eeb9dd64b3c6bc4eeb9dd6096412a8ef69dd73bac12f8f08aac3018403180671a913cce27184e71e65557e2ec81f0aabb0b04863555b8aca49aaaacc0310052008c00d838f283d555e38285b10e6d554e2e292fea7770e94188836c9bc34eec1c345f38e1a4a4a0ccd55303323782207c293002200143da87690f5a4c0411186970be6103c93055558b7e157a755c1bb038206fc755555383363782001c4f100055546079807aaa9f06fc081877caa9b553477d8f2d04a63c5aaa6d54d04c2095c782554d9de2096c77154658b8a3dc47ef94650e754b4620983f491e74b44479554b8e02219aaa4d1210d69550e00e80809bc3379c0ca8de08333066474a4ac5958a550c563864d1591551e5638a7b043e29aaaa2c213042e2d52562c66b0cba19545624acb95962c3c1098ad89597086c10b8acaaa87198432c8c18aa8309646f84343849e092c1a18756aa7f0e4c0d9516f83a20df48b7553d840a18a4125553b8b12062aa9cc6230df1531e1f984e90879521634d869715cd51ae06b80eb0a4d4b9600c92e4a6e70c441b75367a15e3a8c1b14d4383a606224c3c9871a8634a2972c02f085d4b66018802f298d20560af8dc88ee3) (ReplayFast.packedGroup 6 0x75e2438111010906e616d90528197183c33940c9821e021203ed0192225000603e8d0f000211540eb407d800203246e9823f1b9e03ac23284691b9a375c8a8862704123762000c0c91ba600042728dd5047e159c6e740018192374c2f580010ee6343c06580c91ba617ac11f8dcf00fa370c0dc80d708ea432caec8dc11c7a371a065c0c91ba617ac03e8dc3011a032c6de81cf03a236ec0048dca8ee736fc3b9808d1b7a073c52e47738192374c2f5800100fa370c0dc8c3f1bae09747dd8772987f08fc6e782091bb2189c23986768bd7040c6df40018c1e08fc6e780011a1e11d42f547d38a2e20e441284948bd708fc6e780eb01ae550c22940018c1e08fc6e7807d1b8606e407585eb0002114c8fd83f91ba23734048803d0eee097433c8dd68bd701f47dd8dc2800308fc6e7807d1b8606e4239846b1bae373412e8001007a37643bb847b811e0244b138dc488e300f46e6423f80fa370c11f8dbb03aa372c16781b9039e36f404680c91ba636fc081806508f6343c22f84e3103640f407580e908e111ee23d81d6898f115c894447b8192374c271823f1b76073c6de808d037201f46e180651b7e040c0ea8dcb059e206c81e80eb01d21154238c441249e183c35a8dd887bf1154244847f1bae43e46e6423f8192374c6df810309c601f46e180650372035c0b18d0f07be372c0e88dbd011a08fc238881b207a110422a808488e308fc0648dd31b7e0f7c6e581d91baa1764271810302c6343c03e8dc305a20b241618dd91b8a371c238845508fe11046e6903d1076145c3438e6488e336fc0b195d91a1d08fe6df81631a1e01f46e180d7047d0f7e0648dd31b7e138c08181631a1e01f46e180d7059e002411fc615256e375a064c23f1b8e03248b18d0e847f0f7c6eb80c91a1e36fc03e8dc30372096c1618101098e1154238847b1b9e373430a83ef248a442411f44c78192075c68743df8192343c24381d781ae0212064c4c72c2236ec6df80fb039e36f404681d71baa01f46e182cf0192375c2848065037230fc62082091bb237242b78dcf09de208c3e983df1b8e09643ea869b24f90f7e241946b01d6035c29580e907be44fc35385ea81930324216c0fb1b7d0326064807d1b8609740dc842d1b9e185423092451f770b3c263d5831b9510b603e8dc304ba58846ea80c9037210b46e880912b06372c92587b7098e15bc6dd44c7859e0cac11c800d0fb110b6237842c800309741688000885b100403e8dc304ba192c07591fb1f76183c2168dcd007a119c03d875d20521ecc6e285f50d0e1902216c0eb01ae10b2064c07d1b86097407580d72c4237542758dd1019211542338dcd085b131c29340c9ac4a376406496211baa13bc6e792b50eba13ac6e8840100f600d401e846f1b9a131c2169448847f033c03e8dc30c2a13bc11f8dd503ae07646dd832b1b954ad6814807d1b864ad430787b31b8a556c0eb8dd509d6589e3438dd0a56b4ad46ea962183ae556aac1c1d52ab729746df52b589d6374423791fa8c7304046df407d80fa18e468795f5256918e603e80e9188208246ec8dc90682093c31c955a80fb560c06b92b7256a01f4b105623aafa372a03ec0d700f9560eac18dd90412343aac1cdbb01d2560c12582490c52584cb10cdd72432371c85587b8ab07035c00d8fa91b7e343c52ec1631b750ace6e28dc11b8e0acc1448a5ca56b035c07492b49a370c0c6e342099b7e08246eb80e91882058c6dd8dc91a36370c1a0824f049218b42b287569a3758940b18dbb0ade373c07d81b900c207546e582d3039e36f4046881b0f6e40f468d924f088601e4ac14d1b8c325882104cdc92c4a192c35480e92c46370cb088dbb0682092412782090ade346ab12c4f109e6373c2b38dd4ac47097416881b92c2236ec6df80fb00021184b10c56f1b9d585e0058dc50886183c92f55b1864e0922959c0ff0eed486608682d704963ea438b8dbb1b7e585c6eb8035009a013cad88dc90676372c8558dcd1bae374c2318dbf0206018c086808508ea373c27183ef2432206481e88132c06106c6e292b31cc9587e27083f109293e6623895431f3158763de8821087d586e2388dd28f731b246e940098392018c195800710361f643db800d0481001e00380090f711d263078455089a373c0338748ac330afc16b82d91b86372c0fd832b04821e147e15617837a06fc6dd834b1b9557eeafd8dd2a037406c03d561582c6343ab09cd0f2c23058c6df560f85c63104016812b2c1e1be4a72871504a1583e01682e30c6655f4128560d88ee0212b05c0170132034c0b98dd11bae02042438dd308ee209c6e7560980d204340775607837e0b1441156059b7a0da40c45603811e0b2c40d5601a03608fa859c2c30592371c8598dc4a43b427c90e5219887a486430786151bb2370c03e94daab731b246eb4827abfe040c1f9806709c202442a98dc72a7a56e4413881b037206fc0e081bd0376372c6ea8dbb1b7a13843608dd9093216249ab819123060e3c8c2553d857e0b0416182c71b8a370ca9e8dd8abff115c6e6804f08aa020aaf0c6c11b8d41d610281fd0566374c2718067050e36fc081907507220aec39881b72bc257de1ec8dc8abc308146e2808f040e07cc0168dcb070257dc16581890eea57846de5075840a07f483a82b2813f13bc04f8dd4abfb))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c6e38dc50c7209649874503803211c46878475010512660088dbb0042009c00091310222372c856832b1b8511c6008955a88d706f46df44398f0a444a1f4d6092c250ace16b8275805a56c211cc0cd022a00b43ec81c5864e093203ac3172679017e3cd83e90f8a1e5c3db81fb065609c411c82ef21c9004606681151882049409381291b7a023400881c500be376416d82e705c20b946e38dcb1b8a370c31c836b00ca01d46e785771baa42cc6e8921309d6409203ac01100be37641728dc305c237140fd801901b20b6c6e38275024a36f41738dcb06d6049c1c481c5022a00b4159807502f21e6c3e2846a80eb006400880d900be37641728dc305b6371c13a82e11b8a01d40fd80cd04763ea468780650c7207140928dbd011a162424c875f0eea13a427184391ba2374c61f8f9708e11266008805f1bb20b6c1738127024a0b841c48dbd1b9637141b5801901b2371c1728dc304ea0acc0fd802d206211ae86f827084eb09647d48d0e80eb004402f8dd905ca370c0928dbd05ce372c1708dc506d607ec066916280bf09d43da801108d6371c16b8dc300ca04946de82d51b8a07ec0e2808d019a3f543ba84991b9e017c81b80751a1d1266008846b1b8e049416c8dcb024e15cc8294275824a36f4008846b1b8e0b646e582d51b8a0dac16b8dc303f6033413a446b8252049c0168c4108d6370c24c8dcf0c7a0564126449988d6370c31c84991a1e00b409381290a0637240928dbd024e04a4066802d06821d341264503988209946eb8dc90682093431695388933004406c914288d7359c31c856b1baa13cc23544978c72186471e8dc10d823e8c6e9446b838a01940928dbd011a033440d903d0ef640642b78dcf0c3208be95f805e838b049424c8dbc802336fc1178dd91faa04946de81bb045e376435585431b86033401380210002004407780f1092e373c0e28dd108d604a40938c41261e3714344857a892f08bc6ec846b004e0084000801101de03c42a18dc3024a36f404680cd0c3213c46df81bb23364b020e2c22f1bb213b401380210002004407780f1038a372c2a18dc300ca04946de808d024e033408a84971b9e05642b983c71baa0da40e390252425125e1178dd90a86370c30c8496845f004435a8c41000204940938129038a372c1178dd10c1e18c424b8dce845f1a0c343822f0df1125e23580270042000400880ef01e207146e585431b8604946de80cd022a13a424b856b1ba912660dd8dbe892f019404681c70f76431c19387991f7511ae01380210002004407781c51b96150c6e1846b1bb2359c6e38dc9067a0f64a51446b804e150c6e1801122a6375c09481271882187c35a422f869e3532008c011038a372c2a18dc3024a04a42f5908d1ba6376427c84f50b5a08bc235842d885a343a235cdbd0bd6374c27a8dd109f237542c684f71bb236fc0808dc708d6075c321446b9b8617ac6e984f71b9e186455e422f9ace371c8af8dc8802307146e580111b920cf48bb401189be036c0e28dcb0a86370c03281251b7a023406680190ef6206c3be9019207a20ac1178dd908d613f427a8dcf1ba6186424b801100be359c6e395f70609125e26f80db087a224c24b446b824a36f404680cd09be150c6e180650efa20ac117846a892f343c22a808088d737446ec84df011a0334032877d1056206c81e846b0b1a375428184f91b9e374c30c83f3087a143424a446b89be00bc00c8499092e0fcc1f884af1b9e3734235842e845f137c28285070a02373c6ea88af1ba107162a18dc300ca04946de808d019a0714117908d21f2137c28285070a021df46e78dd51ba220ac457c58d115d43e611781251b7a150c6e18129024e009c62090f90c1e187c6eb9153248a44fc6e25245819a07ec1b587b322c71ed413ad03104e9454e000825b04ba371cb048d0ea27f1a149c250f98d6a08ba859c6830af542360108027000203c42f580ef09f6374a117c021004e00046ec822f01e217ac0778dd309f2414a117cdd9024a36f40e285431b86019404680cd1faa206c81e908d1b9e1864af9924f0886373422a8011045e549403c8d0ea11b15dc829c7391ba93f56093812509e613c46ea85731b9d150eafa85428c7b18d431e86f88e9b31040678dd909e2183c04687150df2188c6eb846122ee1d32401cdd3021e584a319c02d0495033606686332c460c5c62082d3059637646e2868529c918ce06682bf0a8700b412443bd88be57fc68740cf8c665462066cdc3059237141678dcb077a0df4017802700420064a0b82d11bb200b46208685019a37542a193430af204ba066cdc3059237141688dd90d0e37441678dcb077a0df46de8369004236fc8298dd3019e033408a85d90b1a484c401879c877b370c1618dc70002009c15f908d059e372c01080ef059237141688dd9005a31047ea868505fa53441de508d9b860b246e282c31b8e0b3c6e582d11bb20afc0008c41211a0f1c1e183171b7e0f6434294e9069e20546dd508d85a237642808dd10a0a373c1f985071baa0b246e282cf1b96033c08a836906fa36f42c692130f3a20ac24c505385a2376400084fb21653eee8a992129ccb19cc5628dd6987f09644b04a5d8d7a12246eb48a38a0a000416d9609002e05cc4518dd68ee716242e5423f8c1e18546eb84890ced0826173810d2119) (ReplayFast.packedGroup 6 0x57404180db0aea0ce400e8620819b03346e6804f22350336271953d1b7e17ac22b83ef0ad637542ec8dc900ce36fc003800102ba405c1938dcb08760f2c40e903d0f561ffc40d81f1231602340c99604818f138c22b90f6813f138c0429015010603646e6801b08ae0fbc125860f087901f635e8dd680eb05742b2857129c5017e241867880230fe4236400b8d4a0af2004c1110371001e01780111b76140c6e7805f1b7a001c26f84ef09d2138c6ea8dd11ba616842568d3d1b7e14740649614800f36fc00480751bb211ec0038dd50016027c6e185031b9e00446dd8063019a00640de81631036343c81e81d680eb00446dd801900ea371c6df81631f96343a03ac5031b9e027c6e18619000e3754004800b002236ec0668d6708d601d2004c09f1b86140c6e780111b760334067807d038a376430c80091b960b6416f8dc71b8a359c36087b31ba61ef441092512be637447cb8dcc80fb03b404f8dc3000e37542818dcf002236ec08a80c70bd618e46e98dc709320b6c16a81551bb237143c3861900f9071604f8dc3002236ec066811505ce0b846e58dc503920cac85d40cf813e370c0038dd500be36f40088dbb019a04542d08dd10122033c0e28dd905ce372c0e490a4838b017c6de80071baa16846e88589013e370c2818dcf0c324952067c0ed000e37540088dbb022a031c2f586391ba6371c24c81550f0220940e2409f9b7e027c06782dd1b8a023c06682d71b8e18e40088dbb05c6372c0e4801902c6343c3a48082838b017c6de85031b9e16242d092e31ba1033e04f82d71b8e18e40088dbb05c6372c0e482dd1b8a023c11c409f800e375402f8dbd025a04ac0088dbb019a04540168c410016027c6ec80cf08f6094419387d90392583c6e5409f813e140c6e780111b76045401681c51a1e117c319860f088220743158249064e43ccb1141c580be36f40968011005e00640108027005a3104124824b2992188c90c95e0813f001c6ea80111b76008401380011ba613e46df80ef021e5852005c021004e000407885eb01de13e46e94007805a001c6e1809f05c656c40038dc3013e0b8c0088dbb0396140c6e7805f1b7a04b409580cd022a00b462089910f1220840e287d9011e02440058dc51ba2110c30782510d120d3437c41c5805a071204fc0071b8600b404f82090c72371c16b81c5838a183c12542099b9608242818dcf022a00446dd809f13221e244108783000e370c0e5805f1b7a04ac03180cd005a1f64b01800b1b8a110c16e860f23c60942104c5031b9e04540088dbb013e26443c488210f06001c6e181cb00c6033410487d92c06585a104c05f1b7a04b462086391b8e0b5c1a1860f0389027e0038dc3064e004428185c300be36f4096802d1da60932003c0111b76001c19582751b95001e04f8dc70a06373c1048dd90c3208bc0088dbb0396033408a81c5000e1f6213ac09f1b8e140c6e782091bb218641178001064e15cc6e4422f802236ec08a82d505b237146e5832b08722642104c47b1b7e027c6e382db211a00446dd81cb019a04543ec8163102a0cac68782091b95027e0088dbb0396140c6e78063019a006431c84711a1e027c6ec847b0efa20840ebc3df0105027e31c80111b76072c2818dcf019a18646b38075a3364824221405f80ea372c0eb8dc700be00442818dcf1b7608bc04f9612845f01d46e5802703ae371c02f8021000200440b5802f003208bc19383c7282e4cf2117c08d002236ec0e181d71b8e18e42bd407583ae01d46e341d783ae37640088dbb004e000416d908d07d2075c6ec80111b76070c04685031b9e018c06684df0a0213ec3be8dd11ba620841f983bd087501d602f863900ea370c0088dbb1156140c6e780111b76008401380010b59017e31c81d71bb201d46e180111b76070c2818dcf019a045400082e705c2372c6e2832b06d6017c316817909de138c2c48dd51ba6179482841d780ea370c0088dbb038602342818dcf019a186427881d7045e371c31c849704ea343c19585431b9508be0eb85031b9e01d46e18619002236ec16a96191b89075e2818dcf00ea370c30c80111b76045401080270002075c11780f10bd618e40e280ef1ba6371c19584f909ea372c6e48dd51ba20f6488188a8845f140c6e784f100ea370c30c80111b76070c0468063019a1dec3be901910420acc6e38d67045d0ace0088dbb00ea370c13a8dc90656372c0eb80010ae509d628186311b9d075e2818dcf09e201d46e18619002236ec0e1808d019a045419387d9038b140c6e780111b7604540108027000203c42f580ef1ba613e427a8dd51f72374203ac02d03ae01d431c89d31b8d01d60b581d700ea00b40e2862c80eb140c6e78011005a13c46ec82e500ea09420ebc02d03ae0b8cabe824883af09d46eb82b30bd618e46e98dc703ae10b2159cdcb04ea375c31186290566140c6e78dd90c6313c4316c0111b7602340e1857b822a03343ec42b38a06373c6ec84f1002236ec0e1808d00c6033408a802f005a0c9c1598dc70c720924952877501da37143ca836b02f21624915427582d6140c6e780111b76008401380010c9615ec17282750b5b137c271880301dd09d6008850302d6192c2bd82e5211a36ec0e1808d00c60334863862b04ea3f0a2bdd51b28ee18fc379812e8ae70f641e2454385b2)) (q (ReplayFast.packedGroup 6 0x34f4896905b022654dca4a921682270fac19d9511253a3614089459fa24a054c37386eb0e5635d46ad8d5d07860e4c0db82e703b2359c04a8507068a34f48288523225a060c82d859f13a2044a2cfc1d907b254dc33c8ef5201654421a2c7050e56047c0ec82e70a0e17347bb837d1ad244b20a9cd751ab60b9c0ec8d5d1ace054c1e3837b224a1c546bb415385ce07646ae8d6707860e4c0db811f075e53dc6ba8d5b02a644948bd8ddb068a159c91a415385ce07646ae8d6707860e4c0db811f075e53dc2e685a10b3e35d46ad80950d52170c892917b0c4e187c18a8d7b0c964a74a6289691b0a044c1cb815311023dc43a04d858906148a0a9c2e907ba054c3664d7b82821574a0a4d7585ce07646ae8d6707860e4c0db811f072e1aa400a8d750c9605242c08d7a9aeb4494173850700de01b438a954887870b9c0ec8d5d1ace0f0c1c7818302fe06dc8c18d75002a15fc0a44d7b878226726bacd7522492b3e56784ac9aeb356c8be81d905ce0f0c38c83131aea1cac6bbd17b0ac21be26bac2e703b235746b383c30306460c8be8507071e06dc1be817f062602542fa8df30d2235a4a4594c509b935a69b584ac9acf06cca9f92f69abb16d42dd91829ab707641738507225e48a404a91372a7e25fc2da90509ab341741928d4b826a04e45124d1b861a3a22687c62922d9310645c836f8fe22134a43836e954706240c781d30b492a865508aa3155d2d0e02c936b08612cf604d828b12c52a8e5518aa108222a92550caa1154528465088137026a2d0a55ec055224d2a9e3a18e0294bb13d42564a4589d648ca4e9c1b300a206c24e5c12326c526deab388009323474c80248f9823e062a462c051273122be02880be8caf195c55348ab8d464bf2454c031050a0b8469d48a38bfa11ea449c8931146357412a8eb69147097c1298d5a91273abc6ac82591d59209e02180f5032e48bc0bb481d809a020a40ac6610d361aac7c392b890071a9413f838d05751ffe43687dd1396181a3e6c69920d91ee63818f948f631ec47908f0104aa36e23d8cd7b1b16098c776479d8f3a1ec476a87b90bb235d23dccee904ba35da3d8ce4504c6095c6c385d91b091e763ce8eb51dfe176477e479d8f3a1ec412a8ebb0bb23c7a3d8cd690bb236da3ced2bd1e391e6e9d58ea3075e049492f835a8f2f105c1fa4795885235823c4c5f5003a006c3248249254a03b491547878e4e13723c2c1e3026a496a3c0c39503611d3634b951c8e9301e46d14729826a3f9a321d319070118e609b91ca8c6700bc00e81428c6304dc09c8a0c8c5b18b45228135167918b609b8139141518ae57d850f15d5188e04c806d05ca4eb2310c51d1f4d17ae34c869717d916b60e98f768af70c4ca864579a9b61a322bbc74307260f92003c06d000d15ce0888fa08a870c2ca9542a38d420284151450385361f3418f44999f62500224bc6a528260ad435488c489271a9413f8690890f00cc2fe828308f7128c8a344778b7e02dc21484da88e31c047c4446d8d4e41e2235c4e5039a208a221c1471a8910e608f8e08885b0e4c1f3400589ca03e425a858d02ee1e743cc882b0eda124c00280a487d31c9c39443df8206453a1dec055111d0dae35a85010d210d0e049838f06850d3608482a92481030e26680c2868702dca85432b893a0ace351918684eb133c92e407d81b20922003c1fd2439000603e8d0f2ab637240038001188201d42fa8e64847f00f423295f8847b07f490f4239a2260c9c1b14223a54a403415d420988be57e20ebc25503ea00ecafc82230f621d8a0e2c23d019f00ec80d409f8eae092a03ec1c50c1e075c03e82391b8d01f60eb81c50c1e033c6e7807d1bb2027c6eb817300d200041048dd309f601fc0778dcd05ca0b8422c83ef1b86371412d91090f65082604f95b8838b027c6eb81c5019e373c04f8dd70412370c30a807d1bb205cc03480010472371c364825b1ba613ec03f80ef1b9a0b8422c8dc52c3a1eca11cc0cf1b9e01f46ec809f1bae05cc6df80690002002416d81b91ba603bc6e885eb09c6117428383f31baa10f42ec903d1076145c91d822f809e3ea2104c0cf1b9e01f46ec809f1bae05cc034800105ca536c0eb80ef09f6374c83a86c91a35075e04f8dd7038b043408795fa819f027c6eb807d1bb2228c6e380cf021e1ee2067c07d1bb2228c6e38505013e375c0b98dbf00d2000407782bf05ca0b841738dc31b8a372c12d81fb019e183c11d87b70fae08746e086c92c36432a067c07d1bb2228c6e3809f1bae1ee40878f9880fb01f48558dd280fb027c03e40cd83fa28ea04fc1c51bb2027c6e784771a960074041409f838a37640678dc72a7a03246e985eb1b7e03346dd81bd00c6138c24495251f9237346e0845703ae206c81e809f018e08fc6e141d7811e23e46e282531b8618a492f41c5819e371c06495fc819f36fcb0581c5019e37620e2c0c91ba636fc00088a30372373c4138dd0819f57640648a5d1ba503360668dd30193121c06440cd9b7e001c0008c41019a07040df81bb1baa372c6de85770af2373c4138dd109fe26dc2d084ad1eee0dec20440cd819a36fc6e88827019e373a066c0cd1b8e36fcb058001037237640668dc7021a297404241b98a020b6cb0440cf819a371c086960c819b001c0008c41019a373c6e48477010a) (ReplayFast.packedGroup 6 0xe341ca872f0a7e46042be8735135a17d42b18d6d03a2035c1848391048e1fcc19b9377230202143ab81311a891d5e98388671fce201c5a88a13165e2e2459042198432029a333c72f173505361c68391072a14fc8c0857d029a160423a81471ce105361c6816b048e0534325866726ee1d5c123906c8eaf2c44590910f20ad199e1c8838d072a091c14387030ccd05361ca838d072205ac123828726ee0534333c667260e2f345d78a5503c623a2333c8a70e42412c40693070cce2d84a6186168ccf415c7d293d7145905361ca838d029a03a41c88757071a0e441ca83bf2302091c29f872f06be49ac98386669cfb0e649b9466796222ccc53d86671e69053629f87350b4a0e541c691810afa1cbc0a68d6d1cfa1be23abc757163d39f61c885f523f611d4738c3611a8938ae381813b265228b26b0d10f0c2d2e4e3558ed29713079ca784639826a18e43708fe696c70c34a1a4b5d8e061b8a4eace2b13aa39c2581c6f506a9091e1238b02962f394476681651b450d7634b8aae848f1cbc1c8838d072a0d7412385d3162e14fc8e28719230235b41b3835496b34a6ca9290ab09b92c5e29f85f5238a35b46ed4b03848e173434c83910b861a5c5f88aaf1dda2eea3f9c36706a114ce3f99506848f0e5439a82470d3214ca511cb4f141e079c5964a158e5e18f41ad475796aa2d3c5078b2d03ce3c02299c53f0b4a128c34b8e9f17ee2fa49aa8b3886bb091c1ca838d07220a1c3ab835d073a0e441c68395048e0efc39a904f06c2051c551435d87220d74597839106ba2c14143838d072a091c3ab8711074a1cd48018fe30b86225c8db87f10a650d761438391071a0e5412387570a7e1cd450a839116d20e541238147050e0e441c68757077e1cd4827835d074a2a8a50aca23142a4ea45b14a238e1a3f8c44b88950fe23dc41d2905720763fd23abc75716b21c445898a1f061654ac7d249fb83da078c5144757877e0d843ab8b0316ba2d844dbcd4b26a91d5e3ab8a03237e2c823abc1471a960e7c723459f87320c442cf91a4848f0e4458b838d171252c43978735072a288c24f87570e3214fca8f8b93136e1e54827803329ba27ec1ab812f048e4dba4dbc735071a0e54511853f094626da5cdc63d06ad2e4e58b838d17121cbc39a83951446160438c853f209e26b41aa85d31ada47125c4c39106cd2c5e1c8835f071a288c1ca87350e66128c2c0853f2ad216ac6b091811a8a4a6c03f8d309547391c760815f1cf91d5e38c853f062a1d5c82783569447160484686990a7e0e541c683910e6a15fc551855f0262414485691c9112e1f745119061164a409459b4a23962e288c5c98b8917360c940f386630c063b5a856cbbb173a40945f84aa387221cd41c683951546413c2ae83fb085e013c1b38d44954714fc4db8aa3214b4b942af508d8b0219e2828cb3b14862e7c5de905117e50b2e16782cb1e0541e6108931ca0eb0654a785073873a400a829cb1d25f22caa828c1e728b5413e2b59181236d40ee0b591d8a06f2c7c5d28a2b27522eca551caa30b5540c6095818ea04b07b4780479b862e1e6a80dc45d2bb5350e38295d4893f127c6a14f858cca3e1280bc3932661403627492f4a01712c4b0f426388d2098a263c4e3098d06e604c81b89ff316f4a444e63806e554227ac4f51cc5007e015801e9afb12146be4191839e06423c9c4570f253f5627f95029f970e3ca854fbb8a7e52f26f4c69b1bd13ee63808fb09f670b4481d49978722549a439c69d10e5147e34f8996803f005c00f40ad815a147a7d1c38b28353e6637e870316993e2602b8ff884c700ec13195f887af0f5c1ee87369f0f1bbc8c84f21a5da3d0a127c2e3049d3c7e37e888c8a5b14b480449a58dfa223438e886f0dae2692780d4f120e6472277fc509091a579a543ca8710d13bb617a85dc9dd348149f847138d5649f2197c713065d3b560f388f29da71a64a0e41dd83ba22da767c16f29253ade91b871a9d5f04c4a344ead8d560f02744c1e329e118e638086389d0f1a6c8364e658d760f32722c6a723691eb637f86510be21a747d992d0853b1a6c14e460782760672207c607253e371a110d5bb1b3104ce7678e8702c63692009c25303ea0194149804101161ed420787690f5a004c86a930104420c3c34c81331fcd38a67fb815c9c1352f425480ef1bb3174ca77481585e220526ebc127063937563488dd38d16374617086b49b9f15745a14dcd811e413a6e5c0592231100e8cc84029b930bd4403907a841f0a0c1074dc7861a0c8a6e2d3c1240d370e9e091b886ab0d541ab82e3013d370675c8e7702c635fa6dfc1d1078936f62e1896e9b770bd47964d8b826a50a26c3c701239536162e290089aef1c3438e4d758a1e47e26b4c21b1ab5359e29f91d48ee3010c20c87710149356e38188910e4221743f28d5a9abb1a7c10f886d0fba356eac98606924317bc36b89210d192a1e40694f08b3f38a445c88bf0fba20342cf90608fd31c44185870310ce3f9c3f4880723c2167e0af94f087874a5c8e44345917e1cfa0a9d51d150d044e0a987050e5635d417381d91aba359c1e18393036e047c04a8113068a34f4a6284da868b1c14395948b0b062d0c26e41138b3e44940a986e70e461c143958d751ab60b9c0ec8d5d1ace0f0c1c981b7023e02542838345089a))) (q (q (ReplayFast.packedGroup 6 0x41a444f8865144106661c88077029a0e541c68199163a2c4c58d89fb055a218c4ed42ad871a06641c88b13029a2c6c0bb8845250a26dc2c08b188333066403b814d072205dc1568b2b168e078c80287a5101653c2156c199029a0e440bb82ad204a2ca2156c1e50dfa40144c887a30f4e226443490690d8617820ccc395029a282c03b8a0d071a280c1c8833082ef06640a6839502ee0e8c3164177872a01dc0bb8199055a26341c89025164d0e8e0bb839500ee0664156898d072204dc198ca2914090ab63188b3e833301dc0a68177131a0cc41c88199161a2c2c5148b0483331cd41c68395029a01dc09881770b0224ec29b855f0e66066421082ad0e3240c40c6935701d6074ca6081d1142a114a156c5370f2a157c210858124ea537415683a31be50ab6a6e80330bfa37ca0ccc73507220e341ca814d00ee04c44c681770a6e157c2c083ff055a10bc00c8055031e066425c8b3514522cda25cc6fd0b162d245118b4f277a142c9ac8ddd09723a6c7cb8e9883330e541c88a0706ce0662156c39102ee160415683ff96462c942c58b2c855b0e5403b81770dfa0ab45068a0f14121a749de42ad8e6604c439a85370abe0fec1ff8691055a0e340a68395005e063c3978719213e14cc4c6458b8cc61a744d245338262066419a839d1bc505de0bb83950722520c09a8a3482ef04d40bb41f98e16196c38d41ef83ce3c1a0efc39d1ed505de4c6830d0dfa01dc0a68395050e05dc0ef88df073a1c247809073239217241e185330376225c45087f10b1620341b681f920f60b040808dcc83bf0e540a68077131a28a40bbc30d11b62374526839d1e0241cc8e485c70a66077c0f78897114204640bb87f1101a1e641b6955d20f528a62e2907283b703e40ed4a2581364682510c6c70bc1263603b8395071a0e44420898d0b0226dc5108135145128861c68395072221044c68581136e28843348a24944304d45104a25a0d2227c43281ed026a17842888a20936f0e341ca8077163a280c58a81e70a2219a4997498d871a263437e9329163d26361c68395131a38ac81b498d871a0e541c88841071a0e5451280771746079c545866b1cb63c1a198c391071a0e54198884100ee263451481ed26e926361c8838d072a0cc44208077026a2c744bdc1e726e9210650f813516250cc60a68391072a0cc437e9329108228d246bc697177d21063868fe3112e1fc4188905702de54ac594433186220e64991815f06611fce28084ac8fd305bc47447d983c606723adcffb0b211d5e17a907a8da70bd44fb46078d7e41ea276c65d1fa1052e017801d02950e8e37a933e87431a5c34c8b9c861f078c70f41f78e124c4a0f4cb2f03d2197459641e9a0da1a5c59641e18d2e35a20edc4b509c222da0b8c19d0f461e7c7ec8fdf261501de0a68395071a0a1c2bf81db00ee07840b88a510cce292c2218a2c82e31c247f188970fba35640b889b7144905c63848fe31142203444b87f10fba0c341ce90610a663c04839907b06da3dd409c862d02e207a42e482c703ee235c6e641e19426280c38491a71fc60e744508f75101a1aec83d407783b615fc2c1814d071a01dc0f1830f07422c840f08b1a8743078c7f08f0116990c3e5a28f01163101de0f1813528b6181c3ef83a1074601dc5d3897b17421c247f1940f210e225c44a889f0dc20c3c3d0884d1ee21e3c0d1816701ee3d943ec92ff09da163a03bc3a307421f7c09a81e328b64d544de8983172e2eac942884110923dc43c887e502d2059cacf80771eca1f6439d84ed13e5181e09a81e30da6181c1e78bab100e210c942472982d201e455f4707a0c2078c85f46d383c604d43038ba72a5e2ff2303c3cf100e20243ee88992379158e334906c88873b9c94241db8afe05341c8839508860e3414381db16522c9c59781e1826e480a0edc4432642158c5e48bc10cce3e944c6816f0a62572c7f091cb108221240ed81e11fbe412c3d387e50b2a164430b91af1b8e13ac1d384b91cb9158e2218709026a245c9aa8b8a888728c45178a3726ca2812123d3ed0c0d05362b183950e6a0e340a6857f0b0638348c085cd072214fc123871923ca26b41b384428ccf55e409b81351689110e0a391810cce35b406b80851a89091e0a383bf06c2530c8c08aa2829b0a1c1c8838d072a091c0a6871908861c1c8d3444388862d4452a8bcd0fbe2e02221d4c3077e1b4c3ab8443146e3e94186872888874e8c221475794264e8c59746d386c23362221ca2d0fd228720a6c7350a7e05342d38391072a091c3ab875b0e6a14fc2d385c307220e341ca8247050e110c1ce87f30da61c0c39f8b511dd2284a3f9d0490db650f45a8872914a91d6e2e18bcd146e2cbc38193f68eaf1d5c38486fd0e6a14fc0a685a70b86091c4338e5520d91d5e3ab870907220e341ca8a33171a54b459547578dfa1cd429f814d0b4e170c1c8838d048e1d5c3f9875b20a51fce3ab87350a7e05342d385c3071a0e5412387f3073a411a3f9c6fd1406079c3714757848e4efa0a6c14d0ac7091c983414d871a0e540a685c302d60e44123828708861d5c597830d0ac51d5e3ab8b5114264fc40f38a868eaf0e743818d6088872ebc7d28a2d1642079c5ae414d8a7e0e541c691810afa053423a858107220d9c22145638e06229c8258729146e541c516414d829a) (ReplayFast.packedGroup 6 0x1b4035806906a220c45ae8893130e057c0b28b2490632024036806b05621cdc375908517150d46404806d00d620c41f083dd06a120c6404872501ce038c037806d00d601a45898b4711260f6c1ad86f70dea0c4c91191e50b1234f46ea860f24aa20c473c81631b0508964048393002a00840a481b728a2054407280d500de01b4035806900460c0c11280c1121e09845ae892b07ce0d6c39286f723ca34f423e95e6925705ac4048397075e4b1c495904c96bb01b40348b5d171a349c1298d28971b095412f8e36971701b403586eb0dca0d5a5aec06d00d238b469282591c5d243e07280d5060601b40358069002a008c112890f130e224a487c2f1121d2d1e037806d00d234bc6c08d9104a635c259bc45b1db12cd63d281a2965f0bd49a84b2b8b6247aa592cd4104a634fa591c22504c1191e1c78646939b40a43ae8c3e93371624256480986ce20224c9c86d0fba564c9464199861606624aec39501761a9c15e4809901223de2c0806b00d2008400a81491a8923d6037806d00d63e1c8f24809a042008400a814911ea24ec4ce80250afe264c40488f712b92026036806b06a227341cb802500de01b41e78f6b1012192c44c95111fc61c2c4cd48f79eda2284406938707a6084417488f696331574a6248f780da01a447b48f581ca035400a802311ea0c141158367162701b403492c2961b17c4a1746058be219343024b0585060e1a545c059286d29de13f91db070a1bd418981d90f8646b211bca771b6a08dc7ae4a878dea1bc437b8645289a51da53bcbe7203636c2532cfb906421b849a548d18d322342526c4b5111128ce5328a76825f1ba4375812e945f13b46744a299c02066c76644ed89da3eb47e886611551288e60885c51829288603b82bc883712ec021845707de031c408841a8af7022c0488de4871315ec1c48f76943f19ac6dd4a15871a0e02506cab10cc22fda504c53d0abd281e20b957494070fbc5014a05a8865402501c06709e240fa4dbc547136d27ee2dd8780936f151401946218d4e18824d2ca6b05e62a7a4c8c4930a0246b2164c053045509ce0fd82c904e526364c68d970d8236d24c6c6bd0d7e36524b9c6a50bfa09f4346492780f6398c01c800091d30e3413f90b48c871c0c09d93168713190c1c448df812e249a46dc1d106f635b246bc45f1c7514ae06b80eb0a5521267e9942d23a92106382913a90530e2c1c047919eda3dcc9af4785aa8a2a4a383cf551c7e3c5a369c3bf282e4802349c0e1095216a42d5912f0de61a4a361c08f0582206a318c1110a55177e80690b113c1171e851931e87ff136441484d686df0dbc5fb86a115fd0dbe34f869d15d5086610d86611a3505de34c88a6829b128c1594077872a0e3439a817706de0ffc03b8a2d061a053452582190d2e295a10cca570e0622344378a5928da17c429b85810abe28fc2068972829b05dc1ca85490cce05dc1ca807707fe0e34516821920c21f7440386d320f501de03b8177029a08641ff838d0b8e2ebc09a87068b8f05dc0a6821907fe0e340f385c70bbe18c49708abe8bbf0ffc10c85c72856210c43085de8c6354c45d545df83ce276a2e3c21903ce05dc1ca83ff06de0e341c8872f0bbe171c5498367026a387c36183210fc61e3c9f386308d872a4c29b830906162d8438c83551f8e357c03c86318b022e5a2e3c21902ee05341ff85c7157e0bd43c245c787fe171c10c45df8432079c0bb814d07fe0e345fe87e9174d08660bb807707222f340a6839102ee2f241c8817704322f041ca8a3707fe1c0c5e886970b022ee4288937c84330a1c1c8838d072a0ffcae28841250a2124421879110c2512c381942b1092211c3d387e5115a04e483083250432287a2e4c6ff21e10ffe03b814d072a05dc1c6839107fe2c845098b4d02de2cbc5a881e70c6221842ef8511166616045a285c908e118c65908a13169a05bc42685910daa219c2e4c69716a90ffe03b8177029a2d342e28b5086df05dc03b814d0b922d445a685c502ee0e342e48b2107fe05345a6816f07222cbc03b8b5103ce18c41b792208c632c841ce8b2e8b930e440bb82870b923e941ff814d179205bc03b8bcd0c621a5c5e8463187220a1c7d2870306e6229c13594650d52504a2e4c14d071a05dc3188bab07fe01dc5d781e70d86172446b83a30fc5235e190830910d317d46a146318b9201dc0bb814d0c620ffa383c70718191b0e2e4807702ee05341ff838d0c622ebc5d58ba703ce1b0c40383d305ea2a4a361c5310e061f744218867064a153c3018bb28c6341843ed87dd2096201ca83816f171230322e4c13507fd171e0b781e711d1162e83087e30f4a07948024533873a54ca1ffc38d072a05dc5098a2d14ae1a5caca8884855b0bd488b41998e1a4c4a0bbc199055a05dc955866903320ab40bb83ff2bba0664156830d02ee0e447f393550a66160446b45338d2e2eda25ec50f0da112e68ce8e2103410ffe0cc82ad02ee01dc0a6839507220ffc5e58a530e0e30221ffc69703320ab40bb9272855b0e3403b82ad29062eb210cc1e502d2059c0ce81a30bc203fc01d8fc3097a0862156c391071a0ab4a418b8e855b05341c6839500ee06640bb82ad144e27eca0786db1fc6227c1d1c86513b50ab60cc817703ce0ab41e99087100e0cc636d92cc855b31bc36281e718de)) (q (ReplayFast.packedGroup 6 0x497c1254e5da97e051272dc05300ae06da72ac5bb0e863f5a091c1232989092e12582d705690f561ea91109c7f494c1f54579a4be15e271dc1d121dd38de9d382b89c5f04ec6c34e2da4b20ad2715c69d10cd38862d787369c3b2b549d48aee9c1314dc2be4dff93a60304a9f4dd98a7e37624dcc9b90d1d37f629f85d3298137961c992a89bc71c1429c86f89bbb1c1429e8b229b9b0ba41644dbd8b4a1cb437c4dbba2c2122a6d8c0510579365e1dc83bb01dd365637b83490af9364603b82ba861f04d418742c9856a0b2415c4abd89ae2af426c4d838e1217147e7422d8cba08b26c0c21127c508b62768583045934ae82e921520f508b6695866b045a13b4548920d0cd61c240108581156935a609f8032845b19ac1168d69075e191c55d87090b8a3d6435e8fce9ad308b43358a9d03da19ac38491c91ad2421c44a83970d7e3dc43239553157535a68e488a1101a3dd435f83cc88d70b14235422d8cd627d46b4920d1b023a8c116866b0d3609fc5334d818cd648349d48ab5045a19ac34a869b0d32299c557838d0e8a21026b8c3b701dd35a633589f50cd64834548830d0e1254aa695c66b15812d6e1c694aa919713b446545418a8217e2465d069112e47bc27688ca9367261c4e348cb96d6054c4659069112e1f7459889b328b22b9a4d9cb3120d2225c3ee8b6b06160c7c10889b3252228f24d9c27f1366236469149b393321a9413f92b113662f8c49486b10d66261c077817b216d26ce44a8f71113a1d5496b94070b8614246b989b31b022f6a465c153119634ac32e8d2b176e2cc41cf8b5a8d6f1b1435b94049a5735c45db839f20d20f0445086a90d5620345f1949b12520bcc57348cb96d6232c6b54c41874a54a42e2816f18812c561ca88e3817617040d948b38ea6229a0a9c8e302a62f9434b8b6d16662e5c4598bdd0ea61f6c6954753874a3dc48258ff50b861d4c9b948b3972e1bfc1d2871127e615fc5f0475382d625ba0a9c4ed0ea6238c0a9948316d62cc41d288b3213605ac6de8d688ea713b4471875302a635ac1c985bf16d62cc41d288b31d5e4aaa0a9cb95162a1a5c0a9475391c616fc6b587529b0317145ef4bd98e8610b2471c8e316662db45f28bd90d2e51526bdc13b2625238e4718bd72af635aa471c8e30cba35ac471c8e316d62cc41d28b5b166235de09c92aa96b74e4435b8f7491c72e545ad88e31ae31a5c6bb4d6b8d2e41b247ac5c111e935a69c08bda9ac30bcca4d4d598d621acc0774d418d624a1c27e91869a7f0ae47d782c89a5f1bfc93041a98e0a06a2695d2ef155134a635188409a4f14dc2fc4d258d823d52691c6990d2e2f4a66cc17b135d31be2c685de97cf2f9c25a84b11bf92f9e79c84bb1bfd1dbe700803701e61dba5e0d2d9085d23661ca88d88ea72e545f28bb716d61d4c5984baf83aa15f2504d0d30569238e4718b96802b005450448df802a237a4dbc015136d281600a8a04974700547c44b9b802a3e8a349c0150d251b4e00a86d2971f00547044b8d802a35ea4e5c015139517de00a85f68bf300542fc4343802a0d0a5c5c01520650ef600a83bc96bb005490e4b47802a39aa004c01500112c9600a95a68937005424d4b23802a5322589c0151ad529de00a9366938f0054a0f49af802a54da4cec0151f95265600a8fba911f00544474987802a44ca4c0c015291525d600a94dc92a70054a0b4943802a42ba49dc015225d24ae00a90ce922f005486040ef802a03ba019c015006514f600a853c91ff1a7c47f490f8262483a484c06d235923fe10f864291fb078c09a92ea83c319840f048f7879a09ac174891a8ea70e64386830d262622cc3a9813102d60bcc3c08ae691eb0e5405d917f036a1234a0148ed8bea548a471c65d1729236635380bb0575232e32e8b6c91271a5c38e4831a09605da404c38d14ed14b637a831322fa1a32294c27f27c2124a20cc41906fa4712243c50721b1106635184a308f61a3c2fa912486a347546c986f30b66128c23d916f0b5108965ec948d17c9054600a89b71d2e00ca073c015085e47140c3848681cb01b437c40e38636050a036c01521b901ae2d990ec804b0fbc20c4015804a0054a4188fe80d31a744464025802a2422011c74307260faa00ac015133a008c00a806d00d20d8c95d86791a31008e01280150e3201ac4ba893b004a00547c28994804304e448b401591ee160c010801506c616040a4802301ca250c47e80e701c60892072c58302a223dc1b1802300d600540108581029223f407380e301ca26bc112c5d50b8a23b2072c13926aa260422189c680471604011858301ca16d4112406b901201b40358313075e0d6a011c581004501be1298c268047008c1a8806f004200540a2858311fa01b403483631d3a34ac71c8e4f04ba120c728406f804200540a2880900de01b4035871911ea479437b8e9d06b60f6495d8b5c86a3008c2c18225804200540a28e9d0b8623f40368069044a238c4a981e520123874691886104aa3982112ce9d044a008400a814511b20794296864b22b108968e3900926aa232a072c06f00d64e6a011c021002a008c0a4836320410356352868c8047160c01080150292089424180e701ca03540368069002a008c294920f06062c8a112c8090726005401081490b0651440a88023044a08ac4048393036e) (q (ReplayFast.packedGroup 6 0x433c30a90d5204a437434b870920a62e643ff802115111ffe834889704361ffa86ed0d520da1a6486bd3c917d1414e8348f85112d4096867804912fe529c37586e721ad012686a80491ad61c248368699074254b452040499ad60122168c27f05a2421c8128019003a2cac86f86f520a6476a024c7090e3a4354867835d21ba3444ac682d1210e40944018363003600740248b2b20de437c68c85f50ce5437e24989910959437634c8a4127522fa27c2c69d27a12e665cc8f851555435e35290171a22200c4c88b2519b118563828614a1ab48346b590d499b309fc29490b716b6140466c50d5a4161f3459c46158d4a1852869c22d20d9433e6db9306a19719743358a668fff04e43ff50c195b249e456e50bf9d3e27e49e78896a17732c46618255187542ce04a80990b5142c693f8539164542be4689453126b1aa449a4245848a0d6a581c6f3160542b62df8141036d37fe2dd83931bfd15862b085eca14b150401986f708a215f2851c6fd2b8d090e1218f369bb314446c14b8f9bb2405c2da83950ba22e3c4d782790569427e09d89bd26a61c6a6bdc70d1af512f634c84bca137043415e508785a20154401508583a603ba83ac4fb07fd41063a18e20a07f035ca2349a5a07e2692809d01f219a0ae2139d013208209ca839d1fb251e1a3a81fc2f5207d41ae24e80eea0a729240c550518cc22bfa827cab70cc23012183c053060d411e34c8bf0a07f0bc457249eb93d63b321aec69906b940ee549866117653ad634d869714cd39d685496089af33ad473a81631af140de60a8a5703ce2f42530c69b0d3229827a1c2f5210d147628e8a5c9803300420b8bf2908f51bc44646dd8a1a3d0a208c6a91169089620882248c171bfc875454f915a2244423885d0c161b742f8854f180d40ce29b85812149384e70992dc884f109c59550318d1a1a3c2fd84aca04b0b440288802841300ec10448a980da22a401950218be2187280dc5071ba9403634b869b15b93fee2fa94269f6f51cc5e14d2d9f6e34b40f68a549fdb14fcacc4d2d9f6e28da59bcbb927422db2194c3291a5a119459b442388463fb21e2c381078a3fe61c081d1070d052e2ae814a9feb02e40194db98d361a5c57f49d593aa435a0a5c14b1b7119ee2fe867a9fc345142b5896e9faf4e0c26d467b80da19ec04b8e8e9ebf113c6ea4d5f9abe3d7c7614fcf830616d42a284ab0b553d8e0769378915322a470b4e2381b2036c35a467b80da1a1433d80df1c45111620084451ba91056ad082b488233d8c2088c0485c31a8c8a382e10d151046208841517ed3d8e209841517d53a367b18e8c9f6f07940f18bcc9f671a6434b8bf69ebf116c7624e258dfe4e226d1cda31abd2ebe37886f703b22eba711c5fb1d1e3edc35a4e178942451a708c4ff0d1d174625485d0894b376425289949c1f1c9ca9f4db78d361a6434b8ae89b671bc437b906a9b5b11cc2be4d579ec23c747af8fb31eb927ce2e289f2919323246ab4d9b8d4649d40364d518e2a17dc3244005823200124eac9d502ca058c70b4d479b363542699cd331a8d355e2fa8540808b36d46d68db71aae01146d94d339c1e0ca40af8d328a833c8c2a080329c1f05847078e109a674b7c6994e119c46116c7124e0f82ca058c707845b1c213a4e01784309d1b2f542878be0955341b45544d9b9d26119474644a5894a03ba6a4cfcf1afd351e6a38d9b262235227a3c5bd09b518562db89d88c23184430986151e8d184678786111e313f467a78f3f097638027e7cf0f08be3c4a79bc36b0d190b8617082849e433a3c7cd836b0bf63eda747c68d0d1e02640364db980b210c2264c4c92a25368e7e78ec89b1b3b8c6f7828d1e0508de6c682369b37119422d8e8e931b26346dc446788ce368c23484631b35368e6d184651e7d3a5e74b8fd09b3f3c8479b93031b3d3f466d18f4f08be3d1279bcf3708ae366a7e7c4651d853f2e7b8947e9e7753d41ab44679e9e367c2338f3a90b7216c38d4fc7aa0e41d48304fc38d3a41b27abd28511eb3d5c09888f49f77025c04982ba9af70c2c6bd4e7d873239f40ca957e9f73086c9d84fa5a28a3512566d29b13a206da52fca5f14de085c5664fa3823a513a7a1c51117e12f2e7a181e326f62f2a6cac6f11b293da61c894ac9ecb11547b4455782063d92091c5570245181634b86048a530e34294449f8b66127a2bdc08d0af53e2629d8ff8971b15545c6437f86fa0dfa7b9c70326713db62de95a495370b9c54d4b2581262c925c7c53f171d150e3868542967b0ba459e43df8202581a0e3c1c107bd071612a81c4800b071c0024f6988d2562a168c6a52b45000e16880029ecb0704aaf49c7a832271a7a1ca3503da294a79ac13514353bb679f8f4508ae3d3a774d09f00b210ca738d26f1ce13b9e179907a9db316eca8b811f2a7d23d620688f4898b026c2624307855e0c1a74ec53f1d393b5e0f285e09d3b113438a95a9228a15f274dd0b9298d3a664068f689c6f061471b85a90dee4b3a71bc1850b552a1e3758a8693670e2c4d94a7f845a29fc5ba4daf9c6e0ad26d5c6a92aa5210635388409b530d8c2bb4d278e0a349a6c6cd8d1b5636a42318dae9d2f539c6cf84611e8535b629b85b10b4a16ac6f185d31ad939e6384873c9ce314fc2fc4d9d8e1a0c2c6ce4e6ba51253cc0af93748497) (ReplayFast.packedGroup 6 0x375e1008dd6a2db1be47d7812b168d458e54f839d1525094e16182532635032e3b5903d0196031a3c3c7250f0d45865ef81ed176d450e0fa801304a65612537d143036d297e52f8a6f165a084c571515f93ce0794519510f95de4f145a04e378e0a467c3a648478d2e211a24dc49b1f2525ee897897b1efd34ae8ed86f5092527b617a8d2a92431b7c4f689209b27443ca83449b871e16d435184a30936364c71b86e90de6178c46f448f8cbe104c468848f0c19371e09d816f1b8e4cd48ce515d8e06084c98b4217842e2a127d2c703262d0d861b08fa4a2b301dc31882bca2a70a9c1134f9d89763e7406348b1912e22544268f71126915e607b86c28487497c121857889c3138425888b0a29f031c40c876922e2085c20d513d84f20aea850c0ed21413a4e00c8e92a137407c84d80849cdb036489e4e27a03e06da6b2ce271aca0584736430f977228fc1878b32a28752dc94e513f89f61ad27a8c6c91ea144ee39392629137226c32450c98a0e432289bcf0f09de3c52899c22d078128463558a10a2630bd41798a66a24f497ca7a83809fe317147f892849fdf276c7f7928497a71b742878bd29c5f29ec4fb8e2f156d3bfe29893cd20723e2c2068efe8cb31a6c32c86ab224d44be34d9127a4ce5112891c88f09b1446e33a80811a313c86a7c8f20a233086c5644e2b8dfe38aa88bcc0702762962888c40d12d14426578813b13fd440e91f846d081a1234a1c50f98d2e04e437f88671b0e47cc430852f0a62103420b8abf10922ac287bc52f2b313f5e7eb8522a1bb1aa40a650758aca448a7e2c13513fd3e3e0b78b4c8a9f1bfc34b888d10de153ca50864d0c0a300486e87128a9f1a5c37f8f8f0a9e55dc20b8fc49373036c24e9075137143ce3198f88a1e32bec0f289fea1df1c9439983ea951716fc0a08a8b2aa943ae24e95e6888b0e4c1db83e488171a8c22284a10815109e0a08426a1cb17d422884a10842102a328c6510dfe1a5c2888712a1bf0c4c8d550dd8c56143ca4c4f8f8dfe224442e92071f1e2d5a80bc6a323aa128c80b4f8f8dfe3e3a86ac69f27f5430e3549186902335649134025902200920a8c27d02a110c605a90ac884b02e421286208057005c01584312a4142ce1d792e8a0d71a8c250841f2bcd414e3ee87f117e14096218915ca037170405b93269f57170405b932491bf1a8c7d5868b228e02c446f5017a0361a2a7e1c4a100653ee605d83950d46170446c895d241e06cc13c827d22aa047c18288cf23e213727c9c38f09361bcc1e341518b6a4fe40a84e0f812a383a223c4a1083e17ec2234f8f911a4fac7124f6b8bea36a276cc6a3093a13ecaf344499db20202222c44908893bbe0a094709db7385c5d14cd999b223a276cc10f200d3abe69d9227050600ca6d4cd59090d267624e898685ff0e4c37a8eef0bfa17ec1a1899d1b52016417f4e7d89b63b6c26b4da98bfa17ec37a86a30b8220a41a1868909b5126e25193fe890f1a8c913868b050241aa1e3c5c1094622ac6c981831c6e121a0ecc5c101761a9c3a18f8f2a7e3b647c9897f12ce0f1c0e981d91eee126c5ec43c7a3aa53dc6d442df86c633a20ecc1d9078e0b7c17392269c67396c1154e1780624cca6bdd2b1130d2fc68308eaf0c2d2ba6574899c97db05bc9384b25964a3a2a073cf890a722cac3ca80e6938f0e3413f8d11100627e404980b912a6271c7b189a897d30c241088a70971f200c53880b912a52e3605c8430878b09fc1e24ae98506271a4b3c6a70b72259c4ec86eb0dce2ba254ac5ef15292c8e05c842512d124de3548928926b554c49a893686a3128c24985290de60d42574c27f2356264483f898694fb4a14938819513b5289629c88ab23aa1aa4a66497b8d5209ac913466584fe24a435983c485df157c02b90c283bf25ec11680490cca29f45dd8a4116462fc40f3870920da077c99b8695173a0c4c5128ae905de2aba4bdc0490cca29f45dd8a4116462fc44bd8b6e964729f43328b390092199453e8bbb14822e345b7822d20d22a245ce83131142203444b87dd16460c94a2b8a7115d12e3659194290d6e0662591c13b0afe2fa2583c66b1575083e18c820e952b123413586909513225c45087dd0fe220347e34a7d8d324c1a512c1e7071a1c248348f6b266e225c1cb82e90f424ab415e816b144929c68d593c31a21180e09d83250c064e4a332c6650fff08b46b5474d8bea2c8a332ca710ffe19943a6870d0e36225c3ee8fb90dfa281c433474d8e9a2c1a538c69d0ffe199483649ed84d6532a3ffc65d171a29f438686fd0e36225c4338b8d14fa1c340248a950e36225c3f889ed14c229c471987ff05a239f45444b8d8cba3f0a592d2a528252aae5a78a5325222dfa503c697140d29fe9aa8a7e940f1a6459c44a580561292107c5fd041d209e12c882693f317ec70b48d78d3250421bfc13f17190dde1bb837e8a5b1c04503441986f214b20a8d0b302a10d4620c8350904f138c46b42198d2e0862349c0db0d2518b60c9862c837706ec41349a982122c92449c9f90d3e3a7a3ffc69d13da2aac6bd8a7c8093012433587cd86ba4c1a024c7091126433c35287ff009241a444a8f710e12405c3e689a920da2e3c5f695530d72360a80bcac1208e4a525ccc6a51a22200c80b8093016a33644c389910dea01b40bf91da8fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3432740a99dca044a03ad12908823d0430c8f0c802702b4116838b1d460a0c18980a9224e56349d583af0ce6089c02480131df61c643cd835b039e01d49ab853f0ad6475203accb105fe01d2009c0a907163a8c1418313224e0ebc81a8719275606a4056958d044e012435180a90ce60ffc553838b095e08b475182830626449c1d7836907920c9c859914b00263c6c7848ebb23161fec3b493011be2407c6c4816522be06947204013845a1bf419382151e623b4412980131c0e407c6d3816522be069472b4215845a0c9c1678215075a07340df856b1dbd08560fa8227045a0c9c3fe87fb0f6e1da498d824104a6098410a870b1d7e407c6fd80f5014e0a6438e43ff815a08b41c58ea305060c4c0549127050256fcac683af064e1c8c6788cc3234e0b3c1ff87fd0f6e4c6c12990bb1cea33521ffc22d075e33c41b483c9064e0eb40df8c9a815b02a4ac680ad158a19cc159c2271962048e2049546815b0e2c7518283062602a4893940d075e1c643cd835b02b602b433f8074815b0ebc1c58ea305060c4c05491270e320d6c0ad879b281a02b43448074815b0e2c7518283062602a4893940d0352452c55383af0e320d6c056815b0f3601d49d583af07163a8c14183130152449c38c835b26ae1e6c0d4826b2b7e563419382ff00da1a145628673044e166c2c081411c4e3a34291856f04c2355a056c3af07163a8c14183130152449c38c835b0352376c29f86890ad61692054c1a91d460c4cadf958d075e0e2c05680a902461cac3919187234e089c6ac804907ce0d3408884d8824756342fa80a9015a153c0d48ea30506089c02486a305661c5c18986f92b7e4eac1d7838b1a8615041138049025a08b438b812326ae062c0a3835b01ae18a41ff90ab13a9048ea3880b70246136a054c54f015a17d438b81a91d460a0c13583132b7e56349d584870e4a1c8c3a186f9015204c4091867d034a136c1b7853d0b3648342cc8fa48a7b050429e467d9be6051a054d3ab062617d438b84870e461be40568725230e153cac683af01524d5c1ad862926ee36e444688451be636e4113852f0cce38bc2a68409209e38d2054d3ab062617d439180ad0e4a461c0d48ea3050656fc1c5817b1ab206dc0548a04890f17d438b81a91d46121c32584ed0f3a380c33e95628f3b5634243864b241a1664276822707160ebc9d585f503523a8c3828ca50f3a047c94e8fbf184a32241a087b182c631da3cec70518b6199c216834d036d16669f491a0890f0e2c1d793ab2b1a469c056854f0bea1c5c7518283062656fc2439357031623e47b7835b003200bc37c8ddd0e56199c8c3862918e1121e1c583af275656348d380ad0bea1c5c0d48ea305020c4c0bf848717b20d341818111230a15fc2f694c511be160c2b082250cf233dc37c448787160ebcac691a7015a17d418995bf090e1a8c1598da9085a02c400488ce890f153c2fa8ea304d60c4cac68df30b3502b675182812b1a0ebc1c580ad06060f9c751848d0a9e17d438b93ab02d609ac189958d0e461d0c37c852f090e16641169069112e21342ca906d1a861a6c4498ad126aa2bb22ccc5f51a86199c2cc87b10f3a16522ccd32116a22bec56182130d3616623d8caf7169a294434d813527da4fba3cec8550f4e213c7ec93ef142627fc9db89f6890f4eac18985f50e2e3a8cadf82812b1a02b434386810a9e05ec24380ef1a8237cc325826b044e1d0c024859b86de4c843d884090b322bfc5788aeb10e62bda2ccc2f11efd10268d0954527d22b5a056cea30d02153c2fa871703520a0418995bf2b1a4eac1d7838b01ae036c2cc87230e861be420484071ede2ba40568eef0b0d166606d80d71d461a1c18995bf27560ebc1c587370e0a089c2cd818b0b3200bc2ea84ad0b06260474983e7069a3e9a2cdc0db01ae0e2c0bf842d069a582408881b726d60524a628ace8b33035c47c8599045a16643829069217e31922ccc7050cce31922a7c5f50e2e3a8c189958d27560ebcac88de3030e153c25186871aaa168c37c822703be199c0a38c648a9f14fc9d581850e2e0c4c2fa8de32b2206a475182812b7e56341d7838b0b4a1be43958723044e051c1f3834d122e13640ef866718b631ac6368001234212d4a4f41a9a7560c4c0d485990b3616742a787170bea36f22a7c72d2b1a06a4ac885b10b5e0e2c393806b0ce62b14113814703be199c71a854f234106a639383af07164eac8de83e71d460a04ac68303021a1cc43968e552152382c92982e90352069c99082830626089c6db80490b0e1e7438b85f50df214bc20391870d5243e43258886a1f30ebc1c5872707ca3efc1a0863b091610344ea9265209d3efe22695108f3b089c39383af07160f9c0868313224e19cc7118fbf0f3a1ec65618ac7156e43e453d479d8f3a1ec43558c16a37b0e2c1d793ab2b1a1c9c8d3872d062656fc0c58f6f003200bc3a687190f35469e84c83e6a3432b1caa28afea3371c849e5871ca333180c910513186160e7ca2e460390861f74301954a93db0844024458b826a162a197c3a5065d1f2e1cb90de8dbf086c4f6429d84360a743e58fd910de502c36f928c95c744c457146ef8dfe1c0c59842458dee1bbc1224ae3953a0bc45715191901a1f943fc8fc68bc7178ca8451778de21bdc6cf83390af945be1c6827f2271) (ReplayFast.packedGroup 6 0x56c2b7800d1cba038c2ae85810922054a006d1371e1e023478580eb01d2014404986f50dee00440c9800d041600cc1f6800f087640f440d82c505a63c1478c9249055245042bb8687088e161c7f286b4801f11546a4849109a651aa006cf0f011a3c0c16590232c061dec007800d207a1f14138843b050e352487384908233014404986f5110e370408e87fd068e0c4c18a867d0ade3c2c895814302920fb478791371d4215741bf808d092210ec81e960310363c0c16988ce8153420c8b84075897620fc88e401180ea21cc78781c71bde12042738f0d041a3c4c0868f050356019c1068f1309c612ec08c8f0b002203c405491830bae082428b41199d720434782808b041a3c4c1ef87670d9215e478b40a9841a3c4c25d83ef09c6019c008858901523a842d085df1e2102a6021820d1e2612ec75c810d1e0a004407881970ea206ec3b882c5022a04642a48f0b1c7202a4025814489cf4054240c88700e9082641d903d098d071e03a8107110d01d61068f131e2a01d42ec8eb880eb3c544398f0f041237bc75c808b00ce083478984e5002203c40e08075038e206c41b84e70a2e35fc25784b5097604347888f0d1e0a013c3648f1709021d8203ac075041a3c4c27280110bd235fc0868f0505823c0c361883b207a1a1c4f08f108d8700441068f1301e2145c25a86871e2117a60e0820d1e26139400880f101b6139c41d88570a2e12bc25a84bb1e223c343b9928289cf01c41068f13207a37040b28e39023a131c270cb191e1901d61068f1309ca004407880751e220fcc25a87d280eb3c642738f05021a019c357807487f740f4ad740759afe3ae40e08f190116083478984e5002203c40e3881b0d7a20dc81e8f170a2e05942578e3900ea01642ae83fb211d08264398f0f1e2a224c78881071afe08347898f1509c2082478644e189c220e4412900a84133c441f98eb9038204247828067041a3c4c272801101e2082478185e90d85082602a8f110212041c1068f1311be42246bf92c304123b8a46fc3f3041a3c4c272801125cd233e3438f1891273ae40e081091e0a019c1068f1309ca004407888930a2e1b2436084af1e2e3c643438f030d86237c81e88ce91bf0fbc786805508fa1d82467c011041a3c4c272843a91273ae4033820d1e261394008883b106e40f44499257038d224e0848f05058e0b0478c86871e0521ce4398f05021a15bc6e04873841a3c4c36086c91e323c5c3138e2283571b0478c4011841a3c4c0088f1708d235fc08686c91e0900464498455041a3c4c06d81ab0022189c786887323f604340838f1117ce3c146f785790ece203c80541ab9126115478c88cf1e2a237c786856f1cee018c0e581ab1b81139e10686c11e2506ae1068f1309ce03c408681071e0a37bc75c82c701161d3c0d548df841a3c4c2328d7f021a1b0478248cf8ace224e22a820d1e26352478784572a4a3c323b0c3fb085d06ae0278579096a3c441fd81aa8af34c047e48ee2841b043c6bf8061021637bc01b808b1d72044478280d701a632e46e081650ffa38e408e856f0ad615942b88f0f226e3c540e088cf11261d743b0881707be15e4894843b1e163c0c78683ed20ea083402c8032919f043c6bf8eb91b82059471c856f023a22ce58c849091270184087811101e2034c03d92c317460fb41759026910f15ac6e040759b8215bc03a8f0e835710bc6e584af035638e2439cd7f1e26352423291511e191ff675c8d7f1b82059480e8e388ff71bfc4f146f398e21cda30bc0bb12d2060425186a7115625cc34786f30dea1b9c3768279238a185c5ae800a836b06d4135936c8b33060c13f85988f3b0e64243479b936e535c01941818302151c8e241518d4a0e5415e90f5016a05423c8c02f25ca2cac25646b793de04d4539467d92ea3fda30bc5c108da24ac2d2453d983214f45ab4599901235ca2a0d1831faa1a3a13bc7030d3205dc390904b04ed136e39395ee890f483c09890610fb61f74825880711ee447a207c39d0176103c40387dd0fe241849ae8616881f41ec17488e312ba05ac83c43238e02299213bc7e517e107661918541081e0bec0ec8bb504ee0e44aac83e70e4a1c9c71982b4881f0c8c0ec8bb50a820ec635291ab04fe1bd479b4323983207645da83b1072e150426d8b8713ca1a9413f8f370de61bd437386ed0bfa3f040b583230d521a3c2078e551732060c0bf8c17168e3b6c609955528f6301a207c69709b62e1c5ab87030b322962191c5ef09b62e1c388839716ae1cf445c886d251a2b22188c1e51fdd07665ab8c190d2e0c8c1888c130dfe150426d8b870b36305c30a81d9090d0c8e52c832316ae445c1888c13180e15043528c190d2e05bc5648ac50436103c6e38a951fd10c8e1888c130a82136c5c386151882305a188cc190622301c34b86ff09b622cc5c3431196ae306434b86ff0e4255cc60c84db170e0c443f291190645121e2438ac88b371c441d293f28b3322347ec92908a9f22b409b81e516691506580869b16ae1c0c26d8b87111a3f649d98c188a7b078456444db96ae30640098bb50d2e4464442448797f20862204c22d15060ffe1cf86b72ba61afc85143f1a906291c5ba854316810eb674f94830ccd0906a6194832bd9085650e813b16ed06a63c886bb293502961f884b7148a51d405240ad8e16)) (q (ReplayFast.packedGroup 6 0x4aac43381311a461e543b046a1906e2dac4cc8be50e1208b438d889f10ca14dc2bf8bdf0b8a360c6c292db17a628f43508be2906f0c9c41b47fd8ffa20de4658be48ffb20dc59887fd079245843778867100e3c1c5524837966220dc3fec8390ffa2e5241ccd23290a0e7424388fd147920de59886ef111a219c3908fd9100e1fe43fe8b95061a0e747e394ff20c248e451e816b026227ec573481386164d7c8d291f51f9a13cc0e08e3c8ffb2f9438ec3130e1208b440987fd0e39204e11687090e3622547b886fd072e0ebc1e0931f176e1aa45f1923912522b9a3fed1ab29091f4e34c87551066217496884130bde42ba3e2cd9721bd1dee49b935e841b210c426820c878b0e341e247738d5244ba3b8cb5129062d3a3b0c7050a6e43943a647518d2e411a104c2090a791d3e34d88ac854b1d3c34f821f05e60a943818fb1064a066ca30474f8d3e4c1238fd2b10e623da2383cd4702c2399c2328e5e8de3428484a811122aa250c9ec46c38d2e198410d939f0c191a868728e368cfb2eb458e81e1151d18463558655281117e661d845b99fa116c67b45e986ce3cea03ac0f900e903ce079922d124d172ea418e9e8b47048c44245a183c22afa10bc21715b515e609a8a548acb25a429c8b2b04e247122a5d4f921a114868c887208a2f0ce41b144e78d422232270c3b3259112de56f839d15c912c63088706894b2b2c5368a5b043e2a0a248c123194912064c388288877048c77d44398e6e1bac1c04217842e2e1220ec72f0dd60e1a204cd5912510fc609b813516110fb694d8a6e87bf168c7b743c38a6222c21bfc539030228948cf806c859b1484803428582d60e5c957427180a2047c0d28142841308cc00641c78d2e1a6c0e38ad5038e0824503420d8a623d5a104c1c70d2e2d0438491c9112e227c421886504123a7c38f854d0aa22d24297840d23be21245a74209a392225c42688430e1225341ca80bb04122d2430b89690d5210347ac90f70a95082638f853111e9071e1388697041a071c104828502623a7c165c3c32392084444b87f10369071e138827f0d2e08349e487092392228440681c711b2360416541c79d3e0fc49bf80130626084453881c6859708349078270850b307453f92aa84e31a5c34d93c915dd06d62e08395017606d446c420d8d321a5c86b4209a7922e920e7c70b10b618720e3cb2d27922efa0ddc0b5057106e64a38da483572cfc0cacbff03c22aca0c8c703093105162718f9c81a3034407181451ad5034657181450602034433983671e59034657180e3028a41a4450880d01a2297c1e983010c1e0d9c796867908fa11cc241848908aa3c9c7948f2b1b1e011c20d83ef018e37dc40c881302ca058c20e8e431cf615247d140d195c6089c06841898b7216ec0ef414581c619ac32e8a9d0cba19ac2044119a0a229aa068c30101a1038e1808227134a048c068c3671de103267398d6f02c63ac205ec7330e4a43bc8bc83e4814b3c747b086191eb9010e00c831b23b602f2012c4c7008612ec012400d801a3ae201bc4b518dd00467ee8eda801f047458c400d802200346bf800f1cee057c82a8e38801f00346bf800f1e2e00dc78980111f3e3c342b784891f92154c787929b1dc63c146f782930f2500de0078f17001a03246bf400f801e00346bf803721563c4a01bc103039e15bc80a856b1e1e3c3478a913708b2131c2ec903d10761b2428b8f050d7a12c478c81b91e21003e0068d7f001e40547868ea11c7206542b58f15006e115424284751e2644dc08185d900ea407c6f7403780220212007c00d1afe004443d400d80e237042b7800d00e2221c78a81651c72370408e80fb1e1e03447508037001e051c2a4855d12de3c34248803d07de050c31980511bde065c052877109763c442578a5d1e25003e0ea819301d2037478a81c1023a03ec58c807109223c3489b8f0f023a32e42b28571001e37bc02880e4806f03440388887226e3c3c00681651c72370408e80fb002232e43fe87190aca00dc6f7809300a217e4a278b190b023c34248803d225220843b2807b1db6446a01bcea1226e3c3c78a81c101f6065c01b811d011a01840088b19028a3c3489480a5103240f40718f1081a301c44439137001a3c540e081651c72370408e80fb00c2004404a81cf228a38a40c88def011604640c981e526ae062492385891b2e3c0c06885cb059a216478c883d21c614047898d491e2212d428b4191812a44ac0d284391b2e3ef445741199e1e047401b81191e222c640a28f0d13c212dc8ca41198116073c08e806100222c640a28f0d2252206481e80e38ed2206c88e82bf17163c4a006c071110e3c540e081651c72370408e80fb00c2004465c86f70de200346f7808b006e04641a38313062a3c2c58c8f0d028a15bc78791370376038c7508095032246040e794d5032612945c581ab17463c4c6c6879281c73c540e080fb032e038a0ddc2bf103640f489441ab81160a1434382871e32028c169874e828b047458c80710ade124208cc00d1bde01c44438f150382059471c8dc1023a03ec3fe82b7228a15bc0748ea11e1e44dc0cb88b301c71384007cf0b006e022c03080112252206481e87691036028c162828706063c12006c6f50de201c44438f150382059471c8dc1023a03ec0308cb900a204640ea81cf1d42) (ReplayFast.packedGroup 6 0x3e3c59041d9a1260af20a1c031014b1a942fe827d04050176019895304f501664d790ee808b475c1154017808a005c19a8059062a0c5c04c8e170065005e29b8059008a0c5c00b8315066a0264019840102861a948b285bf0b0212ac20a84a70afe1bd419480770e0a0174346827906720cdc6a882a90d4a01dc15e80af0a4a0d9c02484ed03b219dc74680a4867301dc19c82bd015e03bc7ad8744867301dc154c2a90365017635280770d0e148c87a87450092017219ac0170aba01640228315062e1a9437a8691012e00cca5d844f08a2374a194c6a5035a1a4404b80330c6610848bf41ad81323f0a02cc0170d4a016402b80510afe06b42c085bd1e8e137424e9158835b160400b805700a205040ef857f00ee1a9415e8705035a156c39b41ad8a461c9c1254017808a0c5c18a83130dea1a9438c80770a6e1c142bf81ad0f2a10c400b85b11ada2cacaab85d127aa16041de81df057a4564125c6a50e8a017674684ed229619e47a74017802e1a9402286f50a6e06b43ca85e70d161aa42bf8431061216049bb8347045a077c836906904224bcc5034017808a06b421886f50a6e1e5400e857f0d4a005c101805d054e0aac02d804d0b02092c8228353262a365433c876106721d2a125c6f506260c5c0c7868b0d520ca44e6822d0496170c51c93150672244a194c5230cf208da02ec6a5008a1bd40d6801d0a6e1e5400b8203062610c42bf807703be01740558e9100aa157c2c08727139a0aa41a9868b29be367c19a832907ce34b21a9d04514ba45da101c68d0fe61a4202ec1ad0d4a01dc15e82030ab21604aec805c840714dc0d68795008a0c4c21881df002e15fc03b87050b02157c4e6804f04061a9415e914b0a4619e474b42038a6e157c2bf86a500ee0d5200bc045062606b421880170afe0c5c18a86f50d4a1c6403b85b11ada37f459595570ba24f541de82bd135e1d120d6c045062e0c5437a86a500ee14dc0d68fbb0066080c44783f90d2209e41a985bf22ca136c4ca8781082b0c5c18985ad29823dda1a9c045062a0c5c03b86a5035a3eec01982030dea223c34585811f1215fc1a943558e0a1d142ac873686a7077c9bb86a9068f3ecc74684ed24f9080e0228315062e01dc35281ad1f7600cc2c08f890afe0c4c37a87190a6e1c14595855f2aaa1c9c0ef8415139a0d4c041835504060d1c19c83e486ab0d9c69689a508a2357a1a9c31303be273403b8317062a3eec01986f50ace15ac04194bb09fe178c699424b9a9e2732101c57d10b210047af41ad808a0c54115418b8032016c9ea9555031501161258581008a06b46f98869040601341b386750cae2c5a130c7450869092e02288690d4a1c6403b85370e0a3eec12585e901c9092e2c08045035a15fc6f988690d4a01dc29b879504962cacaaa82d12136077c4e68d2d0d4a17ec4d290730a460ca2125c6a50b0215fc02a804f1b22269403b90ac808b06b44348581008a00640ac86750cae020c4ea40458b02004c0d6857f1be617ec2fe85ef10d21a9429b824b042208ac40e86750cae016c3ca93d500a655540c78045054e148c839823706a5011632b86750bfa17bc352807705921a14344925f0a46098468a8d37008a0d4e0108d231c49011611b80790ace0112130c761046e26342b78706849706b42bf88691be61a9438c80770a6e1c147dd80e50f2a17f4352824b0cea195c024853d06a60af494d82610ec22ac43d68ac686a70124aec8e8d0a4636d473381651db906b66f985fd10d21a9438c80770a6e1c141aa89990b0215fc2ad81ad22960f5c008824b06a506b62fd85fd0d4a01dc0d68057009601440a08d91134b19d44d241ad806606b40a1499980ee14dc38295c301ca05044cc49cd97ba2ccc5cb8be10b1628fa1aac8690e0a14dc6f9855b0bd205642fe86a50e3201dc1aa835b2056092a1aac3d506a926961b3925f0cae34644f549998d4a570c3198ba31b62050a2f4c159062e00b438c85e929a52606631873692d3032c8b84967930e0e0a4a6d2a525460ad24a3c917028d250e2888ed6925707943b846538436194c6e243f187e2285c09c8a00924f17d431385e70d15248684c84e0922f407c537441fa03e43f415e440b883e102a47cd067246123de830867c91eb197429e48e381c217dc864460b8e42182c3f29592864704e419148dfa0ba19f246ccad929062b6a467cdf9020a03dc68e48b3872a10d2458c65d1f0522be36d822d0e35224e1098884910f1a6c0c848138e061ee4442872105d208443fc934105691fae2e294328c1321b410d86088d6f1adc09b813913d10bde43388b9100e22343f5839f27a60f3c17b8812804b115c0124481ab7e12020ddc39503750c4609b831090f71a9489e4431872a10c2439c61512cd216e0498e0e90af1bb442b40c38216030a090c12122090cae358832a90b31c5485248578dce2c0a41fc705216120f634d91b08cf717d433d483b85260a549fe48398d36158a41bc39d12411ff634c86fd23351d8601084ed0d2e2aa238ec03b139a094a377c22d20d11a86833818a80432f9438486a117ae2cc4377802117291bbe41b871d16d51a8641b8b6b17ca1c24116871b112e1a8429c86ef0ec2219c2e191d51a451a863508bda8ec314dc41b8b6b0ffa2edc59886ef13321c24116871b25b6225c5f18013172a))) (q (q (ReplayFast.packedGroup 6 0x2394046808b053606be04680910f3e3f7c8ce89bb065215fc4eb4177840227240aa898f02ee24c40d787c71fbe023404881db0daa16520d7c1771262055416a898e82ef05540bb859906a626ac0d780910116272414f88511066277434e84c30826105c4cf858513750d4e0bb8155131e02ec4ee834713920a7c427885110de1d54401821112161a5c8dc9463126e24121a3c183162905de03b8155131e0224048808b130609843fb8853053e27241ce8177135602ec25186171c0a38ec2bd4177835e0984825857f13761c040bb429f835e0234048919d049715fc4dd41af93ae255410089c9065221543fc81af137e260a0d7c95513ae08044e48703049624c41948853115a0a7c03b81af12e2022c04783130b8a09fc86f89dd0a821a746fa80bb135508060aa824b126208042cc898284032554381824b126226fc100904b0262483c0bb89aa849725540aa898f0e06076a0d7c95513ae06bc498824b130605544c78599068e2722125c155131e1c0c046879d07324dcc41889aa835f05544c7808b011e092c0d787e0868f0e7c04680910b264194a944337899a47da194c08d0122164a18ec67b09250c3e05780b5017616640bd817f04fe344420481430cf63c8216ac08b011e20f20edc08b011e20f434d8f7c835f06bc41e41a5842623ea0aac955061e24c4045808f053e06941c58983137e1fd40d78154834b0c3c49882d503b623940d28743011a02440458737208216dc4e489bb233a212c8d742d58116023c38289551376277416a87cf0a3d0c3e0ed88e5034a1d0c045808f0722185435289bb05aa1fdc130898304fe0c3c710841d188e25540c395c10276317a187c8e5011a024404589c9233a21543d3829a85ab076c472808d01161e9414dd1af12a9076e0d28089011a023c0ed829b12aa529c4ee86e70d2e0afc1b98982857f264414ec6a504fe35ea14dc90b12622774047829d12a9076e4aa81a503b6260c14d82a7a94e1bac8d5429b83b6260c0d28bd905d21d0c04680910116023c498890b04260a6c28187c70dc20c247ef8829127e0b544e49169293a165a0edc08f011a076a130c9bf12a906960d289d712aa272404680910b261714427885510a63f643fc88bd137e260c00989710e2254a439d83970d522d6c498824ba802242a100d1dd137d06964aa8703040224c412587210fa20692125c69b126108063818201105a20cc8258891137e260c11bc35113561a744ee420193ae024404591c11356023404783511306076e1b9869713b90696045808f02ab147c4ee40b78b821a8caf384dd016e06b20a9cc6d18c21b04639414b8e0a161a08bc3b51ae103e634d8ad4814b468c466409591ee1dc2002c01706be0014040857f0669018e5218bbd03ce2fca012c1430455001600280950b02005c646806300420094a41869d166d018e2c0857f1bce020400b82870a463b240318ec50f26052c76140639d9203e404580a51d86368c8b884630ece3b34a9a856f0ace154ca518e691d963af4760806308d502961fc93dc807f16042bf8522804b0084a418bd4800b005c2c080810afe0d9419a8e1f012a379c0028ec5004a3b1c1f984e9007e0a1c2918ec901f212d40538767101e1252012c017010215fc19a8365012a00147628de70b0215240528117005e4b9452e8ec3004a3b2208bc0170b0202042bf80a5066a0d9404a80051d8a379c29b8549022e157c76180251d921324a248e6d021e45bc6af8152822f442c44792831f2e013c07680eb22de34d40a940a586ca16c47f08b2b2066442c447804f1a890016040857f0b02005c29b82870e0a15bc2b68567000a13f42f391fb0f2221a42fa8b2b12de442c8b69087063900160029115021e3512002cec71cd23b2c0e58e1f022e018c6f3803f000a3b2407c81db096a0afc053876b0f0605541d48dbf154500164898e1f1d923b2c6f38e95000a3b1a04ac0811d22160400b809502622314052855d0afe0cd46d1802129060692052c01706c9025600b83650afe02042c080171d22025419a80a50042520c18740a59b46357c0859114812b3a44972919701ae05746a24081810216fc03b809503610206040857f027e14dc03b8095151616fc38286a5086a19ec249827f13221d1404c90b70e3e261a040c24b012a16fc7b4855d0afe01dc2c085371516020409f80170e0a1a9421a867b10b60a9c291815304c2080433b82370ade15b42b38403135a029401942618b0216fc2bf855d012a3da435282a70e0a01dc29b8a8b0102452c1304201802e01dc29b87050e2a350c18e82011c590a9e05d8fd7247d0986352857f012a16fc2c085231b3e119c2b38677236e249a125c57f00ee16fc3828260834b2ee45f08b6d22622cca040c081020e06ca04ac0170afe0d8c19b813f012a0504036870500ee16fc21a86a5034a005c8a285370e8a092c85a86911b223a3c17d8d3d06d61c547d7885884971c1403b85bf086a1d1419b813f012a05040368581002e416c13e83e306520a9c291804904950cde29b9555066e0fe47c4801d005e16042bf8017228a1c141a387151c12074c5e081830baa03b493588e2868f160419b80770b7e00741a38017228a19c432b89d4868f020408381b68673384c6b24337a41e14dcaaa8581086210ba19acd2d29062f2a154cd3f056909ee1b18f4e8407) (ReplayFast.packedGroup 6 0x33841158ca501fe1d1a013c64b0ade056438a802d004e01f489041578d92338a013c157004e3562146c0170b0d0a2e93b894c840f09447b382071a99095e9ce853c845f1a7c6ad41f783ca078c5e141dd97f6293c09d81f681e304e498640cd8d36079ca304085810a0a341498cc6810b32841458ca2810748c43828ba280eb258c59e828d1de1019e85e923080b301640428ecd021a3cb406d80d9253638046748ce7010620744e8801b003a3bec72884530c1e450c006815f04923a141a485750c7901660428ecd021a3cb40878f4f01e24a6c7008f4500ce138c041881d13a2549401a8efb1ca23cfc7e88eed052628a43b0807505d60772025d01f009643341c8959d0e4a076451d404b8d4a42ac80f80cd05fa3ea4025801b045e0b5402c83291ca238c472480011c9a2b1412b86010c1e003420d8e4b294a1af47294329a03e033417e8fa9045e0b5402c832908463eac1d6432980920ca477d8fd11676086c5fb43298092483409c8581209d03361c880cc85ab407c1c895d9103a033687782bc80b3407c02c80cd05fa43341178fa900964834855839102e60b541f283291c6239240008e4d0c021af425d8e53155e24ec3108e4f15810ca61c8813502720ca402489f7156e16fc0db43298d4e108c7d586b685ab1d0c3c383e903be27dc561813503ca387a066c0590652407c1c883e321de0af420f80cd021e0d4c16a40598652183c80f8391050e3b341a280d301ae036c17e810f00b23cb41f182bd1e9e03343608f5506a745ec1364345a03e38041178fa91e7e012c728918d0ed642ac23a903d1e9e031c7a24329a03e0a1c1e48ac51d9a380419482fd1f52012c728815f14524634742876d215615ac3d58f4f0aae3d4a194cac507223cb4877841f021e388c6928f4e85ab0b547a88f2e85ab1af435f8f2a854313e4842429f87260ecc0bd84e1036206cc70a9249216d09860b5880084971d3c41a91c08303170435184a30b0215940c0853908ee10846cd90171a4e1e6c105847a841b09fc2fa8409057e52a2100d5cf17d2190a0d2c131036905562fa847a814b1c043904091a35609fc1cb83d10689023e178897a811b083488188612375022e59d8a1301422b5a044c1550112225c377808f02aa08040468089112e1c3438d8655120a197404588b90ef624b2047c201011a02244038d60811b23bc0aa8089112e19ac834408b8112225c0aa808b20d20234047820102aa1c241b88089100e181a045c089112e0554100895920d222e49af88070d7e526a044c08902aa1bbc048821101160dcc044815504020f240d281df0b3202947f141a584020f244e3409181221f740aa948304c1029642681550db21c34150409181121bbc0aa408b8f920804045808f01220294125891f034a2502125c0a5105e1f241a9829f0651029604487f10f92055416a8911125a26fc32e864f12321c6c482870d0bea4f7c48a4091907a02243ee815512224ec418f88af12290226125808901221e84100857f0ee20204052424b81121f24100808b011e20f4488408981121fc44df80910fba0d5448c824b2762005c4ac424b8fe226fc044824b043623c21aac7f10f92022c047851f04950a9e09f8953160a00ca14dc6a3093a3b6434540898112080411bc3c901a1076e37b8309064204c47c4879512a5022610088a1101a1f74044827f03b627e45c7838d06a209fc1088325063e04c418491db1ff2483c35041db812208041e48004812302440ed89b481230a9c1a9884d0fba1e8404680910116467414d821106aa0dd411b91af064a243c46e437586a20dce3f881552906092a1aac091011a21348ce87f10f4208041e4808b134624f44df91af12ee166446a429b81220234426919d0fe208041e481550536077c4d1859912ee26fc49e429b81220234426919d0536076c4e1429b84020f24251835106aa0a6c05d895d072a11b443d915486ab17244a542d585aa08021a9c7c90402022c1a98355123e243447d435586a61f24100808b011e0d5428f890d11d50d5648e891101220234426919d12461fc43d0808b137e46bc48c849b118d0d4e3e483298402022c0478328854f1f24100808b011e076c1538329907a24b2153c091011a21344da919d095e1fc41948211054d0ca610083c902aa077c4e1859904950a9e3ee82611296055411687fc85430234048859512c908060aa870902aa520c100929312010a7e048808b0d3a47b214dc7f10f42023404589bf053509864b593b11295092e4a589bf12f908de0468091049508061008237112e09840aa9483112a3dc441787f101120244045896b0e1a0ca44be827f05420a7c1cb8cd9054e02ec4e791c1134d0a7e39e931f053d0ca6046808f06e90a864708897109a1f743d08155011a0244045894b235e4ec44da82110c2a077c4e783510b26270a14fc6a92826241214dd1af11a509860aa9483125a1a6c0aa9483112e1f24045808f05420bc4480424b928246744a242378402225c2e488970fe2252c4df801312f908064c581dba90605520d7c7ef20f505de37f8d6282ab05544c7817711ca0234045808f035e24c441e87cf0f4a26c20d7c1af02aa263c0ed8201046e260c13087f11b92242a100d1d302aa263c0bb88e5011a022c4d841db8e0625520d7c17711ca05544c789c9035e468c4eb824b02ee)) (q (ReplayFast.packedGroup 6 0x115416d856b00ca01840ac815b0c1e1cb439787230e0a1ba40948fdd20e2385c11389970106057ca87828709be460475581bd032e059462e41bd99de33ac67687931899065e07d8061059e049c81e844102ca31a2094cc9f195e32ac6538ca9195a13bc1678129087d057e7ee89af044d051600486e502060104373814480cb0024372810300821b9c03281458ade1912032c0090056040c020860f0ade15ac2a98c39184e308c6198c2f09de0194167867908aa120c2208c37025320841b8402b8206002404380410dce1b941ec802b185a15bc2a986448057040c00480410dce1b942b78645010e00a41da810302b60024020856b025200acaf24129810e0f64081856b19ca15bc66f8c8f01f600240068029076a0c9c020860f08aa11f424181c519ba338c65285d920e205146254103801200a404380410dca1bac1ab83d92add002604383c90082183c00486290c5e057c2a99561032e0f640818129192a327463a8c9105a6072433c845508fa120c6498c9701fe0dd2094c70501f605940b18c5718fe321463e814709e20b4c0df8193024e04a481e87a9088207c422a90e8820701042a9860f1842308c61e8c33185e06f4169867908aa11f42418c31186e040c1ba419787e631ea0afc02906961cbc043872306820f92088c4890cf1002601480090682044464d8c830e5a1cbc391872b02c6057c61d905f0de504460148009045a0d0402086e70e0a4834276904f089a509c09c8d170a0e04441138779024632243d88c2482231c14020802909da1134116904f241a05cc04386eb0e5e26bc6fe92cf20760c349398443250217fc6084009808200a4043872d0dce1cbc39187050e5633a40b9822d02220bf490684ed209e1134a1381391302051c9b584450c46002423689471b750446113849081c7307c0b18c58805300a484c83630222065c020872d0dce1cbc3bc8223159900a602086e701c600a497d8223891209b2014c02901d60d8c0cbcc2d191e1cb439787230e5605940b18981203a31ea014c08705fa0bec014872f0e460d8c61683e5191e45340b18c7a82231cb439787230e0a1cac0a3852481c719e427682de812f1b9c325826d09d9021e088809701c61cac397909506be010437386e50dd20b648aa90d104463a2c043917d04da36b4013c02702b9044604b835f19b6038c37591ab0481038e84a835f044e329452f84a5244a0e7c66d40978dca1bac04b82d905ae53f204bc04101a2455486890db050e021c307870508aa11341b391cd2bbe323c6718cdf09c61e4c0b1844119ba31ec40c81590ed253148c69540810f19e4276836719d100ae39687050e56044404380e10056149a043c6e70dca002444d40418ce62b140718ce919360f6467881bf010e14f4373872b05660a1c17d809701d63e6c79b8dd51a1a497c1a691531986314c65880650c32010407a8cfd08021ab416980eb116e12bc25685d30e72342a04bc0e3010e0acc17d828719d2326c1ec8cf1037e025c39686e70dd61cbc39589af09be3cdc8d585d124be0d348a98cc318a610746588065059e010407a818d05aa321c3b481970145038e5628ded212a021c07186e70dca1bac39591fd048646b484094fc87e730b40b18c8e810f520c0438ac50e0a41a444b8c03038e552a043cac50dce1caca7c8f37010e1a1c3558d0c810f1c2c373872b29f20ba46ea8d030d16137c354913f0a0a341c67e83f3010e1c6c40c889d104a1d5424a84b30d99021e67e8d0713c2131c22a92f1010e33da04bc6e70e56025c04c86908a83048c62d4525875a2602281cd071876140c010451f844e1c141b18c2d194a003409184a504aa520c55a8d9d14f10cbe5a98b0f14f20cbc58f4503a5e243fc2328cf689ff09e4a7c90b489fb0e7485344e1872e05aca3d408d8b8a023226dc48d21851336783880d02ed022637f808889871aac387888d116a172493e909710ee220c0e690210d9a0b3c1a940af815e02d486f83131b2e476c4c8817f00d9008626180210ffe232a261cb3309860082264c7030113524404440918b8a0242261c1e10ec103de07b829305f1129e04b8099228d11de18c8b0488d71dc43a893d088cf1dc488f867c88a3172434d8aee889f071c836443b8b7622ca0a8c2e904220542218c69912f110be2bc87708847284c9398a2c883f089c21d441d83663be40db441b83be08443ee86fd10ce281c82e83a0825f04bc01944159466237c3b8440396be4a445154345940e4e1c34c8b6e82034d7c8d284f3073e0c2c40687e50eb20f341e793b11f9a04040e0834884a74b2c94841cf8d5619342f88697064e1bbc0e792db0c224164899889d04a621c43aa87b70c36501c271810506890fe61c78ae8845f087c11743e9977e2a5c0f08b26877b1a6c44943999fce1b846c340f98d2e03e217bc21310721d82044c08905ed0dd60448a0286e7022495943718112553a1aac0890eed0d4e0448e6e8693022471e43458112492a194c0890ef90bae04490c685ab02243ba41298112208a093c089103501f604487ba806f022480840278ad616040938125023a009c3418f230e5e1cb463181b10759009e01384550ade0564092802f003201f47a78ea91e8a3d2c7a980370b1a38042ef901f095e56aa03ec08908aa04a40938115003200b42448d0f0c3e003466f8ce3185a) (q (ReplayFast.packedGroup 6 0x33ea053d2f109160082023c0470c1e1b9c372863f0cf211543608cff19f232cc06390b900c9020e030805f000618bc31d8d070d82343201ec06100be000c01e8067987618a461e86c1186d00f6030805f000600f467d8cfd0c521b0467f403d80c2017c307800300121cbc395803d0c52341c9788021091608f415e8cb12b0200ec03280671a0500f614380610c1e000c37386e50c7e19e422a8083010a029c67c803d018e206441087690eca45c40328c55205a32ca053c6c100c1021600495971a1233d4163837519c60d8c19d834119de0724640408380121cbc395823d057a56040418cad1a0200ec74d806481071b046598d0500760194033d0b92139018600480030c1e017c6158cd50c5e33443148cd719a6019c6248f330dce1cac6658061199e5604345406180c203fc00480c7207a0d8c19d83410d5e333463c81c9024d019e0048cd519a603fc0338ca30076117c397872b01360af40688123009212bc041829920d9020e05383fb0ed5019e004823d205a089c6678c49050e25a202fc00900be30ac0018cd308d20084325860f0d7a335c31d8cd1091611a4004823d1946098c2718ad280bf192c307800300be1afc3648d090c7633ec2308021091608f413280092b2e1cbc3958cad0076464c680958118a20af414990cb0245017e00186c9186d003e32688f48007003c276800f02e6000c004872f0e5611bc033805f010613ec1728085057a0ad408580c301dd02162378067010a3bd495280e380260342061c6e929824a92042c46f00ce020c17284fb0d52003c0b980030e5a1cbc395912d01c6021408580c309ea0cdc077801d13a605f428e40e3801e1cb439787230e56038c1168f7501f60e5c21c40fb9eea520c46c83a515b9038e08c800e810b00240428c4918860a24623408388de003c325807d8dce1b9403e405f88de003c32586e70dca017c03ec63f1589017e237806705ca017a033c00f0c961b9c372810280bf15ac007805f0bca13e423c846f02e6192c37386e50dd61cbc382872b0dd201f496781d3207e5524205806709ea1a441028ef522fe02e40a3812e80cf0024397872307ce000c395806680fb0024397872307ce003c0b980030e5603bc0858067857a034202fc1730e0a24ec2b5810b02260eb40a380e318ad003e001800900be003c22a846f08f2120c0238cf7187633546588cfd00ca1d7440b843f2252183c27784f11a164494686406584be2582020ccb100123354397872b057a314c09190cf095e4c02007c02100ca19e4007804100fa326a032c6791875017e032805f18750196032860f00121b9c372808301f6115423784790906191467e8cf719aa0fbc12f80fd22ce1d743b188170efe10f4a6384ef1a06342c04c8067193503ee33c8ce900121cbc39190908107000c02f8cb080cb19cc6788c3b1936019403ec56f02c6320a032cc9b1876000c658803b001e0192033c00919aa33c41e582c50dd61cbc10e87d501ee33241438c5305ba3bd408582a1070501960df800919aa0b1412f80fd19fa010403d83550ec613c4274877f1a1a340c10e86871991011e0328c31008e3092001c0fb0005013e004825d04b630aa001c0030c96020c37386e500ce0514027807d0c8a40ac08a8c5680fb2b14001404f8106000c0338145009e192c22a86e70dca01f40948c1e828b192c00486e70dca1c8c3828ac5075a1914817842d06cd01f603e814502c2319a0a2c64b0dce1b94094d02b02071914562407d86c6053c0b0807d001231a463091890eba205c21f860f158901f6116864b0dce1b94375902b0c8a0d6c29e94fb09f6441a033c0032ae2013a001c04f08de013c22a808300121cb439787230e5601f40818cd519ee33f401e83ef00ce1bcc0b08c83022a330c001875f187d0456004872f0e5607f41a092a501470b2411340038012335407e8cfd0e5a1b9c372872f0e0a19146618259000634340518cc922020fdc1938115228a51441d640a389f63742033c00919aa03f4382902b00ce051c6619231050e064c61f81150ebe0fdc3b48cc901460aac62941038906013a03ec04f090630ea027c0210cf2013c041867900121cbc39584f709da30ec66a806101fa089c70b828708a6183c2b3856f1a16320c0e581030c76330c12c807d09d6340cac78687057101f6161807d21f600da081c72d0dce1b9439787230e56190481581610de5020e0418cdd01f7016c004872f0e0a1cac1138e17045610cc26981d8810708441138c2d0106017c674408784b20b0cb008c3e8107002466582870e0a09948c4920d0ebe1b143b48083010e08b45638ab7082e190c558888913ee02ec62540878012332c362920d158a1bac3978885010e520c3328a90810f47d4542408380121cbc39183ea808301c4020845a80cb00f401d8ca8809f17e4020c0411aa630ca020c45908c230c2015c0210e5a1c143958d071876115c67b842b1d26575c0279122801f1cb439787230e5630ec64d816502c61bcc0078c82805308b41b140098082183c3828029064e00240818159005601940a2856f0ad619e422a847d0906021c07d8083038a00ec65e8cbb1982463c8a78165188a513c62e408780c2322c64a8c911932325c64982cf039a13bc07f843f10420ca2041c145010e00a400486e500561b9c02081030ade4d6c33c848308fa) (ReplayFast.packedGroup 6 0x2cb201ac3ff073e1c3437e871b0782225c450880d079a1aec433402b8caa3ab2014c7090ee24d840d54009820a07ac2f04003807a00ac001848500520024014800308ea01f2015c0350052000c038872d0e5e1c8c382872b253615bc9e386571a1a33f40158d7d0de606dc5084035806a00a40018039007a4f1c0208ac500520026004803a8083043c2f2915a807b044400140398ace00d600190ab000600d4088872d0e461c1401c95e28077343466a86c11a0d00e6014800308ea01f467e4035886e345a014c0030e561cbc0148227009a08ac0ff9012805300d4014800300121cb4397872b090a11fc244901f057a137415981232bd6283201ac02900060024396872f0e0a1cac40e929b07da0af4333803b0a8100a601c85c3006a1aa40148d4e807300e438280030e5a1cbc48b4039800600e4242803b0072000c004872d0e5e1c8c3958489007a318463686c90de500f638283ac80771c140a340398296000c3968723215617b201ac0030e0a00d46718039004200ec231845d19ba431466f403ba7b600e60018039091233a201cc0091996055c01ac003090a19e45174003807a000c00480470c1e00ec02780411856331c65b95970f6640a43ae803508aa3eb433c8cd4806b0024382916700f6328c01a803920ce05246304041809e00ec023860f007a000c004872f0e5601041139067050e0b2400d81f300be565c0328cc1058656143db90290fae1d7417c83c900c211547d686791a0d019600495970e561cbc11382c903e6006c14390670c1e1cb439187050d92019403383c900de01ec01c814918ba1bcc0a988270c4e31a2037c75d0ec640a43bf958505f20b0465a406780ca1cac004872f044e0b240f9801b20ce183c030875d205256141b3800c80cb115433c8f6480c31c1403d80390292550202fc03b0e5600243978041044e0b240f982b9009e011c307803d000630dc61386c90d82561461d8c3d0f7a19e4313882108aa019a027c03b008e00f400180090e5e1cac03082270572017c0328c37184e30b4614804f187619e422a860f06c60c9c88987bd10421b0461e862700cd0196382825911f231740b28c8a80bf00ec004803d008e000c6698cc7196e332c0278cd50cf2017c23e8cce80bf183c004844d19a2031c40f9019047100ee01e8003001200ec11381ff21160a1c115805b00be01946698c2b196e3124667804f22e2119466a80cb004211cc668406580be00ec0ff822b00b6089c143908b007a000c032826504b233046228cbb198645c433c80cb08e632f2032c0030076422c02f81ff0456016c1138287008e00f461b8c27183630c4027806e80bf1cac01d908b0e5a000c0ff822b00b6137402b8035044e0a1c023803d00120d7402f88cf00ca30dc60d8c310d9201be3609171187630f4065862718650196395872d09ba183c38286fb00ca33046288cf518da0b0c550845500f6021c079876303361dfc9d082f880cb183c36486c100ca33dc65d8cf9104e189c67940658c1e08fc3ae875f102e1da4063917118a631543138c4e80bf00246698c2b1892333c054823e8077011c01e8009008200ec04b8cd4807700240208ca3007a32dc0fa8c2b0076000cacb8cd300c2011c307867908aa459c3ae902904765624313918f19a1010601e8061008e183c00180090e5e1cac0328041186e309c36486c12b0e30ec61e87bd0cf2017c313882108aa0af4033cc33298e031c61a4041808e00f403080650c1e000c004872f0e56565c0208cc10d921b046618cc50cf2017c3138455057a32f48b3875d102e42740638cbf2b0232ea020c047007a0184032803b0c1e000cac387b520521da43ae8c3f08aa3eb404286791a0e010411f8d1f19ed0196307803d0006309464f8cad104e1b243608cab1962189c659406180c201946128259193d019612f806e80c300246158ca304aa32da02fc0470c1e19e422a805f0c9600f400180091d6a01846158ca3196e565c0e2916702461c343ae8eb720524a9a030c64b0c1e1b040308c25193e32cc41386271955018608281230782353c16284e5039a0d24613803b06e5017e01e8003001230dc6608cd3195a565c12c80cf2b0d011e01e8003001219cc5628c3b19aa341c6619597058609643608d0d0a06115402386871a06017c658871d22ce0c9c3b18ded0efe0f2417c82870a3d017e113908b050e314c73190831499011e56286731a0e002466a82590d82343436395970e5a1cbc39187050e56332402381fb00be084411380610a7a2b1c8dc88750fca01941939101007223e4379406594f6002466a8ded079241743e040618ce62b1466480470dce1bac395836b20d20b9c8d5889510fe09cc3f39059064e386c197405f808e0024397872b19620ad40eb9483024500f600180090e5e1cac118803d0ce62b1492f8c3b19aa341c023805f19620ad412f812314d2299c36080ac80bf0024397872b03fa028a023c287044e002466a8cb10512332201ec06100be000c033805f0106021401e80610006019402340858006115433c92f080cb089c30780650c52341c67e8cb104be5362032c0d10792089c30780650d8232cc12f803b231e33fa032cd0919f632b4163825f007601943ae8763102e1dfca6380f71a0256046284047810600f4113806100be183c00180a70c5219e40238455010a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f749e48b751cd60fa201bc059006e01ec8e48897260e03c4228407b8afe520c01b802100f620e456c407b8042520c02c803700f6010404291c9113e219444a87e71ee2225c426870d06160ccc04b809d0b8a4844043409d8fba4ec43f88af90cfa4eec14793d0812f0084a418059006e01ec0208085012e20e457c409786d20c2c38691c9112a1f9c199889f10ca3dc444b884d010f1714a9495531b06276c9f283ab07524744289837105d620ac3cc81750b26164429a8494810b472444b87dd20c23074020948316fe2d7ca0785c507161b84184900080f7520c01b8059004215fc8e48897113e1f74432807b20c230745bf8b5f010a250c50d40859f2636dc2b1407ba392225c3f88899112a16c401b8131010e01ec1c981b102d6060ca4186fd010a025c3a984e716dd025e2738b9c810f04c48e4889724fe039c02c94830afe49fc3ee8181010e22548e4408788061d4c79a408591b2415c56e407b8a7216c40ef910d05dd01ce07689b8806f00dc03981df0422520c37e91c9112e0d144334073806e520c03d80590042472403988970fba2aaa039cdd900821c2403985392b321fb2039d4831d3e02148e48897113e1f74421886500e615442a69285081a14bc4248040810b520c5bf8a531ffe0652041cdd9008100de03d80810b0d002626095d10012070401b407b8006529c03d407d8006529a03dc0030e860e44a4180210d4a185421a90410b720104384807b148e473c520407b80061d0c1c884350312084430a805929064e5c5ba84ed1c350166a418a790cf20084337836300b21d22039cb4125122dd2038c0af100501361ce881280830104a41804c8083010455d8b7b009a17cc45088951ee22dec0388bc51a4204045a4404180e201cc020804d0dde22844068bc515760bd41e6839721be0e745d4407380e20342020c07101a201cc108807100823ee402681cf04221a5c02083950dde22743aa8897045a01c437e807b04362ca45a584970a6609fc58d407b94ea3e145564073809a1bbc44e87550f7e225c436822d00e2010406886a500e601ec5948b4b14ea1c5c2fa82f5165e1a5c36882670d52183428482310d161924206923f0bcd01ee458804c80e701347c086ee80e30134a418071175201cc0098b7b15ea2aec02687092526225c3ee9401169101ce0388ba900262dec5a4804d0e122aec94988970fba01049d28b9880e32d2455d804d00e22bd4109866b297101c655d804d0cd601340209069255652e444b813104221fc40da85eb27a101be1c783131b2e0e0449c828102f603ba033c51921d5019635486ab04ad017e32f87d2809f143401040478dfa225c44a88a110ce3dc44068e651cf1010602080210b02011c033805f009d011e023804f0e12282c0f1806480cf520c0274047809e011c5948a31026a2f149a38a98809f011c7cc8a5117922d340f181350fbe516c5be8bab1822013c34b81e3214e0a14ae6404f98222d34528804100422bdc2c088ff17f90106027804080cb3d0c53a404180ce011c316804116522d340f187091fc6225c44f8f0126ea1e843c787d902ce070c08d835902f10106033862d008e01045e48bfd03c603c43c587288083019c31680470e12503c8e4952d26fe0c2444b88a10422203402086630c0635741f48ba114e22bb2020c0670a86010202fd3c917f50106020822d213e2fea027c57f008e013c0398b28809f01bc505804f163601945c4805f100d01be032804f00de289c4f886df149d01be0378ba9073a23f2037c1e70e061a5c27e81e115190196027804717861dc433e8c090dbe2ae2027c065009e01bc55c8771008e2f0c6048fb7055901be037804f008e01c43ef8073953207845e24071808e2ca453a81e7099a2d22027c06f00ca011c5858b6516f22a040f78807009e2dea037c0471462019450c8a0b13e20e7c1568a4e80cb0194033c9f11416078452740658006011c189806500ce262457090df072e0ee41dd91db22de3dbc5e28019005e17243a688b9263e2f1a033c06500de2bcc86f800300de302434b806515e627040338703008e0c4c1cb83b90776476c8b78f6f003200bc3a6948f181501be033806500de2bd40f08a6280df000cada838d03ce0c4c02390df23b609fc352839707720eec1e891390b8e3dbc0bb8019005e1d34607406780ca011c189877115a22ca413f86a516920f440bb4065808e01943b88b29019a1bfc5a4406580ca1a6c3818867100e011c03381f71cb1019e0238bc480cb011c0f082a5153101860e390d2809f086c4c94047808e004c030804f008e1bbc44b822d21a6172434d8ba915ea005c18681dc80c3013c02386ef112e017e2e48b48809f000c030874300be2eac027839114a22d347cc813520c21f94a578f7b17dd01865a6805f17560c34027828714a2011c00b8bfd2b9e2afc5fe95310fc621943d2878f0fb63dc434c813b181a27149f78ed703ca26f4804816902da139428a86b903461cf403983a7116d017e027958d008d013e55f8af70d363e644468fd9169a011ca7680131755011e023804d982216845a64047a9062dec5838b49149e04d40cc404194324ea45b9403d8bfa00b4141831908ee11ec9c54039a90600d451a870d00720fa4596830b02764c4c3358a9c80774e742fa809c80731c342c080210cd21c6c44b87dd2522) (ReplayFast.packedGroup 6 0x6d45d9932d02c506d60358bd1292e033a0d2c30d28422b1a0c0c53f16aa01ac0c0836f093647145d9932d02d607120c0cb5500d62f442da839502a2525c5d9840f1f65058e1868f95110a04dc390904b0fca0db45f88289072a2bfa035c16307261d0c03581a502c7058c0c0807d036a05ce5d98b5502da05ca0dac0bb00fa30547b681b483033ecc5aa89df0102301409c81bd0385058e1c98c150b6a277c043853902c62ecc0c18a8b03623f3c1534163982a021c4ef818102c5072614b934f0f461e947ec880b064a20ec1e940c78afe295c09a8695180a07242d781cb176641843ed87e30fba412c3d288071c1a3a240b58bd1235246bc063829115fd072e6dc83511f65072652b804103922ecc6dc8fb310e606bc5e841c9980a295c09a844282db2ecc1868c151f6605b452b858b03ca04d402083210b66128c3f187a504c206720b6cfb31b722ecc18680bb02da0204602928b2502444402041c196aa004c0e08b851b16295a0e0cac716aa0e2c4ef8013170a07045cc86a5037a09fc0128143256202d40dd906f041a33641ec820883832bfc1b78190834b2d549bb83c900fa05dc7d98aff170a1264563417797a201f45e88aff16aa004c5d983bd158d05ce1868fe702db04e40408c0482c70dbc5aa91a1110905460678bb302da05445aa80770d4a3ecc4094151819e2ecc0b68176819f033c0b68c1513be07040a88c15038205b40b1836f03da0f3c85395051009058e60a81c102da1a8c24d804102c60f3c4038805109a3dc43a0873f0d521b649c6956b0b1d058e0f68c1482a30c4c0de91db015e01040b588e903923ff2067cc15170a033c5d981c103da23ca067c71102da30549bb8b55019e17149f9952925aa3fac34a88b9117e084414a87f115fe01dc74c40cf96aa05b41e480410b3e16d429f85c30b4e05ac067816302e641340a8836e82db0f24996816d182a07042ee416d82da0f240d2932c819f2d540b581630d2a07145d98745019d07264038805109a3dc43ad41c597a205cc243904d052a2bfa0b1cc1517a22d549bb816b02ba01040c18d93176505762e293f3114e1b64a1f400380062f4405d86a7034a09fc474806505d2058c5aa400382ba1c94001815d0e4a525c0208fb317a205ec0bf816b26ee16ec57f923905e60e5c4338883073e2e141898719071219fc9ef80a3180a1584238850922d505d67d9815d17a205d45c284c916a905d65e8872526ee0c4c49c83972472000c57f415da92e01041c785bb01ee2f440ba815d072e0e7c1c18313170905d62dd80f717a22fdca4b80411f664ddc0b5817f02f615fc602853102ea16448ce848d037e2bfc91c82f3072e0e7c39c8b851bd20e2425a826b261106fe0bf827f063a124c34781bb0bea47f20bacfdf026e2d520aec5bb01ee2f449bb923915fe16241c7880904fe34ac8ed83850bce0c4c18d8baf02ba4c5209bc703114d03360668bd0810f05d40438a571b72301409b81e526420c449fb87210082170c3d393b92499021e6028db9010e2ecc5b18b54810f05d42eb81bf010d070e9398bb282eb0dbc5fb8c0526422bfc0ba8a570142153a0bac1c326420dbc0e08bb315fe170c2eb8a2329aa12345fb824b013605d4098927316a9070e5fb932111ad07062eb85c322ea288a0dfc5c5180a4c846dc81bf17ee1a8c77f41bf8a1e055c5aa41bd830616d413f8599216e1c7c3498986836b02341a38040811b3014188808d14ad06be1e48589032605e45d9838d0d4e09fc01e8065034a37340b1c27f0d4e277c1e692d3100e1b6c388938d0fba0c7c5c281630656084418990df135236420cbcac726ee065c4039063079216240c98179034a2eca0cbc4af1f66219a0cacac7032a4ddc1e480d1032e06961cb839f21be2e120cbd063101a52bc1a88bf6832b06540cb419b826a295a0cbc3c9265a418a0cac80d22e6128c7d980a5031315fc602417d890e3eca0bcc04117a20e7452b816f0afe30145aa813b2be105de2438b5482eb16d46f281b7072a03420b9c1af2a0d05b6a3c8afe82cf0e349ec8a0882c70cac86f88e90166365a0b0c6a70b72031a0afcf3d1e721634752415b8d824d220acd05d20c208440d2400989823b4c25e84f3058e00220abc1391fe1000e001843a82a7000c154414f800622ca04fc003013d004600180108297000c3a6414580062162097c0032081039600180e48253000c55e412780063ba208dc0031191046600190ec822b000ca704113800651f2088c0031ce1043e00183d4820b000c72a406b800601aa081c003140903fe0018e0a81fb000c72240fb80060f5a07bc003154d001e001800681e7000c6f040f180060dda077c0031f2103b600194d081cf000ca5f40cf80063e32065c0032369031e00189d88187000c92c40ad8006486a054c0031f5d029e00187368147000c37c409d9f4a50a410b4097a8522d82048c6a52b6a437c13f87c512763842043cf930081021609c833126fd01460288271173501662d98040806f520c01ac037006a01645b38b2d0072020452f938680f7000c8eb90e080b3016401b80d080b300dc01a80590072286c587807b16be2a248e4407b80721c244b68a1b0d4a09fc00285370afe16f44e3835113f2475c5bf804112a6024202cc081006b00dc02c8b0f006e016401a8b2c80b3472444a87e7112e)) (q (ReplayFast.packedGroup 6 0x4401490ce8023520c00880350b06031c35180290e2a520c0088035089a23b435491c9112a3dc4a418f591eea170c7f98d672aa60102078c6a31f5641ac1fc40c7805203440a180f1018d050e2fa84a701b203a4140881081e3520c00880350d46050c1c585f5078e128c455847b0b663a74400871501e1031e06386a30286520c0088035088e113438a85f5094e00a402391c9112a3dc4335815316fe1dc44438af882a7010499d9553072e1aa43c483f8818f520c00880350b020e2c01485f5008e1bf401e8249018e09b4745864b0ee5050e2dc80f681df0e3417e89af130e06141c24029828624a4354827f0bea124c4c8838d0d4a520c00880350e2a1604226802902fa3bdc54381530c960ba40e39408805317d40a18493071a56f4a418011006a1284014842502c2254c3324029828609fcade802901de02ec48d874507ba3362014c14306a201042fa9483002200d42c089290d520e3401e818904da192c6a785c50051050e0089483006a06040ca86a9008e19ac0a1816120d222547b881791fe6353caa985c30082128c74e41958bea2c920bcc0470cd641a444a8f710e12520c0088035089a1c540a181790bea1cf47bc86a912e609220a1c18102860124a418011006a17d438a853f089a02a40518189150e3a2c32586a9299a17d438a853f014611346eb857c8287520c00880350bea01040a181890e2a11341368e8b0c961aa47bc8d4f0b8a160c7f941898bea4a9412486b301a9060600894832bda011c0c086a90cd60f020c0c7150bea004406a92a5290600d4226864882ef1bf41d0888c810b520c5968757163d0046030857f02ee0c5c18a83130dde22547b88897109a1f7444c85f50dfa004425386a3010a105417088a9094601044468935078603e422885bd08524da2042c28d045a16042274011a19e1a940bb8317062a0c4c37b86ef112e1f7438b85f5290611ac20d818100920844008822b00b6014caaa818920ba02145d24189a9062d041e18de5008106060bb83130dde225c20d86a50dfa1d144339165038d05f605189910926101c1c6849304fe03ca0bcc5f5094e03640748279102105de2fa8d4300c105c608a8f87048a043c1b3416da0d2225c3f887dd297205644f64129802e0342004c50f23860022066d1c9113e219444b884d108629f2023d48302e2011c009816c808f520c38480cd13ea04a4023816d153a00e40f38a83045a41b48d987cb14c103360b6838f2906011c06680410b6a060ca18900302ee0e5c54e83850366422c0244177819a01048e488951ee205b4a419003234a0e5c3238a82819b472444f88652906011c55781290b8a1302023d1c911323c7c8e49483114220340668a9d02da520c75a81a9008e2a0a066c8951ee2520c481816d02523ad41a880cd1b5601020b6d48302da2a440bb8ab527524d5498389f502621f341658eb482ef520c548816d2392225c3ee905d02ee160400b8a6705ee05b20bbd4830b0200d20bac5c302e7359c0204129825205d4a418a79158227d40b9817700262a420bbc6ef112e1f74a4195310afe2ad20b9c129290627d453c81750dde228454e817323222a420b9d483153a05d406880478dde1f2c023412982ea1bbc44c94830dfa29e40948a9d01a205cc8f38aae82e71bbc450880d112e1fc43ee948302b202ec54888e92786437a094c1730e8601f409490ce82eb520c0b8c03514f22a0c2c0817082e7520c56041719b3a2ad20b6d48314f1058e35282b50a960aea056c0ad029500562de95210029055e35384d9171a135a0a8c27d114504a61c985c1023104062d2804080df0bb41cd40678d460e3cadb83130b760b34037851b00ce127409440cf97062d4c0808bce818f38744fe408da0ee06da043c50523c901ae5d392731689000e04681890006031c5e8806b00822d5404395c51765031e5aa80871766295c09a90611fb2031c381888c818f02340638b54811b021c5d98b55011a033c0438172819f2d540438bb31b72168a046ca57026a05b2043c0870302065460a8a5700062f440e581b516a9021e0018bd100822d540438a57011a305418881b5180a36e400b8b8504a63612046cb55010e295c09a800317a2031ca1480131709021e5aa800317a2021c03e81771b722e14a2a8188810f2d549bb89df182a288c0468db9010e1c8443387e511724b5c29e858110d200840ed86dd2071023660a8b550082000c5e88081011a30145fb8157027227cc25981c0819b2d6c13f86a50d1e41fc4ce400396aa0f2406880cf0006066c0a8827f14ae033402083c9182a288c81b8ed502e22e140b595b2819f0334020800314ae06bc0cb8bf6800705441e480cf046e000c58a817482a32ecc06680410792058c0a88a57206e1fa20a8c16317660f2499681510349058e1e4932d17661c0c0bc85bb02c62ecc0bc83c9265a05f45d983c9265a06960d28afe82f303341e4817882db05b493941c383923dcc9fe41b5826a50a49f68b8527ea4fba0cac57f180a072c0c08a570c722d52066c1b5032a070c1cf8b85072e06041e4903714ae2d540668c050396091c321816b255e048a066cc1503860e7c5c2937703020f2452b8017019a2bfa0e1c181182a295c9bb81cb274506d61e4932d17662d541e48181033657c4a2d816b1c1a40da0c0c5b500d62f449bb8b550302) (ReplayFast.packedGroup 6 0x3ce04685c501e63b3c0e040f381e607a42e2827f0d4a004c03281b50e221cec45c85c9000503ce2e285d7011a0e341e481e70e8a03cc42081db26ee10c2079c5c5264210c40ed86a704fe019400186970b921fac077c8b90195002e32f869911a2220c4178413091e084437f84550015032e1cb839d26be070486f81b480171a64010850d00160ba4a59400b80ee1314005406380c6200c352838d1f76344413f80cb132203bc0b140cb85d207fc001827f0d4a1bd42fa91ab0462003c1cb89a909521a3c35486cd26562202031c27f0d4a24940de806327aa032c37a824f0cf5032e1c686a5124a06f403195570e8a4f5413f91ad0926264425589b312a6095c711406383861a944928211000609fc0318699071a46b424986a90956123c8a48021019636bc85a80ab1c46042c748895301e6189431b848a81970c1c06541c38422000c37a85f5235608c41cb8e8281971a94492827f071a124c4c884ff01de1d14065859d23b60e1418994a30609018e03181dd0006072412985b103d6076c09d85af0386077c00990df072e09120e1c1cb2851018e0e482530b6207ac0ed813b0b5e018c009825480c7076c0eb81c903b2018c0e1425384a6076a12bc53f0e2a028a129c1c904a6077c0e58d8a84ab077c0e5819101c5094e001801303b2072438181cb111a219c403825303d614e4a40945f03ba084416842538626190c47f821114e20772127c1871f81056632f8020809b01340ac424d88260082022c0a90089092e067942911b109260ed821f03b9010e9d382d0802b0e3401e80990172133c0198015023e010a123c50b004109160ec8063233207220d0d321072e0c4c1c387211f2a05ac3d3816d03f20682121c1ab07d24e8c023406b80c6429c0ec4011802201aa001c0110005072e00881ca813b004404e40978022025a032c01100c908fe0088784847b0044211423b8022107a11cc011085d022e008808a80c7004403142038022080a119c011096d085600882148463004429e41238022048a116c01122c5089600890f0844700447e2421d8022442210bc01127d1083e008927a841b0044600420980223a32102c011044907fe0088fb283fb00446dc41fb802218aa0fcc0112bd107de00894ea83eb00444ab41f3802225420f8c011125d07be0088b9083db00445e641eb80222faa0efc01116e107760088aea83b7004459d41d980222ef20ebc01117e5073e00889f68393004452141c7802229520e2c01113fd07060088b20836b004458841af80222d120d4c01116d106960088b768337004456141998022241a0cbc01115e106560088afa831300445724181802224ca0bcc011170105de0088b9e82eb004456f417380222e9a0b6c011146d05660088a2c82a7004454940e380222ac2067c01115ad03360088a6a811b00445094085802229ea041c011153d01c60088a8480c3004450e404980222ada023c011149500e644688a71fb2412c0ac403786fa4dc201ad3f9008100ae29c804080530c4c05140258b720462008c02b006a004401480370022011c3359069112a3dc444c802529061bf40bb91e717ea52d45dd4037872a170405d8fb9006e0232014c011008e19ac83488951ee222743aa8035004a00aca41807d005201240b68bb1007219f2024c01129061dc45a980398d564b6caa98174805300ac01a807d008e19ac0128011290600e4024816d005101263b88b9316a500e601a80250056520c5ce816d167100de35285fd12e609f427f836a806b011c01a866b1d0d00d601a80250022011ca4190c115f900d601280350dde225c11686fd10ce03e48068d7708a100d606886ef112e1f7411680250056433c3518581124a0414010837f01061052012c0350056004401b80250ce600e4030830121523e6c113802b071e011c024820f01fe17042c08d3b07c20f741a18a6f1a310186008802b006e00e43398025008e089c1b1954c80734a94126824f2ab1009613f86a50056064c0088047158a19cc49281bd20d222743df80391732018448d81bb00490186108827f050e0ba417d82af04ce09a41d883d90ede3c9201cc011158a520c83488951ee2228433986a5006e00ac1c7828b008e0d7c067826f0d562d9c7aa91fd143d00de01b86a50d46433a01bc0110056038c1c795b70626004c2cc827f00e202bc8ed93d911d205fc01c403580560e3c0088037002656dc01a86a50b3209fc03880af27b2419c47480399e6e47f485091550cf6406c818403581c600da015d483007200d42c0806100560044562819914364ea45ba4061a90600e401a85810b9500e60a9801700c100aea41801116a600e437788a1101a22547b8889902a6011c37e92d70056170c1cb90df010a479c59c81610ee2031e2e28172807300e40ef821102a61a94008804729062d4c5879067018e49e41748b1f11d209fc9d380531c463a3a01cc1530022011ca41803916a62c3c1a89279163d00e60a980412906283c01a8b0f0b0200e45a08161019a1dc20a9c011008e520c0a98ad528462d4a0a9c0d1008e19ac83488970fba520c0a9821313ce05e401a8ad90b0223048874179a906011c109866b00262b7409a92aa82a7011c3358011290652e470d815328462b640098adc82a72e0c0098bb0805319f40148bb0818f196c119907d03f100a65c98b9c8023))) (q (q (ReplayFast.packedGroup 6 0x9fc695814f070a02640f3829d0e89003e0018697001e1bfc1c786a504fe476c492838500ca1bd41898397057e002c3f58088801f03fc0cd800f02d603fc10d800b000602043308697041a06ac304860d117221ac7ef944102c503fe005816b001e07fc09b8b5b0d5203fa09bc00f03fe05ac00186ff072e057207fd465026d02ee0dd8908801f09fc35280bb0b8203fc48d874501f6003a0b0c5230412097c7a441478306062c101408983da02240bc4119aa76063c06b8a4909020342081c10302c208c400180210232085c6e14119800608c408c80848207000c0ff8ac50206051c11880210ca6002a0a3c199050e1bfc11883c90985040e0108003046217c40ff8ac50246040c6e18119902a033a081c003019a4a8404240f781ee068c08140f78232055c07b869500424eac0c181cf038a4574046410380421d0c1b18227024638c480e814701fe060c01180c9021a040a0a3c57f028d04660ab838b00421d0c00981190325068e3a189208327064c1b18227024638c4ab28deb03a6022a085d0050216068a0e9c1df03a5095e0f9825683bf36dca1441d391b202840ef41c39b6e0234045934c821705d405081768197078400140218afe0eb4098802100fa1d0c2dd83930362032ca8b85ed0216160cac781170026041426a80c10032097208bc3930b761d0c1b180a6804304c4a8b8117020e15ac2f283390b06159c010867913a9045e0989517038625fc1c985bb0e86029c1b185cf022d070e03e874307260f9c18181310b7606c40e990a905ae15dc53b856b03a60d8c2b481c306b60c5c1034213835e065c109804884bb081c12b425383b604d40e4422f80064ddc0ac822f21aa013c12e40a787d6029c08482b10179008612980211185097e7a6858d1d4d00060008fa5011509764af808c8203056c080425b8dfe182a10dc0030436002c091424b819e088c125422f83b608bc0ee42598e3200a20f1c00b019e02340ec8721101a078c72c425782a20402010c45d00410956232802084a711a4010407980f20082127c511004108d63368020841716242ea418d8b120632103c5891eed063e2c4818e8083169c02042038b5201020fac5ab008107ce251804083cf12a40204185830a01020e8c4ab008107362e98040838717340204187830e01020c1c183008106f62a28040836b151c020418b8b6a01020adc5b10081055e2d7804082a314fc0204075813601d20a6c2e3040d03d607a840482970e2c4b340738d4601ca057c6a509fd024e04980ae828b015c0c5412fab7a1022081c07d1bfd03ce29d8fe481df17dc0a240cb83a2469a034c6ff108d018e1c6866480bf17ec2054055894e3aba007d5ad19b1002e0ec9377112201a400186a50016003c2fa805f0042197c3e981db0b6605341a884a3093e49f40e085092ada3f4c6988157036a015441f405f801e1a949bb81d900d2000c02f81db00c6070407786a9230e1234042853303d20e440978771019608d2077c05f00d2003c03181c103b61a940ec937710ce220c0778391025e056c3b8400f83b24ddc43388b9110621e4007800280bf002c0ec937710ce22e403481f5029a0d440a8849f164607044db956d23aa06d42e1814b25ae08c2005c1d926ee01a4005814d094611b4284920d24f9002e35281d926ee224400181db0016017c010400b83b601a40fa81bd03821a949bb81d9114e412c448883310ce201c001800b0d521aac032823104d617d48c393bb091a12ac0da80f3041e08d425f87710d8201f483d81e881e7109c41f400b80d207d40de81c126ee002c077c1d9041501a607780f30ee201049bb81d903ea229c7ef904b0d4a25cc03486ab00ca08c4135827f0bea461c0e0848d277606d400b8077035e455c8ce873902d6080c1b6808d061216ec4e9810281df1aa4034c0f30ee24ddc0ec81c3046201a438781db02c207a443380ef1169070e07987710afe17d435280f30ee201049bb800303b206bc29888a7111a1c840e18fdf209621143d381c1039a0234101919d091a1a4413591e903d205840f381da839b07049bb81d901e61dc403e820a81e701049bb800303b217144468867114e21bc45c8fdf25ae08c40e686a9212e519436b86d90e2205ac07981b5002e2c540ed820f241a0fd20e6c6a526ee07648c38929091a07049a2859b035e005c0da415ba41a3b4a0a6c6a90d560534118400b80fa1dc428784af0006076400580210b0206bc107815b0b865354246887d106a222c90686ca82b71304430885f10863b82065c581041d01a60ec937710ce22e4441800300d221dc007c28703e608c4007870f0be21aac38988470c3a4c7c96b86cd02b60b3c0e680cb06a5018e00181db126e002c010858300c509163878230841707a4299808483cf01040d7853100fa02341d68203097105563b880c702aa076634b8002818f170c06341558ee21604010851103b104460e088a71fbe3dc43518111008217145f68eff01190446143811104623fb496b4111894616cc2fa815505c2006c016820b022103e614380f90ee21604010851103ce010400193770ca2197c93e90dd0461079e3b882870b02008428880f90b8a07669bb90388397143c0ed41c3871a1a9413f80650b921fec45c8fdf02c612342ca816b23b60e141898397284a06d20b1c4930a5217d41cb931f0461) (ReplayFast.packedGroup 6 0x1c6400b85372b92017c4e8805d0a2e039202fc5810e32005c29b807b024613b433c8efa80bb048c11384ed0cf235e2007c05f001e0024098801703fa15fc11e858126ee000c29b805d00ce52044954067911a22b47ec878d10ca02540b482551dad017e00b8009001e15fc2c080030a6e0174a4080f9045d017609880cf038a08940ba952f24e636dc039825703e638640e690d8801f15fc00b800d26ee000c0fe858100ba08c40098335001e093c779405d862621a202ac581049900262bf801703fa000c38c85370b02157c0ac840d00aa033c0c081f1032a093c02e802b02ea346c10c805f10c2220c0048249233e3e244ba80a30bde34ba02fc86d1c56181412482311f1238da02ec0cf038a088c76b894910c5015629b855f081a16042bf800302b2005c02a8771049e017412c800d0bde023492194671dad017600186ff03fa070402781db12b635d41498fb480ab14dca408002809f034406783690dfe0764027877102aa04440d7404f820617d437f80cf03b2048c042920d011d00ee1078002804f07640068027010607a40f7803184362212013c18b0b7e4c84018800d004e08b41ce80cb038100ce0e58770804f412412288a71ee2412436c8026806316ec0c585bf0b8a06ac38085c103ae1cc4006867d0d32229c82581ed073a1cd43b884670f72204c44282890329009e3988f8b09b61d02011c235009e1b42006c031000e004c0068ac50ce6007e1b1823a801b008c0038013003e1704351800d228a05ec492802b02860cac7b580b1044e048c1b180551bd603ec1be8074803f004c1b18007003e2b14339823a803f008c0038013071e007c3988727031616fc492803b0b0e1acc3588e3f22762484b04820b004e11342df818b0e2a000c6a2894f1b6615f40d381270b8a3bdc106815e803f001c01185f5002600cc00f800d124a05ec8a2803b0d661ac402a837b06fa044c4cd869080ab0f8cb04822702460322019c38f0e4a0f94392829f0e2a008c003801300060e3c1f580bd014e42a408681b3036e060c1bd9145041621a4093894f1cfe17141064023800e00cc35180310042004c113812306c6008c2bb8583017a38c42bf810d056e10ac1028e7e8057001c01580d0806f266c94c402b8056000c0038013020a1a8c066866103ba236434a8021019e0d8c08b822702460c2c36180231bd6398417484bb134100ae02f8509000e015401b802b032e017400988d9032a06040fd824f0b8203c4270800c80bf001c0ca803700aa171402e802b032e017c0ee85c1001a05ac91e884d10c2176a02fc003000e065401b85c50056065c20b943a80ab00dc00381950b8a001c01580370d4607740fd8003032e105ca1d8194806f001c00f80030056065c35181dd082e01740c581fb0d2a060c00988d9071e054402081f50b86123434084bf070a3f2c416402b800e06040158007019a01742df8013032a060401b86a30b0200340bd817f0b8a14dc1b18b59233e01e403680551b42141c1054037800e03340fd80030cc2160433c85230246089c77e402b871e060c0158a8b0b7e0e3c0c1803708ee35a40d8405d800e06240038236806b105c12d4033820a00c200fc183003d00369d5800700ba0e3c23b8925006a036c03381b30362274c4c2832b04a2017c1c1810f06560adc00686ed053615742c3847d08fe2b14a67400d856e272c195823101d600cc051802f027e2a6c03e800d096239f423f929a80fb112c812403380da00cc07283fd0535017e49286f70dea254c14d805f08422d0a033c0db000e0e3c24e8984806b4eac003838f08ee007c49281b313a600d427a806701ae02c4083899b0bf6100403e8383070e043c343811b022a08c40a6800d826600340dc8619258a3a0203ec38f000e24940d989d3006a13d4033801f0162266c20080d7041606c49d5901d2629019e1c7847704ea03040a5831b016d00d61c78007124a274c0d881b3003e019c10580d707664b3c06082ff07f20c6c01a4067871e24940d889d303664eac23b806701ae02c4083807d021e272c02e929906f20e3c4e981b108ee007c4928089023a058408d8231220e37540a681330dda00346d68613299d0226072806d0e2a375203ec38f124a06cc0d889d300ce042406b847707060f8c37a831b1a7203bc6ea4067800e2494060814b0dea0c6c4a980359baa03cc0a4401f831600d404c80d301ba037c070801f028e0414589405d871e0a041c383850dea566a01ac18b006e0e3c23b81b113a6254c0198387006a06d40fa86890ad2039a01bc1bd03a207d2018c00701a1003e0ca8771043e01a2003c38f001e01f42dd801f006205ec0bf8089006e0dec35281bf00ba02d41dc8093230a396c0368f370e2e02b40be855500ce06b40038170816b1a9400f92250f8602ea044c00f0afe46ac00780310626060c0b5807d0112213c45d86a5037e2d6c24686a9233a0fa49af81a481133f64007800b061200c403e939500bb1a9400f830f100500c61c7803104fe0e12018c00f0112003c2bf8031001e01f400f85bb071e274c0d9878101264dac369403180ba03a407581d5162a00c44cd8d2a80630e3c00785bb13a601f400f8031005e03bc35a890880bb003c1c785bb0366003c2dd807d003e02d407f8035008206f402e40ff801e022603e8808801f003c0c58183071e)) (q (ReplayFast.packedGroup 6 0xbcc3dc839d03ee05dc001823f0069009600681c1035e3b9c40681d90149007e0c4806f299614cc3d7401b81a24c8400d81d90072002a00dc003001a07040f08152803300240f74015877a020a002c007002a0c4c8ed80191006001408f80570035001600c88e904fe0e3400a93d91006084486f831323b64e3c3528003000e007c19f90a125320f7c01485f5158a002c833811903e6001200fc01911d209fc1c6801527b2436c0058d450032200c10888e9002a0c4c8ed838d04fe4e3c86f86a50006001c092834f2a76006c02d86f1003e07fc0be85f5158a356a00cc01504fe0e3486f86a5000e026c00c80b9015607fc0218daf05d2068200cc007002a006418991db04fe0e349ec86a5124a006c0968125015a215c79b401b8626476c13f838d27b24e3c352892500da0c7479b83df0159006600a831323b609fc1c693d90d4a2494003801b003200bc0c38025017e036c01b40258d4a249400a801b0626476c09690df067a09fc0598d9701221274043868e803709fc003838d003600f44fc8ff480370c4c13f90df067e1a940be806d00a6059a00ac27f0d4a249400186ff000e005401283971ec6528c016803b0e1e08c403185f528261acc09786f706360c6446d84190d22344c5d780ef080202e44cd81ff0082006c0ab8242807700b401294a3000e09fc352892500060e3401d8d111b5e084402989f912a6018c0348230807700b40128f63072e001c13f80030dfe26a482186f5138e03540ff8410805b0094a51913511d10096003801504fe0e342948b5b142a0e14341801d100623a4057812121b60d8200ec27f142a0c6418d8b5b0a5214041c683850d4a2494012802d030a007405c81ac803b02fc00e899a805b09fc50a831b16b614a4280838d070a1a94097953b1f3607cc6d7402584fe285418d838d070a00fc294401584fe1a94492838d004a1bd418d8691005a0e1401d8015007f035c055953b03a2254a01dc6f506321bdc1c6880311d202bc18280d7028a08aa016c27f004a1bd406a89910d4a1a44a519107025e005484a88e8802b1a9400a8042804b09fc352838d078a46ac52480d9244a0b9c6d788e90d1e005625080148037001c3808867100e002c00d813b285208040d44009801a002200fc05903e6135a004c0d10026002200dc061099205b2004c01f0036002434d8fa5043e000a00fc0cd0196002200dc009000208741f8869b03221ada007c1eb02760722004c00f011a002449540178bea0764067800126423fec325800302460214306808f041d0026000800901ee00843a181d926422234422838b035e5454012803a801f00241c580012642003c3a18021004a070a007c001264202340ec88ad10ca1e943b8800f02a2005c2e183ad27de3b5c0b5803300b2010200bc00103b24c84371400f8ee207640009321074622b2004c0012642078c0f440018b0213b4007800b001208440018001000b07fc6ad40018002003c0408009114a0cb2000c00106c61574002800f0012005c6a28fc90095005e00485590a6e15c40224005800a003a004c57f001e02040058009000616040008697049e08e4a148178801f16040008679003d001600280770afe1d146944009801201540008365001e09041df857f066a3b02007c0010012015401685bd0afe0d940018745066a03f475881fd002d00260168009001e1a9c268857f00360cb2007c02d00aa43cc00480030b02000401f857f065a04c46be852b203a006c00580510d2e003a028c5bd0b0203f402e8a2100a20f6c84694ce80bb0f8433c94ce803704c4000801a807f15fc004802d09a6103402a8581000200fc3188a2100b900fe2c0800900aa14ac03f802d09a610342de800109f213ec02e8077057a0d8c33c80fb007e3d4c39c8f5480bb000c0fe80171f69015601685bd0012160402a805d09a60e4c6e781b680bb017c0408537233e1604000857f065a1124295901d00b9017e26884d5099615fc196813f0b0214ac392800d000214dc9368207020215cc7d0900f0859015604080d0807f3b046cc822102ca4074723402d807e002200dc1fd013a055200bc6ff115a092c432821f0ee23b5c046400fa4e6025a004d08d04f6000600b80d1000200b400d85370012005c2de85bf018a1c6405480c31b6e000c0ad8ea3031e003c0334001801216f400b8db726ee000c2df805504224ed411485810b7e005c2de85b7115a019c000886504a6017c11c4055801216f400b8db70b7e4ddc001815b0b6e14dc02a816b115a019c3d2806b066a067c0ce8135011501ae38c806b00263bac0c79181031a479409580ed06b603a431a809e80d70ebc1db818c80ab00242de80171b6e4ddc00185bf00e6239c2c080170b7a16dc456886500ce01540ca81dd00bf091c76b405580ce16fc4468fd90b7a16dc02f806b00a9017e0ed8253275d01562db805f00aa1dc40f28eb280cf16fc00b85bd00cd01ce00485bd002e36dc2df800300e6019e0468067038901ce00b800f8246003a035c21f01421dc402a895b0b02091a033c1c9043e017a007c0090b7a005c6db85bf0006056c2db8735001e033c0ee805f80aa096a007cdb726ee000c007805f06260e0c9d58387072e09ac151806a80bf070433e81e5026a042c7ed93ae801f36dc0b78ddf110a022a004c129001e1604004813f0282) (q (ReplayFast.packedGroup 4 0x140038d4b002100160028013002a001c38181d90e421f9400781ab038e23040bc400f800e1c0c0ec886711060014004801304fe1a9400c821500ca1c4484b88b5018e0e5c007801d0a1e49a447440198e06076439087e5000a004c00c8324802b0054002802103b23e9400cd429043601c200ac005001a004c0658152801b001c0ec83ad24e5001e00c8015000e003400d81d90061006e00c81390091006600a8007002307641cc8010802b002406581d900922d8c0a9400d827205ca002c005002a006c00681f903b249cc00c40158036003400281f903b249cc00f400581a2006c00681d9000a1a9400a80770099005600d81d90c72009400a80050425009600d800d008e076409a8fa4802b00540b9401b835e006c0f4401f800a07ba00dc701001a078a00ac3e9001a011c0ec93210a4206ba006c015001a00ac01381d92642006c0128175032e033c119830d014a47fc3dc90a71fce219c4428277101a1fe442e82ed027a22e43999507106e447c00f80f50f2e1b2429640258036003401581d9001600940b98323082e000a012c02700160e5400d8015073a09da00dc015001a00ac00d802703b605dc0ee839d072a414c403906301c50056006802b03b20fa40f78b6303d100361438009001a07a400a81ee801b003401281d90036) (ReplayFast.packedGroup 2 0x40038009000a033c0d7932103b2000c3b881110006001c002932103b2219c44180cf010a1964118888d10de0bc40ed803300461b3c35480168007001400380cf00124c8404281d910ce220c0e0800b03b6013c001400b85e2160c01140098012001e0058005801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32157 : (runProg 6 (evenMask 217) (s32157,get4 s32157 0) p32157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h107 h108 h114 h117 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4937 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5772 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6999 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R Z190 u84 84),Z3826,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1064 117),(R Z5094 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1860,Z6214,Z1860,Z1860⟩,⟨(R u117 Z2755 117),(R Z7250 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4167 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5305 u124 124),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6654,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7566,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,(R Z4414 u124 124),Z632,Z632⟩,⟨(R Z1495 u125 125),(R Z5492 u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6811,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z4967,Z885,Z885⟩,⟨Z1743,Z5962,Z1743,Z1743⟩,⟨Z2642,(R Z7073 u80 80),Z2642,Z2642⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨(R Z1100 u30 30),(R Z5127 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1903 117),Z6354,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2792 62),(R Z7322 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4216,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5338 u90 90) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2071,Z6731,Z2071,Z2071⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7632,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4508 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1562 63),Z5543,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2336,(R Z6845 u28 28),Z2336,Z2336⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5006 u114 114),Z943,Z943⟩,⟨(R Z1790 u43 43),Z6030,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2661,Z7105,Z2661,Z2661⟩⟩,⟨⟨Z296,(R Z3911 u90 90),Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5172 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1948 u46 46),Z6430,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2888 56),(R (R Z7444 u28 28) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z484,(R Z4275 u90 90),Z484,Z484⟩,⟨Z1375,(R (R Z5376 u90 90) u114 114),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6751,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7747 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4624,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1602 u127 127),(R Z5615 u124 124),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2394 126),Z6887,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,(R Z5062 u84 84),Z983,Z983⟩,⟨Z1828,Z6126,Z1828,Z1828⟩,⟨(R u56 Z2679 56),Z7153,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4099 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z6546 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7490,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4330,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5429 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6785 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3353,Z7848,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z769 12),(R Z4702 u124 124),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1650,(R Z5691 u124 124),Z1650,Z1650⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6922 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4941 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5817 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z7038 u80 80),Z2584,Z2584⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1077,(R Z5104 u84 84),Z1077,Z1077⟩,⟨(R u108 Z1864 108),(R Z6294 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u117 Z2764 117),Z7265,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4182 u84 84) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5317 u90 90),Z1235,Z1235⟩,⟨Z2030,Z6686,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7586,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z646,Z4440,Z646,Z646⟩,⟨(R Z1499 u125 125),Z5510,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,Z6816,Z2295,Z2295⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4972,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨Z2646,(R Z7079 u80 80),Z2646,Z2646⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨Z1105,(R (R Z5136 u84 84) u124 124),Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,(R Z7360 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5344 u90 90),Z1355,Z1355⟩,⟨(R Z2080 u120 120),Z6737,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),(R Z7690 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z686,(R Z4532 u114 114),Z686,Z686⟩,⟨(R u63 Z1571 63),(R Z5560 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2345 u125 125),Z6856,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5016,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1794,Z6058,Z1794,Z1794⟩,⟨Z2665,(R Z7129 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z4056,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z6486,Z1952,Z1952⟩,⟨(R u56 Z2897 56),(R (R Z7448 u28 28) u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4288 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1381,(R (R Z5391 u90 90) u114 114),Z1381,Z1381⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨Z3318,(R Z7754 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R Z4643 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5630 u124 124),Z1606,Z1606⟩,⟨(R u63 Z2415 63),(R Z6891 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3764,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z996 u28 28),(R Z5068 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1837,Z6142,Z1837,Z1837⟩,⟨(R u56 Z2683 56),(R (R Z7192 u28 28) u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4126 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5262 u114 114),Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R Z6562 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7498,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4344,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1447,(R Z5441 u124 124),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6791 u80 80),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3373⟩,⟨⟨(R u12 Z775 12),(R (R Z4905 u84 84) u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1657 u80 80),(R Z5711 u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2491 108),(R Z6937 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z4947 u90 90),Z864,Z864⟩,⟨Z1723,(R (R Z5826 u114 114) u124 124),Z1723,Z1723⟩,⟨Z2619,Z7046,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,(R (R Z5109 u84 84) u114 114),Z1086,Z1086⟩,⟨Z1876,(R Z6314 u80 80),Z1876,Z1876⟩,⟨(R (R u117 Z2770 117) u125 125),Z7276,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4191 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5325 u90 90) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2047 56),Z6714,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7591 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z651,Z4470,Z651,Z651⟩,⟨(R u126 Z1541 126),(R Z5519 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6832,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨(R Z1762 u114 114),Z5998,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2651,(R Z7085 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,⟨Z1118,(R (R Z5146 u84 84) u124 124),Z1118,Z1118⟩,⟨Z1925,Z6394,Z1925,Z1925⟩,⟨(R u117 Z2863 117),(R (R Z7401 u28 28) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,(R Z4247 u124 124),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5357 u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2089 57),Z6741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7703,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z701 u80 80),Z4563,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1581,(R Z5572 u114 114),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6867,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5034 u124 124),Z969,Z969⟩,⟨(R u107 Z1805 107),Z6082,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2669,(R Z7135 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7459 u80 80),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4305 u90 90) u124 124),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1388,(R (R Z5401 u90 90) u124 124),Z1388,Z1388⟩,⟨(R (R Z2162 u44 44) u46 46),Z6762,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3328,(R Z7762 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R Z4652 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5641 u114 114) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6895,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨Z1044,(R (R Z5077 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1851,Z6162,Z1851,Z1851⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7200 u80 80),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R Z4135 u84 84),Z334,Z334⟩,⟨(R u56 Z1195 56),(R Z5275 u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1996 7),Z6594,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7512 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,(R Z4363 u124 124),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5462 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6799,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3380⟩,⟨⟨Z782,(R Z4913 u84 84),Z782,Z782⟩,⟨(R u1 Z1666 1),(R Z5732 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6969,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z4958,Z878,Z878⟩,⟨Z1734,(R (R Z5855 u114 114) u124 124),Z1734,Z1734⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R Z5119 u84 84),Z1095,Z1095⟩,⟨(R Z1897 u53 53),(R Z6338 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7301 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4199,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5330 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z6720,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z657,(R Z4492 u114 114),Z657,Z657⟩,⟨Z1554,Z5532,Z1554,Z1554⟩,⟨Z2325,(R Z6839 u28 28),Z2325,Z2325⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z4994,Z938,Z938⟩,⟨Z1771,Z6018,Z1771,Z1771⟩,⟨Z2657,(R Z7097 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1126,(R Z5165 u84 84),Z1126,Z1126⟩,⟨Z1934,(R Z6410 u28 28),Z1934,Z1934⟩,⟨(R u56 Z2881 56),(R (R Z7413 u28 28) u80 80),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4258 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1370,(R (R Z5367 u90 90) u114 114),Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6747,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3231 63),(R Z7742 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z705,(R Z4582 u124 124),Z705,Z705⟩,⟨Z1590,(R Z5596 u124 124),Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6883,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5049 u124 124),Z976,Z976⟩,⟨Z1821,(R Z6110 u80 80),Z1821,Z1821⟩,⟨(R u56 Z2673 56),Z7145,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5216 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,(R Z6533 u28 28),Z1974,Z1974⟩,⟨(R u57 Z2940 57),(R Z7469 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4315,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z5418,Z1392,Z1392⟩,⟨(R u108 Z2173 108),(R Z6779 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3339,Z7801,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R Z4668 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5670 u124 124),Z1637,Z1637⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,Z3550⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3786,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u117 Z1053 117),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 Z1855 108),Z6190,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R (R Z2718 u84 84) u114 114) u120 120) u124 124),Z7221,(R (R (R (R Z2718 u84 84) u114 114) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4143 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,(R Z5292 u114 114),Z1203,Z1203⟩,⟨(R u71 Z2012 71),Z6626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7525 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,Z4382,Z625,Z625⟩,⟨Z1484,Z5481,Z1484,Z1484⟩,⟨(R u107 Z2234 107),Z6804,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3386⟩,⟨⟨(R u1 Z821 1),(R Z4921 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),(R Z5745 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6987,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4938 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5774 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z7001,Z2579,Z2579⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3827,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u117 Z1067 117),(R (R Z5096 u84 84) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 Z1861 108),Z6226,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u117 Z2757 117),(R Z7254 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4168 u84 84) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5313 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6666,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z635,(R Z4415 u124 124),Z635,Z635⟩,⟨(R Z1496 u125 125),(R Z5494 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6812,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z4968,Z887,Z887⟩,⟨Z1749,(R Z5970 u80 80),Z1749,Z1749⟩,⟨Z2643,(R Z7074 u80 80),Z2643,Z2643⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨(R Z1101 u30 30),(R Z5128 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1905 117),Z6358,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7333 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4223,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R Z5340 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2077 u120 120),(R Z6733 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7633 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4523,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u63 Z1563 63),Z5544,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2339,(R Z6846 u28 28),Z2339,Z2339⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R Z5010 u124 124),Z954,Z954⟩,⟨(R Z1791 u43 43),Z6046,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2662,(R Z7118 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z297,Z3947,Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R Z5176 u84 84) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1949 u46 46),Z6442,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2890 56),(R (R Z7445 u28 28) u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4282 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R Z5377 u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6753,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4627 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z5625,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R Z5065 u84 84),Z986,Z986⟩,⟨Z1830,(R Z6130 u28 28),Z1830,Z1830⟩,⟨Z2680,Z7155,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4114 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5241 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z6550 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7491 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z551 12),Z4332,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5433,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6786 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3357⟩,⟨⟨(R u12 Z770 12),(R Z4703 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1653 u80 80),(R Z5693 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2482,Z6923,Z2482,Z2482⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4944 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨Z2585,Z7042,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5105 u84 84),Z1079,Z1079⟩,⟨Z1867,(R Z6298 u80 80),Z1867,Z1867⟩,⟨(R (R u117 Z2766 117) u125 125),Z7267,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4183 u84 84) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5319 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6702,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,(R Z4447 u114 114),Z647,Z647⟩,⟨(R u126 Z1530 126),Z5511,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2308,Z6817,Z2308,Z2308⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4973 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1759 u114 114),Z5986,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2647,(R Z7080 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1108,(R Z5138 u84 84),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z6374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7367,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4230 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5345 u90 90),Z1358,Z1358⟩,⟨(R Z2081 u120 120),(R Z6738 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3204 126),(R Z7692 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z695,(R Z4547 u124 124),Z695,Z695⟩,⟨(R u63 Z1572 63),(R Z5564 u124 124),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z5019 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1796 107),(R Z6062 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2666,(R Z7130 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),(R Z4058 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5193 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,(R Z6494 u28 28),Z1953,Z1953⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z7450 u28 28) u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4291 u90 90) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1384,(R Z5392 u90 90),Z1384,Z1384⟩,⟨(R (R Z2157 u44 44) u46 46),Z6758,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3319,(R Z7757 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4644 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5632 u114 114),Z1614,Z1614⟩,⟨(R Z2423 u43 43),Z6892,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5071 u84 84) u124 124),Z1023,Z1023⟩,⟨(R u108 Z1846 108),Z6146,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2684 56),(R Z7195 u80 80),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4127 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1189 56),(R Z5266 u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1992 7),Z6570,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7499,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,(R Z4347 u114 114),Z599,Z599⟩,⟨Z1461,(R Z5448 u114 114),Z1461,Z1461⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6793,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3375⟩,⟨⟨(R u12 Z776 12),(R Z4908 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1658 u80 80),(R Z5715 u124 124),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2497 108),(R Z6949 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,(R (R Z4950 u90 90) u124 124),Z875,Z875⟩,⟨Z1724,(R Z5830 u124 124),Z1724,Z1724⟩,⟨Z2620,Z7048,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5113 u84 84) u124 124),Z1088,Z1088⟩,⟨Z1893,(R Z6318 u80 80),Z1893,Z1893⟩,⟨(R (R u117 Z2771 117) u125 125),Z7285,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4192 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1274 121),(R Z5327 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,Z6715,Z2048,Z2048⟩,⟨(R u57 Z3033 57),(R Z7592 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z4486,Z652,Z652⟩,⟨(R u126 Z1542 126),Z5521,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6833,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4984,Z926,Z926⟩,⟨(R Z1763 u114 114),Z6002,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2652,Z7090,Z2652,Z2652⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z1123,(R Z5150 u84 84),Z1123,Z1123⟩,⟨Z1927,Z6398,Z1927,Z1927⟩,⟨(R u117 Z2864 117),(R Z7403 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z446,(R Z4248 u124 124),Z446,Z446⟩,⟨(R Z1365 u28 28),(R (R Z5361 u90 90) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2091 57),Z6743,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z7717,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z702 u80 80),Z4564,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1582,(R (R Z5575 u114 114) u124 124),Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6872,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5036 u114 114),Z971,Z971⟩,⟨Z1814,Z6094,Z1814,Z1814⟩,⟨Z2670,(R Z7136 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z6514,Z1963,Z1963⟩,⟨(R u57 Z2933 57),(R Z7461 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4306 u90 90) u124 124),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1389,(R (R Z5403 u90 90) u114 114),Z1389,Z1389⟩,⟨(R u108 Z2164 108),(R Z6769 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,(R Z7766 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5657 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6896,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3782,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1046 u53 53),(R (R Z5078 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z1852 108),Z6166,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R (R Z2714 u84 84) u114 114) u120 120) u124 124),(R Z7205 u28 28),(R (R (R (R Z2714 u84 84) u114 114) u120 120) u124 124),(R (R (R (R Z2714 u84 84) u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4136 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),Z5285,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1997 7),Z6602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7515,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,(R Z4364 u124 124),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),Z5465,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3382⟩,⟨⟨Z811,(R Z4914 u84 84),Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5736 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z6972 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z4960 u114 114),Z879,Z879⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2634,Z7059,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R Z1097 u30 30),(R Z5120 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1899,(R Z6342 u80 80),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7302 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5332 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,(R Z6721 u28 28),Z2058,Z2058⟩,⟨(R (R Z3092 u44 44) u64 64),Z7603,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z663,Z4494,Z663,Z663⟩,⟨Z1555,Z5535,Z1555,Z1555⟩,⟨Z2328,(R Z6840 u28 28),Z2328,Z2328⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z4995,Z940,Z940⟩,⟨(R Z1787 u43 43),Z6022,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z7098,Z2658,Z2658⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1127,(R (R Z5166 u84 84) u114 114),Z1127,Z1127⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u56 Z2882 56),(R Z7421 u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z459,(R Z4266 u90 90),Z459,Z459⟩,⟨Z1372,(R (R Z5371 u90 90) u124 124),Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6748,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7743 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4583 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R Z5602 u114 114),Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,(R Z5058 u84 84),Z977,Z977⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨Z2675,Z7147,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),Z4089,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5220 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,(R Z6534 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z7472 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4316,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨(R u108 Z2175 108),(R Z6780 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3341,Z7810,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z759 12),(R Z4675 u114 114),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1639,(R Z5681 u114 114),Z1639,Z1639⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6901,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨Z164,Z3787,Z164,Z164⟩,⟨Z1054,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1054,Z1054⟩,⟨Z1857,(R Z6194 u28 28),Z1857,Z1857⟩,⟨(R u117 Z2746 117),(R Z7238 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4151 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5296 u124 124),Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z6634,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,(R Z7529 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨Z1485,(R Z5482 u114 114),Z1485,Z1485⟩,⟨(R u107 Z2235 107),Z6805,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3388⟩,⟨⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5762 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6990,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4939 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R Z5777 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,Z7003,Z2581,Z2581⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3828,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R (R Z5100 u84 84) u124 124),Z1070,Z1070⟩,⟨(R u108 Z1862 108),Z6230,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u117 Z2758 117),(R Z7255 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4171 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5314 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6670,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z641,(R Z4416 u124 124),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R Z5497 u114 114) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2279 108),Z6813,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4969,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1751,Z5974,Z1751,Z1751⟩,⟨Z2644,(R Z7075 u80 80),Z2644,Z2644⟩⟩,⟨⟨Z269,Z3868,Z269,Z269⟩,⟨(R Z1102 u30 30),(R (R Z5132 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1908,(R Z6362 u28 28),Z1908,Z1908⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7354 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5341 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2078,Z6734,Z2078,Z2078⟩,⟨(R u126 Z3201 126),(R Z7650 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,Z4528,Z683,Z683⟩,⟨(R u63 Z1566 63),(R Z5545 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2342 u125 125),(R Z6847 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z5013,Z958,Z958⟩,⟨Z1792,Z6050,Z1792,Z1792⟩,⟨Z2663,Z7126,Z2663,Z2663⟩⟩,⟨⟨Z298,(R Z3966 u124 124),Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1950 u46 46),Z6446,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2891 56),(R (R Z7446 u28 28) u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4283 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,(R (R Z5380 u90 90) u124 124),Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7752 u28 28),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4641 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),(R Z5626 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2404 63),Z6889,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R Z5066 u84 84),Z989,Z989⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,⟨Z2681,Z7158,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R Z4115 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5245 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z6558 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7494,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4339,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5435,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6788 u80 80),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3359⟩,⟨⟨(R u12 Z771 12),(R Z4704 u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1655 u80 80),(R (R Z5696 u114 114) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2485 108),Z6926,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4945 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5821 u124 124),Z1712,Z1712⟩,⟨Z2586,(R Z7043 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5107 u84 84),Z1082,Z1082⟩,⟨Z1871,(R (R Z6309 u28 28) u80 80),Z1871,Z1871⟩,⟨(R (R u117 Z2767 117) u125 125),Z7270,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4184 u84 84) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5320 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2042 56),Z6710,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z649,(R Z4461 u124 124),Z649,Z649⟩,⟨(R u126 Z1535 126),Z5514,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,(R Z6819 u28 28),Z2310,Z2310⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4977 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1760,(R Z5990 u28 28),Z1760,Z1760⟩,⟨Z2648,Z7082,Z2648,Z2648⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨Z1110,(R Z5140 u84 84),Z1110,Z1110⟩,⟨Z1919,Z6382,Z1919,Z1919⟩,⟨(R u56 Z2831 56),(R Z7398 u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4231 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R Z5346 u90 90) u114 114),Z1361,Z1361⟩,⟨(R Z2082 u120 120),Z6739,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7695 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4548 u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1574,(R Z5566 u114 114),Z1574,Z1574⟩,⟨(R Z2347 u125 125),Z6861,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z5029,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1799 107),Z6066,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2667 56),(R Z7132 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4059 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5195 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,Z6498,Z1954,Z1954⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7451 u28 28) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4292 u90 90) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1385,(R (R Z5395 u90 90) u124 124),Z1385,Z1385⟩,⟨(R (R Z2159 u44 44) u46 46),Z6759,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3322,(R Z7760 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4650 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5636 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z6893,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R (R Z5073 u84 84) u90 90),Z1025,Z1025⟩,⟨Z1847,Z6150,Z1847,Z1847⟩,⟨(R u56 Z2685 56),(R Z7197 u80 80),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4130 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),Z5269,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1993 7),Z6574,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,(R Z4348 u114 114),Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5452 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6795,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3376⟩,⟨⟨(R u12 Z777 12),(R Z4910 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1659,(R Z5726 u114 114),Z1659,Z1659⟩,⟨(R Z2504 u80 80),Z6960,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,Z4953,Z876,Z876⟩,⟨Z1726,(R (R Z5841 u114 114) u124 124),Z1726,Z1726⟩,⟨Z2623,Z7050,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R Z5116 u84 84),Z1089,Z1089⟩,⟨(R Z1894 u53 53),(R Z6322 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2772,(R (R Z7297 u28 28) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z387,Z4195,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5328 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2050 56),Z6718,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z653,(R Z4490 u114 114),Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5526 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6834,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨Z932,(R Z4985 u114 114),Z932,Z932⟩,⟨(R Z1764 u114 114),Z6006,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2655,Z7093,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1124,(R (R Z5151 u84 84) u114 114),Z1124,Z1124⟩,⟨Z1928,Z6402,Z1928,Z1928⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7409 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4254 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,(R Z5365 u90 90),Z1368,Z1368⟩,⟨(R u57 Z2100 57),Z6745,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),(R Z7739 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z703,(R Z4567 u114 114),Z703,Z703⟩,⟨Z1584,(R Z5579 u124 124),Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6876,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5040 u124 124),Z973,Z973⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨(R u56 Z2671 56),Z7138,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4079,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1966,Z6526,Z1966,Z1966⟩,⟨(R u57 Z2936 57),(R Z7463 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4307 u90 90) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1390,(R (R (R Z5406 u90 90) u114 114) u124 124),Z1390,Z1390⟩,⟨(R u108 Z2166 108),Z6773,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3335,(R Z7768 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R Z4666 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z5661 u124 124),Z1633,Z1633⟩,⟨(R Z2451 u127 127),Z6898,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3783,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1049 u53 53),(R (R Z5080 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 Z1853 108),(R Z6174 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2716 u84 84) u114 114) u124 124),Z7213,(R (R (R Z2716 u84 84) u114 114) u124 124),(R (R (R Z2716 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1200 56),(R Z5286 u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2007 71),Z6610,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,Z4374,Z620,Z620⟩,⟨(R Z1473 u61 61),(R Z5467 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R (R Z4915 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z5738 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6979,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z4964 u124 124),Z880,Z880⟩,⟨Z1736,Z5957,Z1736,Z1736⟩,⟨Z2635,(R Z7069 u80 80),Z2635,Z2635⟩⟩,⟨⟨Z263,Z3862,Z263,Z263⟩,⟨(R Z1098 u30 30),(R (R Z5121 u84 84) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1900 117),(R Z6346 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2789 62),(R Z7310 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4211,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R Z5333 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2067,Z6726,Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),Z7625,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4506 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u63 Z1557 63),(R Z5536 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2330,(R Z6841 u28 28),Z2330,Z2330⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4996 u114 114),Z941,Z941⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨Z2659,Z7102,Z2659,Z2659⟩⟩,⟨⟨Z294,Z3885,Z294,Z294⟩,⟨Z1128,(R Z5167 u84 84),Z1128,Z1128⟩,⟨Z1940,Z6422,Z1940,Z1940⟩,⟨(R u56 Z2884 56),(R (R Z7434 u28 28) u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z460,(R Z4271 u90 90),Z460,Z460⟩,⟨Z1373,(R Z5374 u90 90),Z1373,Z1373⟩,⟨(R u121 Z2119 121),(R Z6749 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7745 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4584 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,(R Z5606 u124 124),Z1600,Z1600⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,⟨Z980,(R Z5059 u84 84),Z980,Z980⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨(R u56 Z2677 56),Z7149,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5229 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,(R Z6538 u28 28),Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R Z7481 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4322,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5421,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2177 108),(R Z6782 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3351,Z7825,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4687 u114 114) u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1641,(R Z5685 u124 124),Z1641,Z1641⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6917 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1056 117),(R Z5091 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 Z1858 108),Z6198,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u117 Z2749 117),(R Z7248 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5298 u114 114),Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z6646,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7559,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,(R Z4399 u114 114),Z629,Z629⟩,⟨Z1487,(R Z5486 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2241 107),Z6807,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩,⟨⟨(R u65 Z840 65),(R Z4931 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5766 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6993 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4940 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5781 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7007,Z2582,Z2582⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3829,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1076,(R Z5103 u84 84),Z1076,Z1076⟩,⟨Z1863,Z6286,Z1863,Z1863⟩,⟨(R u117 Z2761 117),(R Z7256 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4181 u84 84) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5316 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6682,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7581,Z3018,Z3018⟩⟩,⟨⟨Z644,Z4422,Z644,Z644⟩,⟨(R Z1498 u125 125),(R Z5501 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6815,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4971,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨Z2645,(R Z7077 u80 80),Z2645,Z2645⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨Z1103,(R Z5133 u84 84),Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z6366,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2818 126),(R Z7357 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4227,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5342 u90 90),Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z6735,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7689 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z685,(R Z4531 u114 114),Z685,Z685⟩,⟨(R u63 Z1568 63),(R Z5549 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2344 u125 125),Z6854,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R Z5015 u114 114),Z961,Z961⟩,⟨(R u107 Z1793 107),Z6054,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2664,(R Z7128 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z304 7),Z4055,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z6450,Z1951,Z1951⟩,⟨(R u56 Z2894 56),(R (R Z7447 u28 28) u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4286 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R Z5390 u90 90),Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R Z4642 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z5627,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2409 63),Z6890,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5067 u84 84) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1834,Z6138,Z1834,Z1834⟩,⟨Z2682,Z7165,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z329 71),(R Z4116 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5252 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z6561 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7496,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4340,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5437 u114 114),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6790 u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3372⟩,⟨⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨(R Z1656 u80 80),(R Z5700 u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2488,(R (R Z6936 u28 28) u80 80),Z2488,Z2488⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z4946 u90 90) u114 114),Z859,Z859⟩,⟨Z1718,(R Z5823 u114 114),Z1718,Z1718⟩,⟨Z2613,Z7045,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,(R Z5108 u84 84),Z1083,Z1083⟩,⟨Z1873,(R (R Z6310 u28 28) u80 80),Z1873,Z1873⟩,⟨(R (R u117 Z2769 117) u125 125),Z7273,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4190 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5321 u90 90) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2044 56),Z6713,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7590 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z650,(R Z4463 u124 124),Z650,Z650⟩,⟨(R u126 Z1536 126),(R Z5515 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4981,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1761 u114 114),Z5994,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,Z7084,Z2649,Z2649⟩⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,⟨Z1114,(R (R Z5142 u84 84) u114 114),Z1114,Z1114⟩,⟨Z1924,Z6390,Z1924,Z1924⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7400 u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z436,(R Z4245 u124 124),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5350 u90 90) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7696 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z700 u80 80),Z4558,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1580,(R Z5570 u124 124),Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z6864,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z5030 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1802 107),Z6074,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2668,(R Z7134 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),(R Z4060 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5198 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z6502,Z1957,Z1957⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z7452 u28 28) u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨Z1386,(R (R Z5397 u90 90) u114 114),Z1386,Z1386⟩,⟨(R Z2161 u46 46),Z6761,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3326,(R Z7761 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R Z4651 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5638 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6894,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3533⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R (R Z5075 u84 84) u90 90),Z1028,Z1028⟩,⟨(R u108 Z1849 108),Z6158,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2686,(R Z7199 u80 80),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5271 u114 114),Z1193,Z1193⟩,⟨(R u7 Z1995 7),Z6582,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7502 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4362 u124 124),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5458 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3378⟩,⟨⟨Z778,(R Z4911 u84 84),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5730 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,Z4956,Z877,Z877⟩,⟨Z1729,(R Z5845 u124 124),Z1729,Z1729⟩,⟨Z2629,Z7051,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R Z5117 u84 84),Z1092,Z1092⟩,⟨(R Z1895 u53 53),(R Z6330 u80 80),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7298 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5329 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,Z6719,Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z7595 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4491 u114 114),Z654,Z654⟩,⟨Z1553,(R Z5530 u124 124),Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z6837,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z4989 u124 124),Z935,Z935⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨Z2656,Z7096,Z2656,Z2656⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1125,(R (R Z5155 u84 84) u124 124),Z1125,Z1125⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,⟨(R u56 Z2879 56),(R Z7412 u80 80),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4256 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1369,(R Z5366 u90 90),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6746,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7741 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4570,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1585,(R Z5592 u114 114),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6881,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R (R Z5045 u114 114) u124 124),Z974,Z974⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u56 Z2672 56),Z7143,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4081,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5206 u90 90) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,Z6530,Z1971,Z1971⟩,⟨(R u57 Z2939 57),(R Z7466 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4308 u90 90) u124 124),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1391,(R (R Z5410 u90 90) u124 124),Z1391,Z1391⟩,⟨Z2171,Z6777,Z2171,Z2171⟩,⟨Z3337,Z7798,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),(R Z4667 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R Z5666 u114 114),Z1634,Z1634⟩,⟨Z2454,Z6899,Z2454,Z2454⟩,Z3547⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3784,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1051,(R (R Z5081 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7217 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1202 56),(R Z5290 u124 124),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2010 71),Z6622,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,Z4379,Z621,Z621⟩,⟨Z1481,(R Z5471 u124 124),Z1481,Z1481⟩,⟨(R u107 Z2233 107),Z6803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩,⟨⟨(R u1 Z817 1),(R (R Z4919 u84 84) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),(R (R Z5741 u114 114) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z6982 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,Z4966,Z882,Z882⟩,⟨Z1739,Z5958,Z1739,Z1739⟩,⟨Z2640,(R (R Z7072 u28 28) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z266,Z3863,Z266,Z266⟩,⟨Z1099,(R (R Z5125 u84 84) u124 124),Z1099,Z1099⟩,⟨Z1902,Z6350,Z1902,Z1902⟩,⟨(R u62 Z2790 62),Z7318,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5334 u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2069,Z6729,Z2069,Z2069⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7630,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4507 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u63 Z1560 63),(R Z5540 u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z5000 u124 124),Z942,Z942⟩,⟨(R Z1789 u43 43),Z6029,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2660,Z7104,Z2660,Z2660⟩⟩,⟨⟨Z295,Z3886,Z295,Z295⟩,⟨Z1129,(R (R Z5170 u84 84) u124 124),Z1129,Z1129⟩,⟨(R Z1945 u46 46),Z6426,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2885 56),(R Z7442 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z473,(R Z4274 u90 90),Z473,Z473⟩,⟨Z1374,(R Z5375 u90 90),Z1374,Z1374⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6750,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7746 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4623,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1601 u127 127),(R Z5611 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2393 126),(R Z6886 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z982,(R Z5060 u84 84),Z982,Z982⟩,⟨Z1825,Z6122,Z1825,Z1825⟩,⟨(R u56 Z2678 56),Z7150,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4093,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5233 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z6542 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7486 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4328,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5425 u114 114),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2187,(R (R Z6783 u28 28) u80 80),Z2187,Z2187⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨Z768,(R (R Z4688 u114 114) u124 124),Z768,Z768⟩,⟨Z1643,(R Z5687 u114 114),Z1643,Z1643⟩,⟨(R (R Z2478 u46 46) u64 64),Z6918,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1058 117),(R Z5092 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 Z1859 108),Z6206,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2752 117),(R Z7249 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4166 u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R Z5301 u114 114) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2018 71),Z6650,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7564,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,(R Z4400 u114 114),Z631,Z631⟩,⟨Z1490,(R Z5488 u114 114),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R Z4935 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5768 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,(R Z6995 u28 28),Z2572,Z2572⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32157 ok32157)
