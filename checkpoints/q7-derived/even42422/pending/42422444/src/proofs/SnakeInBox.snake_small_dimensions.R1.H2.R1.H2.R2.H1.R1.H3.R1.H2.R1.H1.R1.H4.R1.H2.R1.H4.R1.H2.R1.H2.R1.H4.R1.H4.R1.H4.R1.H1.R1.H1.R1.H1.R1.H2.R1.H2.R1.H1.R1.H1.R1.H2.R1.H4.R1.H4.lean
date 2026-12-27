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
private def s24602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105562176553024) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 112156897542216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 891813891221798932) (lf 120410416439491) (lf 120410416439491)) (lf 3514795)) (node (node (lf 9664798854) (lf 864776894657495068) (lf 9664798854) (lf 9664798854)) (node (lf 8707655931444491223180) (lf 6125012661583527231496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791199888) (lf 936833390257373210) (lf 114912791199888) (lf 114912791199888)) (lf 3473717)) (node (node (lf 14026940557) (lf 105559827677224) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8560181037701221892104) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731139264581) (lf 1044949469739221024) (lf 57731139264581) (lf 57731139264581)) (lf 3506533)) (node (node (lf 10477894764999764770828) (lf 6443040820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 7453277316283856453644) (lf 106115557171377) (lf 106115557171377)) (node (lf 909359) (lf 8560199070791429079082) (lf 909359) (lf 909359)) (lf 9328721960))) (node (node (node (lf 1204359) (lf 119856096297032) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 81371712454676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8560199058696801173524) (lf 114912724082829) (lf 114912724082829)) (lf 3326223)) (node (node (lf 81000834017446539126980612) (lf 8486367050803601473564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 6272631650169745866760) (lf 11879702695) (lf 11879702695)) (node (lf 1728663) (lf 7674701303260138422298) (lf 1728663) (lf 1728663)) (lf 3440961)) (node (node (lf 12013756563) (lf 6711672872) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 828743704692031500) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407277777063) (lf 7674638258362913259556) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 837769591886659638) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 8781559983183671934988) (lf 15235326147) (lf 15235326147)) (node (lf 1657384043480219696) (lf 891817192172601406) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 864785690750451723))) (node (node (node (lf 2483134469) (lf 119852807913483) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 6051162634893771505672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 7010501420816051503126) (lf 5436465227) (lf 5436465227)) (lf 3440925)) (node (node (lf 647179) (lf 864785690750451752) (lf 647179) (lf 647179)) (node (lf 91880723694654925561987088) (lf 8191102041038283653128) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 101166210138144) (lf 122610245066907) (lf 122610245066907)) (lf 3375437)) (node (node (lf 12282159251) (lf 864785692898099244) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 6272586616372495335436) (lf 12953559197) (lf 12953559197)) (node (lf 57731273269289) (lf 8560289139485441769508) (lf 57731273269289) (lf 57731273269289)) (lf 774704900767711243)) (node (node (lf 12819095703) (lf 981884780768084022) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7453178241490100633620) (lf 1630279) (lf 1630279)) (node (lf 958517) (lf 936859785516154954) (lf 958517) (lf 958517)) (lf 105557411659787))) (node (node (node (lf 581639) (lf 774704900767809564) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 7010429355525432049672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 8560145016600784257046) (lf 16040714443) (lf 16040714443)) (lf 3162411)) (node (node (lf 1695903) (lf 837769590141796392) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 909828288926007304) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756454942) (lf 909831583300042784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473755)) (node (node (lf 102815008792731) (lf 864793387331960884) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327662) (lf 7453223273088327909388) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 129757540335786) (lf 8560145025396877279270) (lf 129757540335786) (lf 129757540335786)) (lf 981870490002604060)) (node (node (lf 3422904355) (lf 102261293056058) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 7010501419716539875348) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753327849660) (lf 8560181070686570725444) (lf 140753327849660) (lf 140753327849660)) (lf 981884780365135883)))) (node (node (node (node (lf 155659) (lf 981890277923356683) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 981896874993287244) (lf 11074289796) (lf 11074289796)) (node (lf 1679437) (lf 1044936278552674324) (lf 1679437) (lf 1679437)) (lf 3227913)) (node (node (lf 221195) (lf 85768349843484) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 7453178234893030866952) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 828753601236353050) (lf 6107603027) (lf 6107603027)) (lf 3424567)) (node (node (lf 936845489248239752) (lf 119852807815208) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642742935) (lf 8781559980984648679432) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076773038304034852) (lf 7453232293481722200100) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375473)) (node (node (lf 1279038238836817932) (lf 112156629106740) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 909828289194442764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407076245678) (lf 891813893100847152) (lf 131407076245678) (lf 131407076245678)) (lf 9328820264))) (node (node (node (lf 1335435) (lf 9328951368) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 909811794976522266) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 8781587009179482718228) (lf 130306155323589) (lf 130306155323589)) (lf 3293463)) (node (node (lf 112711552868493) (lf 918820091528314908) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 7305649318299359805448) (lf 12819226795) (lf 12819226795)) (node (lf 14967005383) (lf 7674755346455666966554) (lf 14967005383) (lf 14967005383)) (lf 3547567)) (node (node (lf 3557007381) (lf 864785690750517292) (lf 3557007381) (lf 3557007381)) (node (lf 105015911276699) (lf 7453151215494289850380) (lf 105015911276699) (lf 105015911276699)) (node (lf 127008828350631) (lf 891813892295540772) (lf 127008828350631) (lf 127008828350631)) (lf 3473789)) (node (node (lf 2214846487) (lf 864791188845625398) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 675621310113693716) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 1071961177267748926) (lf 974931) (lf 974931)) (lf 918828891312324652))) (node (node (node (lf 10000343173) (lf 126450682986507) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 828739306377019400) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 7453250300183650320406) (lf 5302214727) (lf 5302214727)) (lf 3178785)) (node (node (lf 1187979) (lf 94564442800168) (lf 1187979) (lf 1187979)) (node (lf 105564995961004) (lf 828755799051681800) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867162) (lf 909820588183601184) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211601)) (node (node (lf 1543675913) (lf 94564711465004) (lf 1543675913) (lf 1543675913)) (node (lf 4362592315) (lf 7453178237092054122508) (lf 4362592315) (lf 4362592315)) (node (lf 7047028777) (lf 7453277330577507614758) (lf 7047028777) (lf 7047028777)) (lf 819740897712504843)) (node (node (lf 53328528793629) (lf 864793388674187322) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027628456416746422278) (lf 792714901499150356) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2105577) (lf 7305793463174249873470) (lf 2105577) (lf 2105577)) (lf 112155286732811))) (node (node (node (lf 1630343) (lf 85766739132444) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 7674512142180183867400) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 7453376400973216923670) (lf 1712209) (lf 1712209)) (lf 3309867)) (node (node (lf 1140957193) (lf 981884780365135912) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1071957875511640072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 909834881834975264) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 120409073885339) (lf 981886979388424244) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 7305658327697637818380) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 893005) (lf 8560226090190170095654) (lf 893005) (lf 893005)) (lf 85771235917852)) (node (node (lf 15235063971) (lf 1035933474257174592) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 828753600833699860) (lf 57729796874249) (lf 57729796874249)) (node (lf 210014640521278) (lf 8560226106682844512324) (lf 210014640521278) (lf 210014640521278)) (lf 864793387331960839)))) (node (node (node (node (lf 548899) (lf 105562445217856) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 112156897706060) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 8560145015501272629268) (lf 44535388872717) (lf 44535388872717)) (lf 3244301)) (node (node (lf 1269899) (lf 8043600157037493141532) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 747672307484590088) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8191120065332397817882) (lf 14698569923) (lf 14698569923)) (lf 3473723)) (node (node (lf 1812127763) (lf 112155823800360) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 8781695088973470040072) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 57731273252903) (lf 6494019616045590200356) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 121506572230805) (lf 6711574580) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 7674701295563557027852) (lf 1597507) (lf 1597507)) (node (lf 7449747505) (lf 7231979457584931782704) (lf 7449747505) (lf 7449747505)) (lf 6711214091))) (node (node (node (lf 1597603) (lf 981896874993221643) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 114357061681184) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 101165136347158) (lf 130305886822541) (lf 130305886822541)) (lf 3522841)) (node (node (lf 6346382602072256233604) (lf 1035913683047972892) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 8560027915313891016712) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 8560226083593100328986) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 85771907383428) (lf 94564442865708) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221082) (lf 8781316788803793485836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1044962122311188646) (lf 7231979450987862016036) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3383707)) (node (node (lf 4228112411) (lf 864791190724673590) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 7453160227091591118868) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 999906881764573252) (lf 679987) (lf 679987)) (lf 94564711235595))) (node (node (node (lf 11074117765) (lf 119853479051275) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 8559919828922833928200) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 891813891356016662) (lf 7449731143) (lf 7449731143)) (lf 3162407)) (node (node (lf 1695889) (lf 102258474123304) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 828759097586614280) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832853197) (lf 104465953177632) (lf 14832853197) (lf 14832853197)) (lf 3391829)) (node (node (lf 153933775536136) (lf 94564711563308) (lf 153933775536136) (lf 153933775536136)) (node (lf 96111964126363120197550110) (lf 101164465258508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906463915) (lf 882806693175001126) (lf 15906463915) (lf 15906463915)) (lf 864776894657298443)) (node (node (lf 53330676293661) (lf 8486367067296275890234) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 891794094777696276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181769912) (lf 7453376422963449479230) (lf 17181769912) (lf 17181769912)) (lf 6711312395))) (node (node (node (lf 4899020805) (lf 85768618180636) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292621) (lf 828744803935240200) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 8560199059796312801302) (lf 5436448841) (lf 5436448841)) (lf 3506477)) (node (node (lf 2214731785) (lf 102260219002920) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8560145008904202862600) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556703776) (lf 909835981346619424) (lf 193520556703776) (lf 193520556703776)) (lf 3440993)) (node (node (lf 8043618172539944263818) (lf 105558753935412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 828755799320117260) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315497005) (lf 891813892698193962) (lf 7315497005) (lf 7315497005)) (lf 9060122664)) (node (node (lf 12013887651) (lf 105559827841088) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 828755799856988180) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139)) (lf 102260219002887)))) (node (node (node (node (lf 1204357) (lf 9060384840) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 126450683084884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531337228) (lf 7453376399873705295892) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3211535)) (node (node (lf 42334217707533) (lf 837755299040804892) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243495) (lf 909801896485847048) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 891813891624452122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277119)) (node (node (lf 14161191059) (lf 6443139112) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 6051198665889813790732) (lf 1531963) (lf 1531963)) (node (lf 131407277777123) (lf 828759099465662500) (lf 131407277777123) (lf 131407277777123)) (lf 3252619)) (node (node (lf 846763051944411276) (lf 6711672884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570617411) (lf 8781541968785162420236) (lf 5570617411) (lf 5570617411)) (node (lf 7047094321) (lf 7453376415266868084784) (lf 7047094321) (lf 7047094321)) (lf 94561490010123))) (node (node (node (lf 1409359877) (lf 112156897542155) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 909831586185822270) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132620) (lf 1044917583901622294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293467)) (node (node (lf 139275) (lf 1035913683048071196) (lf 139275) (lf 139275)) (node (lf 3288703017) (lf 7010510420318724866056) (lf 3288703017) (lf 3288703017)) (node (lf 1558297154224275482) (lf 101166075904032) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162443)) (node (node (lf 85771907383428) (lf 819749696892747820) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 6493929530858903093260) (lf 12953559227) (lf 12953559227)) (node (lf 7047274597) (lf 8560145024297365651492) (lf 7047274597) (lf 7047274597)) (lf 3506559)) (node (node (lf 6375858207) (lf 918834386253217846) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 6051225691885624573972) (lf 112163408068740) (lf 112163408068740)) (node (lf 1728691) (lf 936857586492899398) (lf 1728691) (lf 1728691)) (lf 100059182432267))) (node (node (node (lf 13221798021) (lf 6711672843) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 6051198663690790535176) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1044936278686892054) (lf 14966989007) (lf 14966989007)) (lf 3309863)) (node (node (lf 1302663) (lf 119852807651368) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8560081958509419560968) (lf 3959873587) (lf 3959873587)) (node (lf 6510338139) (lf 114361557975072) (lf 6510338139) (lf 6510338139)) (lf 3539285)) (node (node (lf 85232590831888008332066826) (lf 100060390408244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 6125057699778824273932) (lf 106115691372703) (lf 106115691372703)) (node (lf 15235375275) (lf 999900283486847014) (lf 15235375275) (lf 15235375275)) (lf 918820090991050763)) (node (node (lf 1335331) (lf 918836585276473402) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1044916484389994516) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105533) (lf 8191264200311683235902) (lf 2105533) (lf 2105533)) (lf 837769595577647158))) (node (node (node (lf 79174032212100) (lf 774704904257503260) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 7674521149379438624776) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 765696601867157530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244337)) (node (node (lf 5436088337) (lf 105557948629032) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 8191237149027105013768) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007363) (lf 999910174259494944) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 18143888236565) (lf 1035933474257109044) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 8191120057635816423436) (lf 106115691421881) (lf 106115691421881)) (node (lf 1957999) (lf 7453340383171314171946) (lf 1957999) (lf 1957999)) (lf 105557411561483)) (node (node (lf 55528357437477) (lf 105559827939392) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893214411) (lf 7674638249566820237332) (lf 13893214411) (lf 13893214411)) (node (lf 3350935) (lf 8781650089261079969866) (lf 3350935) (lf 3350935)) (lf 102261292744715))))) (node (node (node (node (node (lf 155653) (lf 105557948629003) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 6711574600) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 909828289731313684) (lf 14698537163) (lf 14698537163)) (lf 3383707)) (node (node (lf 9664798852) (lf 85766739230748) (lf 9664798852) (lf 9664798852)) (node (lf 8707709976289488486540) (lf 828747002958528520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027440272) (lf 6493992588950267789338) (lf 14027440272) (lf 14027440272)) (lf 3506485)) (node (node (lf 11879456905) (lf 1035933474257109032) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 7674755336560062316552) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139018789) (lf 1044957166320730144) (lf 57731139018789) (lf 57731139018789)) (lf 3359079)) (node (node (lf 10477894764999764770828) (lf 6711476276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 855785093665898508) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927759) (lf 8191291210914331230250) (lf 7449927759) (lf 7449927759)) (lf 112155286634507))) (node (node (node (lf 1335431) (lf 9060483144) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 909808496441638932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 8781559987581718446100) (lf 130305886871749) (lf 130305886871749)) (lf 3211543)) (node (node (lf 81000834017453136398098442) (lf 85767544700956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 6493992579054663139336) (lf 12819243183) (lf 12819243183)) (node (lf 1827015) (lf 7674728324857902694426) (lf 1827015) (lf 1827015)) (lf 3473729)) (node (node (lf 14161240211) (lf 126450683084840) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 7010429357724455305228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108608413863) (lf 8560081973902582349860) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 990895282651824268) (lf 837769592691966006) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624729795) (lf 8560226075896518934540) (lf 13624729795) (lf 13624729795)) (node (lf 974965) (lf 909831590682116158) (lf 974965) (lf 974965)) (lf 94562832187403))) (node (node (node (lf 4630618117) (lf 119856096297044) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 6124949611188743929864) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 828753600967917590) (lf 5436465223) (lf 5436465223)) (lf 3473693)) (node (node (lf 647199) (lf 94562832187432) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8560036922513145774088) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 909818389160312864) (lf 122610245001371) (lf 122610245001371)) (lf 3457357)) (node (node (lf 12282224791) (lf 864785693166534700) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 828747003226963980) (lf 12684992669) (lf 12684992669)) (node (lf 7047258185) (lf 828755801064947750) (lf 7047258185) (lf 7047258185)) (lf 774704907143184412)) (node (node (lf 14966579351) (lf 981884781036519478) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 738671705165398036) (lf 43435608825923) (lf 43435608825923)) (node (lf 974951) (lf 999910180299456586) (lf 974951) (lf 974951)) (lf 105562444922932))) (node (node (node (lf 1122439) (lf 85765396955164) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 7231790284410349322248) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 7453367393773962166294) (lf 14966972615) (lf 14966972615)) (lf 3195179)) (node (node (lf 1695919) (lf 864791188308672552) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 936849886690279432) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 936853181466918944) (lf 14967070927) (lf 14967070927)) (lf 3490139)) (node (node (lf 120407194837147) (lf 102259413696564) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299327646) (lf 8560027917512914272268) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130857051963562) (lf 7453376409769309945894) (lf 130857051963562) (lf 130857051963562)) (lf 85768349646859)) (node (node (lf 11208532131) (lf 918839882200711232) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 7453223277486374420500) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449862207) (lf 7674755369545411149892) (lf 7449862207) (lf 7449862207)) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 981890281211904064) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 112156897607756) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1071957876316946452) (lf 44535388921925) (lf 44535388921925)) (lf 3326217)) (node (node (lf 352267) (lf 85768618278940) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 7674539163777948139528) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 7453232287984164061210) (lf 1794259) (lf 1794259)) (lf 3359035)) (node (node (lf 1204243) (lf 6443040808) (lf 1204243) (lf 1204243)) (node (lf 855785096552530086) (lf 8191291192222633558024) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1892455) (lf 7674593222366639472676) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 1279039888305586188) (lf 112156897542196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620231151792) (lf 936849886958714892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449976913) (lf 909828291610361904) (lf 7449976913) (lf 7449976913)) (lf 119852807553035))) (node (node (node (lf 1597579) (lf 126453166161992) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 936833392740794394) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 6051225692985136201750) (lf 114912724033677) (lf 114912724033677)) (lf 3408153)) (node (node (lf 95118293049477) (lf 981870486714220572) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 7453223270889304653832) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 8191264180520473935898) (lf 14161600663) (lf 14161600663)) (lf 3162439)) (node (node (lf 5704491029) (lf 94562832252972) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 7674512144379207122956) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143297191) (lf 936849888569327652) (lf 131407143297191) (lf 131407143297191)) (lf 3506557)) (node (node (lf 4228128799) (lf 864791189650931766) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181763) (lf 6124994653782087483412) (lf 42336097181763) (lf 42336097181763)) (node (lf 974899) (lf 891820490707484740) (lf 974899) (lf 974899)) (lf 94567328809004))) (node (node (node (lf 11074084997) (lf 119853210615815) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 7010393326728413020168) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 7453277321781414592534) (lf 6375989323) (lf 6375989323)) (lf 3277089)) (node (node (lf 1187975) (lf 94564711235624) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 7010528434717234380808) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253801626) (lf 101166881308704) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244369)) (node (node (lf 2214780937) (lf 918828888426643500) (lf 2214780937) (lf 2214780937)) (node (lf 4362592311) (lf 8191048000041778364428) (lf 4362592311) (lf 4362592311)) (node (lf 1908966) (lf 7674638259462424887334) (lf 1908966) (lf 1908966)) (lf 819740903416971292)) (node (node (lf 4362346525) (lf 8043645209526441345082) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 101165002129428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248886969) (lf 7453367415764194721854) (lf 17248886969) (lf 17248886969)) (lf 5637570571))) (node (node (node (lf 1122313) (lf 85767544438812) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786292748) (lf 8559955857719852957704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 8560181045397803286550) (lf 44535523156041) (lf 44535523156041)) (lf 3391789)) (node (node (lf 2214731789) (lf 100062001020968) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 7305766411889671651336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818512) (lf 936856480001851424) (lf 193520556818512) (lf 193520556818512)) (lf 3318163)) (node (node (lf 120409073901723) (lf 102261024309300) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 7453232280287582666764) (lf 1581121) (lf 1581121)) (node (lf 892973) (lf 8560289140584953397286) (lf 892973) (lf 892973)) (lf 1035913683047514123)) (node (node (lf 11476983971) (lf 918839883542921280) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077006856) (lf 7453232284685629177876) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 210014103650366) (lf 8560289157077627813956) (lf 210014103650366) (lf 210014103650366)) (lf 864793387331960843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257109003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1035940071327137868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12248998395249496195084) (lf 7305793440084505690132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3260685)) (node (node (lf 1400971) (lf 7084387479601361141788) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 101164196823048) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7453277323980437848090) (lf 14698569875) (lf 14698569875)) (lf 3506491)) (node (node (lf 10134659219) (lf 112156629106728) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 5534689831825006821388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029808136231) (lf 828755800930730020) (lf 61029808136231) (lf 61029808136231)) (lf 3506545)) (node (node (lf 121506572230797) (lf 126450682986548) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 8560145011103226118156) (lf 4765294659) (lf 4765294659)) (node (lf 7315726417) (lf 7453340386469849055280) (lf 7315726417) (lf 7315726417)) (lf 9328951336))) (node (node (node (lf 7158066364012550996100) (lf 981896878281670732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 909823889604427824) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132676) (lf 882787994900365334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195163)) (node (node (lf 7526974222789667537028) (lf 981870487116922908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 6272640657369000624136) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 8781587012478017601562) (lf 52232909905947) (lf 52232909905947)) (lf 3293511)) (node (node (lf 85771907383428) (lf 6863008545114027376684) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 5682272791614206427148) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1071984270166769830) (lf 7305766427282834440228) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408255)) (node (node (lf 6375596059) (lf 8486367065097252634678) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 7674521155976508391444) (lf 55531042086981) (lf 55531042086981)) (node (lf 13651122103079349665842) (lf 1044942878038360132) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94567328940076))) (node (node (node (lf 13221601413) (lf 119856096378970) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 5534689829625983565832) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 909828289865531414) (lf 7449862223) (lf 7449862223)) (lf 3211559)) (node (node (lf 1302667) (lf 105557411659816) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 7010555456314998652936) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 107764488110112) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 1269787) (lf 981879283209945132) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 855760899175350284) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040878283) (lf 891813892429758502) (lf 16040878283) (lf 16040878283)) (lf 864776899690758172)) (node (node (lf 4362346513) (lf 918836583665827898) (lf 4362346513) (lf 4362346513)) (node (lf 15503843527) (lf 909808493555613716) (lf 15503843527) (lf 15503843527)) (node (lf 25502318700) (lf 7674737351848366751806) (lf 25502318700) (lf 25502318700)) (lf 9328951348))) (node (node (node (lf 2751602697) (lf 774704901304713244) (lf 2751602697) (lf 2751602697)) (node (lf 95119232770189) (lf 7231799291609604079624) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 8781559988681230073878) (lf 6510223437) (lf 6510223437)) (lf 3522861)) (node (node (lf 3288473609) (lf 981886979388424232) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 7305793433487435923464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 999907975236206624) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 8043618171440365453450) (lf 981890277923356724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 7305676342096147333132) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941709) (lf 909828291207708714) (lf 1941709) (lf 1941709)) (lf 3489988619)) (node (node (lf 15235113123) (lf 981890278326222912) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500821782538) (lf 7453250299084138692628) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 3227907) (lf 8560226107782356140102) (lf 3227907) (lf 3227907)) (lf 102260219002891)))) (node (node (node (node (lf 1335429) (lf 5637734411) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 119853479100506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 7674737328758622568468) (lf 114912724082885) (lf 114912724082885)) (lf 3244303)) (node (node (lf 42334217805837) (lf 864776895999770652) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 936823494652723208) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685190164) (lf 909828290133966874) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3350935)) (node (node (lf 10403111059) (lf 6711574568) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608643271) (lf 7010555471708161441828) (lf 128108608643271) (lf 128108608643271)) (lf 3449251)) (node (node (lf 990878240020267148) (lf 126450683084852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 7674755338759085572108) (lf 13356277955) (lf 13356277955)) (node (lf 1657385143260479568) (lf 8191264192615101841456) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 819749693805658123))) (node (node (node (lf 2483101701) (lf 112159514984524) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 5460866824533992112136) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 6272631657866327261206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326235)) (node (node (lf 90119) (lf 94561490010152) (lf 90119) (lf 90119)) (node (lf 4362477613) (lf 7305658325498614562824) (lf 4362477613) (lf 4362477613)) (node (lf 1558297154224209946) (lf 909817289648668704) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195211)) (node (node (lf 10470203524) (lf 7084387488397454164012) (lf 10470203524) (lf 10470203524)) (node (lf 12685107373) (lf 828744804203675660) (lf 12685107373) (lf 12685107373)) (node (lf 57731273498665) (lf 7674728330355460833316) (lf 57731273498665) (lf 57731273498665)) (lf 3539327)) (node (node (lf 10671579287) (lf 981884780365381686) (lf 10671579287) (lf 10671579287)) (node (lf 13222035588) (lf 6272586620770541846548) (lf 13222035588) (lf 13222035588)) (node (lf 15168323762) (lf 999907981276201030) (lf 15168323762) (lf 15168323762)) (lf 100064886702132))) (node (node (node (lf 73735) (lf 126450683084811) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 6124985639985762959368) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1071957876451164182) (lf 16040730831) (lf 16040730831)) (lf 3326247)) (node (node (lf 1433735) (lf 6442876968) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 855785093397463048) (lf 12550856883) (lf 12550856883)) (node (lf 6510338127) (lf 122058139484192) (lf 6510338127) (lf 6510338127)) (lf 3359067)) (node (node (lf 85232590957989897477251082) (lf 100061195714612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309487) (lf 6493992581253686394892) (lf 105015911309487) (lf 105015911309487)) (node (lf 130857723248842) (lf 1044936279760633894) (lf 130857723248842) (lf 130857723248842)) (lf 85767544340491)) (node (node (lf 2617548835) (lf 102261024522298) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 6272631656766815633428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941725) (lf 8560226103384309628990) (lf 1941725) (lf 1941725)) (lf 100064618414134))) (node (node (node (lf 79174032212100) (lf 774704904525938716) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 8191029983444245594120) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027440332) (lf 101165404782618) (lf 14027440332) (lf 14027440332)) (lf 3375413)) (node (node (lf 5436219409) (lf 105558753935400) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 8560172030501967134728) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007331) (lf 1044946171204288544) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 18143888236557) (lf 112155286896692) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8560054939110678544396) (lf 106115691389105) (lf 106115691389105)) (node (lf 909415) (lf 7453376411968333201450) (lf 909415) (lf 909415)) (lf 105562444922920)) (node (node (lf 55528894308389) (lf 1035933474257371200) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 8560081965106489327636) (lf 120410282221763) (lf 120410282221763)) (node (lf 3416479) (lf 8560289163674697580624) (lf 3416479) (lf 3416479)) (lf 102263910334522))))) (node (node (node (node (node (lf 286725) (lf 918839882200645643) (lf 286725) (lf 286725)) (node (lf 11544076450) (lf 119853479051336) (lf 11544076450) (lf 11544076450)) (node (lf 14698504387) (lf 936849887495585812) (lf 14698504387) (lf 14698504387)) (lf 3178761)) (node (node (lf 1138699) (lf 85767544537116) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7231817306008113594376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423888) (lf 828752501724708890) (lf 14027423888) (lf 14027423888)) (lf 3522869)) (node (node (lf 14026940553) (lf 112155286896680) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 8191264170624869285896) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076773038304280644) (lf 6494001601647080685604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424615)) (node (node (lf 1279039888305635348) (lf 126450682888244) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194305118384) (lf 882806691430170636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911055) (lf 855785096081817648) (lf 16040911055) (lf 16040911055)) (lf 112159514787880))) (node (node (node (lf 1597575) (lf 9328918600) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 909809595953266710) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 8191291198819703324692) (lf 112713566560397) (lf 112713566560397)) (lf 3227927)) (node (node (lf 95118293082253) (lf 85768350007324) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 828752500516749320) (lf 16040468655) (lf 16040468655)) (node (lf 1826967) (lf 8560172040397571784730) (lf 1826967) (lf 1826967)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 126450683117608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 7231790286609372577804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526599) (lf 855785095276511268) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 1302559) (lf 837769592960401462) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8781695091172493295628) (lf 14161633475) (lf 14161633475)) (node (lf 958547) (lf 936853188446388286) (lf 958547) (lf 958547)) (lf 94567328710700))) (node (node (node (lf 4630814725) (lf 6443139083) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702001000833034) (lf 6272523563778688778248) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6376005711) (lf 7453232285785140805654) (lf 6376005711) (lf 6376005711)) (lf 3490077)) (node (node (lf 647215) (lf 94563637493800) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 8781397851398063046664) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 1044926379994693664) (lf 120410684874907) (lf 120410684874907)) (lf 3490125)) (node (node (lf 819742003734659206) (lf 8486367059599694495788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 7010456379322219577356) (lf 1564735) (lf 1564735)) (node (lf 7047258153) (lf 7453250308979743342630) (lf 7047258153) (lf 7047258153)) (lf 85765396856843)) (node (node (lf 14966841503) (lf 100062269800502) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 747678904554356756) (lf 56629748359235) (lf 56629748359235)) (node (lf 974903) (lf 999913478834339920) (lf 974903) (lf 974903)) (lf 9060286516))) (node (node (node (lf 1237127) (lf 837755296490520604) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 7305577260705321746440) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 7674728322658879438870) (lf 16040714439) (lf 16040714439)) (lf 3244331)) (node (node (lf 7600842271574581133446) (lf 100060390408232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 837769598262853778) (lf 999900281473581064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967070879) (lf 1044939574134423584) (lf 14967070879) (lf 14967070879)) (lf 3539291)) (node (node (lf 102814874558611) (lf 918836583665713204) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 6272640659568023879692) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1941613) (lf 8191264187117543702566) (lf 1941613) (lf 1941613)) (lf 85771235885084)) (node (node (lf 11476967587) (lf 981890277923422272) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 7674584206371291693076) (lf 44535120437257) (lf 44535120437257)) (node (lf 210014640652382) (lf 8560199085085080240196) (lf 210014640652382) (lf 210014640652382)) (lf 100062001020939)))) (node (node (node (node (lf 548875) (lf 105559559241739) (lf 548875) (lf 548875)) (node (lf 11544076420) (lf 981896875395989580) (lf 11544076420) (lf 11544076420)) (node (lf 44535388921869) (lf 7231979442191768993812) (lf 44535388921869) (lf 44535388921869)) (lf 3178765)) (node (node (lf 614411) (lf 1035913683047710748) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8559982879317617229832) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 7453250302382673575962) (lf 1728707) (lf 1728707)) (lf 3391803)) (node (node (lf 1543675923) (lf 6711476264) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530070) (lf 8560226073697495678984) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 61029942616135) (lf 8191102056431446442020) (lf 61029942616135) (lf 61029942616135)) (lf 3441009)) (node (node (lf 86322065875085) (lf 119852807913524) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119024) (lf 999900281742016524) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944145) (lf 936849889374634032) (lf 7449944145) (lf 7449944145)) (lf 119856096297000))) (node (node (node (lf 1335443) (lf 112155823800331) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 96764875374624) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 6272586621870053474326) (lf 121510062301325) (lf 121510062301325)) (lf 3424537)) (node (node (lf 112710479093893) (lf 85768350105628) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7674584199774221926408) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 8781559990880253329434) (lf 14966907031) (lf 14966907031)) (lf 3211591)) (node (node (lf 5704687637) (lf 94563637559340) (lf 5704687637) (lf 5704687637)) (node (lf 102816351084699) (lf 8191020978444014092300) (lf 102816351084699) (lf 102816351084699)) (node (lf 1071984270166999238) (lf 999900283352629284) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539325)) (node (node (lf 6375612447) (lf 8043645207327418089526) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 6272568606372032331796) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 909834889216999492) (lf 811091) (lf 811091)) (lf 981879282806915083))) (node (node (node (lf 13221568645) (lf 119853210615819) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 7305541231908302716936) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 855785094336987158) (lf 7449731147) (lf 7449731147)) (lf 3195173)) (node (node (lf 1302673) (lf 1035922479140667432) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 7305676339897124077576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 909823886718533664) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260753)) (node (node (lf 2214764553) (lf 918828888695078956) (lf 2214764553) (lf 2214764553)) (node (lf 4362592303) (lf 8781343810401557757964) (lf 4362592303) (lf 4362592303)) (node (lf 16040960227) (lf 8560081975002093977638) (lf 16040960227) (lf 16040960227)) (lf 837755296490422283)) (node (node (lf 6509830173) (lf 864793389479493690) (lf 6509830173) (lf 6509830173)) (node (lf 12027736542807803314182) (lf 855765297221861396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2105529) (lf 7674728344649111994430) (lf 2105529) (lf 2105529)) (lf 9328820276))) (node (node (node (lf 1140924421) (lf 981870486713860124) (lf 1140924421) (lf 1140924421)) (node (lf 11068532857727317475340) (lf 5682272789415183171592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465225) (lf 7674755344256643710998) (lf 5436465225) (lf 5436465225)) (lf 3440941)) (node (node (lf 3288473613) (lf 864793387331960872) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 7453340364479616499720) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 999906875724562464) (lf 193520556818464) (lf 193520556818464)) (lf 3375457)) (node (node (lf 6862900449933387776138) (lf 105557948629044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 8560036924712169029644) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693645) (lf 828759099868315690) (lf 7315693645) (lf 7315693645)) (lf 94560953106443)) (node (node (lf 12013854883) (lf 918839883811356736) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 7674593213570546450452) (lf 1663051) (lf 1663051)) (node (lf 2105537) (lf 7674755370644922777670) (lf 2105537) (lf 2105537)) (lf 102263910105146)))) (node (node (node (node (lf 1106053) (lf 1035933476740448320) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 119853479051348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 7674728321559367811092) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3293453)) (node (node (lf 1663115) (lf 837755298235498524) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 882780298318970888) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685304900) (lf 7674638252865355120666) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3522875)) (node (node (lf 10403094675) (lf 112156897542184) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 5682263784414951669772) (lf 12953526455) (lf 12953526455)) (node (lf 65427854647335) (lf 7010528450110397169700) (lf 65427854647335) (lf 65427854647335)) (lf 3359091)) (node (node (lf 103914386137229) (lf 119853210615860) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 7453376395475658784780) (lf 5033730115) (lf 5033730115)) (node (lf 7315726385) (lf 7674701315354766327856) (lf 7315726385) (lf 7315726385)) (lf 126452897726504))) (node (node (node (lf 1089541) (lf 112156629106699) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 111063023394890) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 909809593067241494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244315)) (node (node (lf 7527046280383705464964) (lf 981870487385358364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719401) (lf 6494001586253917896712) (lf 3288719401) (lf 3288719401)) (node (lf 52232909840411) (lf 747687700647411744) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 10470203538) (lf 7084369473998944649260) (lf 10470203538) (lf 10470203538)) (node (lf 846779546229620890) (lf 6051207673089068548108) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1071983720075411622) (lf 7453340379872779288612) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441023)) (node (node (lf 4228112407) (lf 100062269603894) (lf 4228112407) (lf 4228112407)) (node (lf 13691822274) (lf 8559964871516177481748) (lf 13691822274) (lf 13691822274)) (node (lf 1859795) (lf 1071964475802632260) (lf 1859795) (lf 1859795)) (lf 1035922479140667403))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 5682263782215928414216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 936849887629803542) (lf 14027448523) (lf 14027448523)) (lf 3227943)) (node (node (lf 1433739) (lf 4832264232) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 7305703361494888349704) (lf 3691421747) (lf 3691421747)) (node (lf 14832738461) (lf 108863999754272) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 50031738724379) (lf 981879283478380588) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 909804095509102604) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040878251) (lf 909828290939273254) (lf 16040878251) (lf 16040878251)) (lf 85766739034123)) (node (node (lf 6510092321) (lf 102260219117626) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 936830091722489876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2105581) (lf 8560181067388035842110) (lf 2105581) (lf 2105581)) (lf 126450682724363))) (node (node (node (lf 4899282953) (lf 7084324429206577840156) (lf 4899282953) (lf 4899282953)) (node (lf 130303739125901) (lf 7305586267904576503816) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 8560226081394077073430) (lf 6510223433) (lf 6510223433)) (lf 3178801)) (node (node (lf 5435957257) (lf 102261024309288) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 7453367386077380771848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 1044943972181000224) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 105559559241780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 7453250294686092181516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941677) (lf 936849888971980842) (lf 1941677) (lf 1941677)) (lf 9328558120)) (node (node (lf 1351717) (lf 981890278594658368) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 828759098391920660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3252619) (lf 8191291228506517274698) (lf 3252619) (lf 3252619)) (lf 981886979388424203)))) (node (node (node (node (lf 1597573) (lf 9328820296) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 1035947767908532314) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301387) (lf 7674755343157132083220) (lf 121510062301387) (lf 121510062301387)) (lf 3260687)) (node (node (lf 80999653353768227677749252) (lf 8043645193033766928412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1044909887320227848) (lf 7449600047) (lf 7449600047)) (node (lf 1827027) (lf 936849887898239002) (lf 1827027) (lf 1827027)) (lf 3375425)) (node (node (lf 12013723795) (lf 119853210615848) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 6272559594774731063308) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608643239) (lf 7305703376888051138596) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 990895282651873428) (lf 126450683117620) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624713411) (lf 8191264172823892541452) (lf 13624713411) (lf 13624713411)) (node (lf 1657385143260479536) (lf 8560226095687728234544) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 837764092583575563))) (node (node (node (lf 4630585349) (lf 1035940071326973963) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 5534653800828964536328) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854109071898083468) (lf 6493992586751244533782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3375389)) (node (node (lf 253963) (lf 819749693805658152) (lf 253963) (lf 253963)) (node (lf 4362477609) (lf 7453232278088559411208) (lf 4362477609) (lf 4362477609)) (node (lf 1558295504352788506) (lf 1044925280483049504) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244363)) (node (node (lf 1237015) (lf 864785691287486508) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 7453160222693544607756) (lf 12685107357) (lf 12685107357)) (node (lf 7047274569) (lf 8560172045895129923620) (lf 7047274569) (lf 7047274569)) (lf 9060024331)) (node (node (lf 12819095707) (lf 100062001266742) (lf 12819095707) (lf 12819095707)) (node (lf 112163408068740) (lf 828747003763834900) (lf 112163408068740) (lf 112163408068740)) (node (lf 958565) (lf 1044943977549987910) (lf 958565) (lf 958565)) (lf 102258474123275))) (node (node (node (lf 188423) (lf 126450683117579) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 6493920521460625080328) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7231979443291280621590) (lf 13893198023) (lf 13893198023)) (lf 3408169)) (node (node (lf 1695879) (lf 6711312424) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 882806691161735176) (lf 12282388643) (lf 12282388643)) (node (lf 6510338079) (lf 127555697704992) (lf 6510338079) (lf 6510338079)) (lf 3391835)) (node (node (lf 85232590957989897410068490) (lf 981884780365135924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 828752500785184780) (lf 105015911309471) (lf 105015911309471)) (node (lf 130857723248810) (lf 1071957877524906022) (lf 130857723248810) (lf 130857723248810)) (lf 85771235786780)) (node (node (lf 2885984291) (lf 102261292957754) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 6493992585651732906004) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941693) (lf 8560289153779092930622) (lf 1941693) (lf 1941693)) (lf 100061195714571))) (node (node (node (lf 79174032212100) (lf 819740897712701468) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 8559964864919107715080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912791199888) (lf 855768595756744730) (lf 114912791199888) (lf 114912791199888)) (lf 3391797)) (node (node (lf 9731940489) (lf 981890277923356712) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 7453376393276635529224) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859779) (lf 1071967769371164704) (lf 1859779) (lf 1859779)) (lf 3424613)) (node (node (lf 15944730714125) (lf 5637734452) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 828759097855049740) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927759) (lf 7674755355251759988778) (lf 7449927759) (lf 7449927759)) (lf 9060286504)) (node (node (lf 55528894341157) (lf 112155823800392) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 855785094202769428) (lf 13758980291) (lf 13758980291)) (lf 3449251) (lf 1035930175722176523))))) (node (node (node (node (node (lf 548869) (lf 105558753935371) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 6711672904) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 999900282278887444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211529)) (node (node (lf 106507) (lf 981870486713958428) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 7305604282303086018568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 7453223280784909303834) (lf 1728595) (lf 1728595)) (lf 3359031)) (node (node (lf 14027202705) (lf 5637734440) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 8560199052099731406856) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076773038304280612) (lf 828753601907441700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 1279039888305635340) (lf 112155823800372) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595545776) (lf 891813890684928012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911023) (lf 882806693846089776) (lf 16040911023) (lf 16040911023)) (lf 9060384808))) (node (node (node (lf 1204363) (lf 9060515912) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 765696606900404250) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 8560226080294565445652) (lf 121510062301381) (lf 121510062301381)) (lf 3277079)) (node (node (lf 112710479126669) (lf 85768618442780) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 7010501413119470108680) (lf 11745452199) (lf 11745452199)) (node (lf 1630359) (lf 7453376403172240179226) (lf 1630359) (lf 1630359)) (lf 3522881)) (node (node (lf 1220629) (lf 837764092583641132) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 7305577262904345001996) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143526567) (lf 882806693040783396) (lf 131407143526567) (lf 131407143526567)) (lf 3441021)) (node (node (lf 2214846491) (lf 8486340043499488362550) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 5682272796012252938260) (lf 15235375299) (lf 15235375299)) (node (lf 958515) (lf 1044939579503476798) (lf 958515) (lf 958515)) (lf 918828887084204043))) (node (node (node (lf 9463472261) (lf 9328918612) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 6493884492663606050824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 6494019608349008805910) (lf 7449747535) (lf 7449747535)) (lf 3522845)) (node (node (lf 81605370723245044590002182) (lf 981879282806915112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 6494019600652427411464) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 101166478606368) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178833)) (node (node (lf 2214780949) (lf 918828887084433452) (lf 2214780949) (lf 2214780949)) (node (lf 35738356244535) (lf 7231817308207136849932) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139051561) (lf 828759099599880230) (lf 57731139051561) (lf 57731139051561)) (lf 85771235524636)) (node (node (lf 999903581552459926) (lf 864793387868880954) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 765693303332274196) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798647) (lf 1044949475108126800) (lf 7986798647) (lf 7986798647)) (lf 4832264203))) (node (node (node (lf 1368199) (lf 864776894657396764) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 7453151213295266594824) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 8560172038198548529174) (lf 16040845519) (lf 16040845519)) (lf 3260715)) (node (node (lf 1187857) (lf 100061195714600) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 1044936277747367944) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 891820483057057824) (lf 122610177917086) (lf 122610177917086)) (lf 3244383)) (node (node (lf 120407060603027) (lf 102260219002932) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 828753600296828940) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 893029) (lf 8191291208715307974694) (lf 893029) (lf 893029)) (lf 85768618082315)) (node (node (lf 12013838499) (lf 105559827742784) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 8560027921910960783380) (lf 57729259970569) (lf 57729259970569)) (node (lf 210014640652350) (lf 8191291225207982391364) (lf 210014640652350) (lf 210014640652350)) (lf 100064887046198)))) (node (node (node (node (lf 286739) (lf 105559827677195) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 981896875664425036) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 7453340371076686266388) (lf 42336231399437) (lf 42336231399437)) (lf 3195149)) (node (node (lf 1155211) (lf 819740899725983772) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 738665108095631368) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 7674611231267590848538) (lf 1728659) (lf 1728659)) (lf 3440955)) (node (node (lf 1812111379) (lf 126450682888232) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 8560289124092278980616) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 61029942616103) (lf 8560036937906308562980) (lf 61029942616103) (lf 61029942616103)) (lf 3457393)) (node (node (lf 103914386186389) (lf 6443139124) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620096901296) (lf 7453340366678639755276) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449944113) (lf 1044936280431722544) (lf 7449944113) (lf 7449944113)) (lf 6442778635))) (node (node (node (lf 1597587) (lf 112159514853452) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 111058526748704) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 7453178242589612261398) (lf 130306155323533) (lf 130306155323533)) (lf 3490073)) (node (node (lf 112711552966797) (lf 85768618541084) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8191093033839028895752) (lf 16040452263) (lf 16040452263)) (node (lf 122059885166742) (lf 8191291202118238208026) (lf 122059885166742) (lf 122059885166742)) (lf 3227975)) (node (node (lf 46732801187861) (lf 981879282806980652) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221098) (lf 8559955859918876213260) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1071984270166999206) (lf 1044936279626416164) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359103)) (node (node (lf 2080595991) (lf 864791190456238134) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 828744804740546580) (lf 55530505183301) (lf 55530505183301)) (node (lf 811059) (lf 936856486981271620) (lf 811059) (lf 811059)) (lf 94564442800139))) (node (node (node (lf 10000375941) (lf 119856096346202) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 7453115184498247565320) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 882806692101259286) (lf 6375989319) (lf 6375989319)) (lf 3227941)) (node (node (lf 1433745) (lf 100059182432296) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 7453250292487068925960) (lf 105564995960976) (lf 105564995960976)) (node (lf 999919527894007962) (lf 1044931877552914464) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375445)) (node (node (lf 153933775552532) (lf 94564443127852) (lf 153933775552532) (lf 153933775552532)) (node (lf 4228341815) (lf 765688905285763084) (lf 4228341815) (lf 4228341815)) (node (lf 15906660523) (lf 855785095410728998) (lf 15906660523) (lf 15906660523)) (lf 837755301926486044)) (node (node (lf 53328528777233) (lf 864793389747929146) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106405347334) (lf 882786895388737556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908921) (lf 8560172060188781084734) (lf 1908921) (lf 1908921)) (lf 119852807651339))) (node (node (node (lf 2751537157) (lf 85768349745180) (lf 2751537157) (lf 2751537157)) (node (lf 11068532859376786243596) (lf 6124994647185017716744) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 8191264178321450680342) (lf 53331750395977) (lf 53331750395977)) (lf 3457325)) (node (node (lf 5435957261) (lf 102259413696552) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 7674701293364533772296) (lf 1499191) (lf 1499191)) (node (lf 1585320401457250336) (lf 1044942872669356064) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 918839882200645684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 8781397853597086302220) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693613) (lf 7453277332776530870314) (lf 7315693613) (lf 7315693613)) (lf 94567328481320)) (node (node (lf 15235080355) (lf 105559559405632) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 6494019607249497178132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3187075) (lf 8191264204709729747014) (lf 3187075) (lf 3187075)) (lf 918836583665713163)))) (node (node (node (node (lf 1138821) (lf 112155286896651) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 6711672916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 8560172037099036901396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3162383)) (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 891787497707929608) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685304852) (lf 882806692369694746) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3211583)) (node (node (lf 12013707411) (lf 119852807913512) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 666609712812425228) (lf 12886417590) (lf 12886417590)) (node (lf 108203214782563847118798886) (lf 7453250307880231714852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 121506572181645) (lf 119853479051316) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 8560181039900245147660) (lf 5033746499) (lf 5033746499)) (node (lf 7315529777) (lf 8560145030894435418160) (lf 7315529777) (lf 7315529777)) (lf 126453166161960))) (node (node (node (lf 872488965) (lf 112159514951756) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 114361558278224) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707800064226900869260) (lf 936831191234117654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3277083)) (node (node (lf 7527046286980976582794) (lf 85768618639388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 828753600028393480) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558297154224275530) (lf 792723697592205344) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408201)) (node (node (lf 10000416900) (lf 819749695819005996) (lf 10000416900) (lf 10000416900)) (node (lf 855786745484361882) (lf 6272568601973985820684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 7674701308757696561188) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 6375596055) (lf 918834385984782390) (lf 6375596055) (lf 6375596055)) (node (lf 112163408068740) (lf 693635708623208468) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859763) (lf 909835988728627270) (lf 1859763) (lf 1859763)) (lf 1035922481624170540))) (node (node (node (lf 13221666949) (lf 6711672839) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 666607513789169672) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 999900282413105174) (lf 14027448519) (lf 14027448519)) (lf 3260711)) (node (node (lf 1695883) (lf 5637570600) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 7453277314084833198088) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 111063023042592) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 94564711661612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 936825693675978764) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040681643) (lf 936849888703545382) (lf 16040681643) (lf 16040681643)) (lf 85771235688476)) (node (node (lf 87046201075363972919820304) (lf 102261292859450) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 999880487445200916) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 7674755366246876266558) (lf 2105565) (lf 2105565)) (lf 126453166161972))) (node (node (node (lf 79791760605864921497911300) (lf 774704903452196892) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 7453160220494521352200) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 738675003700281370) (lf 53331750363153) (lf 53331750363153)) (lf 3211569)) (node (node (lf 3288604689) (lf 102261292744744) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 7674728314962298044424) (lf 105015777091763) (lf 105015777091763)) (node (lf 1892579) (lf 936859778536783904) (lf 1892579) (lf 1892579)) (lf 3539297)) (node (node (lf 1286173) (lf 105559827677236) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 7674611223571009454092) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906480301) (lf 999900283755282474) (lf 15906480301) (lf 15906480301)) (lf 102263909990440)) (node (node (lf 29140078370853) (lf 8486484164185122619456) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 7453277320681902964756) (lf 120410416455883) (lf 120410416455883)) (node (lf 3318163) (lf 8560226109981379395658) (lf 3318163) (lf 3318163)) (lf 102263910301754)))) (node (node (node (node (lf 1138823) (lf 119852807815179) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 1035947767908565082) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 8191264177221939052564) (lf 130306155323595) (lf 130306155323595)) (lf 3293455)) (node (node (lf 81000833945388945089052676) (lf 864776897073512476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 6125057697579801018376) (lf 11879702699) (lf 11879702699)) (node (lf 1728711) (lf 7453340374375221149722) (lf 1728711) (lf 1728711)) (lf 3408193)) (node (node (lf 14161207443) (lf 119853479051304) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 6493920523659648335884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407277777095) (lf 7453277329477995986980) (lf 131407277777095) (lf 131407277777095)) (lf 3219847)) (node (node (lf 990895282651873420) (lf 837769591081353270) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161584323) (lf 8560199054298754662412) (lf 14161584323) (lf 14161584323)) (node (lf 1657385143260282928) (lf 882809992917844030) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 837764098019508268))) (node (node (node (lf 1409392645) (lf 1035940073810214988) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 5682227753418909384712) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 828752501456273430) (lf 1695823) (lf 1695823)) (lf 3391773)) (node (node (lf 385035) (lf 837764092583575592) (lf 385035) (lf 385035)) (node (lf 4362477585) (lf 7674593206973476683784) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287405265141786) (lf 792724797103849504) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342667)) (node (node (lf 10256632915856606773254) (lf 8043645201829859950636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 693631310576697356) (lf 12953559213) (lf 12953559213)) (node (lf 7047274537) (lf 8560226089090658467876) (lf 7047274537) (lf 7047274537)) (lf 85771235426332)) (node (node (lf 14966579355) (lf 100062269702198) (lf 14966579355) (lf 14966579355)) (node (lf 13691822212) (lf 7010456383720266088468) (lf 13691822212) (lf 13691822212)) (node (lf 958549) (lf 1071965575314260038) (lf 958549) (lf 958549)) (lf 102263909990452))) (node (node (node (lf 319495) (lf 126453166162020) (lf 319495) (lf 319495)) (node (lf 59926403964941) (lf 828743704423596040) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 7453340372176197894166) (lf 14966972619) (lf 14966972619)) (lf 3457321)) (node (node (lf 1433759) (lf 126450682724392) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 891813890416492552) (lf 12282388627) (lf 12282388627)) (node (lf 6376087631) (lf 130854232637472) (lf 6376087631) (lf 6376087631)) (lf 3440987)) (node (node (lf 87421711769747) (lf 100062001020980) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084410014100092207262) (lf 7010501415318493364236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130857723052202) (lf 7453340380972290916390) (lf 130857723052202) (lf 130857723052202)) (lf 981870486713761803)) (node (node (lf 2886000675) (lf 981886980059775034) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 828752501322055700) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810621) (lf 7674737355146901635140) (lf 1810621) (lf 1810621)) (lf 100064886947894))) (node (node (node (lf 9195012228) (lf 837755296490618908) (lf 9195012228) (lf 9195012228)) (node (lf 8707709976289488486564) (lf 6051225685288554807304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791199888) (lf 909811792090497050) (lf 114912791199888) (lf 114912791199888)) (lf 3424565)) (node (node (lf 11879456909) (lf 105559559241768) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 7674737322161552801800) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859747) (lf 999913472794427424) (lf 1859747) (lf 1859747)) (lf 3457381)) (node (node (lf 18143888187405) (lf 119852807815220) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 7010555458514021908492) (lf 141300197744817) (lf 141300197744817)) (node (lf 909391) (lf 8191264189316566958122) (lf 909391) (lf 909391)) (lf 4832165899)) (node (node (lf 88253503491431971867082756) (lf 112156629106760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 882806691967041556) (lf 14698520779) (lf 14698520779)) (lf 3482023) (lf 1035930178205564986))))))
set_option maxRecDepth 524288 in
private def p24602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4446e5c2470c4b3a74332446d8532017c0d8808907860c6c0ef82470cca1c6431286551cf208bc53b8111027d0f0e6248f3f159d0eae6af8d93193e35e45768c5f171e017c146808903be08bc07981af022200dc12d82431d7e199433186690a161c6438f86eb0be6182430c8615002601dc06380a107560f0c2368dcb1ba238746eb4e5d99162a246498b49191a017c14c822f010e096c72e4f4382ba3d0631b82469e7f052c6644f3d89ce3bbe24584cc8c6f3bbc31b46bf81120a641788c4b14ee312459e822f01e60c6c0ef803704b6091c33186690e3e1bac33b8615058202740e58c34871b362c1178ae0870b0e342ec83848d371a6c35f4f3b8e32193c32a82010a720852798c091037e3cc230ec0c70c3a1c1c37484e09d173a2c1234e258096389279cc61d018d3cde02380631d0d3cd60bb81569e67041c22b80e49e63041c22c80e4810701340414f2f854a0b3a796c0ff03453cae35586049e53095c1604f27872e0fd210cc219018d3c961498e789e471ab435dc71f0d753c86049829f01c93c7e02d80c70c2e1c743028077000a083278ec0670542039278dc3e508f13c6606880e305953c5e01b80a09e2b03441674f118882016c1cb8f109e27016c788c3df0795186e063861b1d8e01da310c621018d3c3e12b82ca9e1b033406f82ca8beb016c2fa46598c2e031a106c20d042918a610986590dd618a409f4f0b86922382784c05502613a8618d835084333a8410c46998e0e1a62783c0cd01be0b3a31acea50c693c1637586689e07038c24141e583ca0a0a780c1131cf51ad634d86b49dff0dec16746518ca2031a77ec27303ca080a77dc619018d3a3618d80c71d1a055a77cc0ff058d090618d82409ce3019c7384ef785460d9277ac08b04813bce15b83769de30d241b7468d8e4a1a32777c7070ccd3bb602a82089d7b018c75e4eeb813a3ba633486eb0c293b9e15082ce9dcb023c07f82771d813b8e150821e9d531a0432fc7110cbd39de73b81d681b3033406c8ea89ce30a847384ee1805a00641044edf8e661b7639286dc9dbb0af41b7461f8c3e031a368c7250da13b6e2e082d705d13af60818ea89c6b137c74f46618cc238d41604e5d83be3af473c468b86de39743454ed985ae0b9a76bc2d9069e0c8276ac45b01c93b4e23384e69da30bfc1b445f981fa17e273ac0cd01a639d2762c5c11d8939ee03281c11cf53b1616b8ec49d9f090c745c0c71d16198a766c04b1c753b2e0ef851304353b2638c86549d8f1c643044e9f80ba3a7a762c2e71ca60c82705c7310d151c5607083688c1f1c7c30745b38b66174c70587148e5f39ac2f446038c061cbc2f44ec39c061be2760c05101613afe045805f03be3acc75ec2431d77194c75cc71f0cc53a8675086549d6f017c7594e9b834e05ec063809f0ca3185c38e860c8bf3023c02380b08bef1ad406385f90c4117be32886590bde17dc30286b31d351abe30d80c68beb031c30b861b0bde17d430286af1d373a6c03b4eb58e321aba759c1df04293ac61cb83d09d5f012c7114ead813a0b043078eab8e3e19da754c04900f13a9e04a845501c93a8e75180c69d4b1c643124ea38c4a3a8638c861a9d3f031c30d8e9d8bea189409f4e9b800e0f2a74cc7070c6d3a0e74186509d2f0ab41874e958e3a1942749c71f0c651aae38e86aa9d23031c30d85f50d5e0f22747c0c71d1b18cc745c71f0c3139de0638e770c9105c604881709d130da4151838e9d0f03f403c4e8582260512741c71d0c093a060bd87429cff17dc32c4e7d808e01e273dc2ff0289083632c80c70bee187a102c205003608320bac09102e939e60ef821282eb046c0ba46758582031c33a8e778e3a185a73ac04f016139ce06783689ce3078c10f47378e6e1c3e2ce85ff8bfe1c3a737c01d0062080a03dc04d00f539b62f38e6b8e5e180c390c7210ba539a608182ca86c702440ba436186c6037c1b04e6781c20d92729ce530d1507be0f681ef0b75390e1a08e429ccb07342764e6382aa061233ec7250cf93986159836e8c031bcc30086a506e1397e0f480329cbb180c34e4e5b8b8a17a272cc1d506e11a1e39886869caf13ac33fc6d10e4a1bba2fec67f06e217f43504e558e5e394e398867a9c7b0ba4715c5d31c5619fa2fdc3710d3e17ec3918e3c8e2f1c5c2d94e518c821b4e38d86d28c5f18043174e4f80aa081a726c6e30dea1a4a725c6cf0db71cc436d4e498bfa1a2417a4e478c82391638d867e9c871354053819e9c830aa412a44858ae613441ff843288f711ec06884849c7f17141a582f29c7b15a42e944a9895a12a40924e3b80c601fa70fc3a31c3d38e608981309c6f04c401682089c6b1c7433a4e3386760cd2718c6b10c4f1c1c3134e2f87aa146c2dd4e2d81ae03740194e2b8e361c9a0f4c1e703d216ea714c46701c9389e22c84829c4b018c081807c9c47018c03e4e21854a162270fc09508ba101a70bc095073a385a70ec4571c3701a41cd83d49c33018c22b83d480f7018c082807a9c2f106c22a84069c2b174c1b787230e4a1a7a709c4d506861782708c4d50bc1383e25b8e0d8ba61b6c705c7310e4138260f582548df71c9437d426784ce381e2e9866f0e221ca225fc4df097e11342f24e058232048c0ce4e038e621cba700c12302dd37fe16c8347063d37f60f582a7044d) (q (ReplayFast.packedGroup 6 0x23c05840b7811e02da314c0911c0105be048816e82db02440b64173812205ca30cc1051d5d18260338dfc871b10bc2f040c785623b5203cc38d00f2357c6c98c9f1af20a3404481df19c203dc0638b8f04b605ec12186690dd6185404e8035006e38ec57640c79b26338464f81a71af202247438aed029a031c607446b8cc2090a063c11301ee01940a281c31bb2031c12b82590c1234d2063c1df051a017c12186630e3e186406380d9889e129c6e84079871a01e406c846b19262b5c6a48d6f170202240d882990636077c07482470cd21bac31c8ccd02f619bc7758bf704ae09743048d1e88d70a3c2358c8b15122d246468c7f045e021c12d81df0486372c760446b851e0224314846b159e2dd466480f3045e00dc1b6817b029a3ab45f9825704c2345c304c055094207a4105446b80be06c4044828f00ca0c6c0ef8f41048e051433286630cd2033407081c30e321c7c37586090c3218545f180f3018e11ac6cc8d9a88d708bc079805f0112366c01b825b02f601dc78b840908d638e623f8cf69b372e7422784a717292f8e1478a9917c6293a6ccc25b1dd518a6044828f1a8a2af46618b6b063603cc0bd803704b618a230bc25704050f1622780c7041a185c30c871d0e3e18142f88077078a004a33bc0651d09036603c838d01b2324c56b8d491ade02240d8831b00b60a640ef82470cc619a438f86eb0c3218e466680f1018e19bc5fb811300ca05140e18d9b089e129c6cc466f8112043c0bc815681b301e41c680d9159e33240a6863317e5195627e803288db1c4433740d980f20e3423680d9151231fc0a68bc10c67044c160c04f026d03660ef805f01160a3c03281b10636091c33286630cd21c6438f86eb0caa186433b86390c6603640898145038638e4079822f018e3acc160836d19f2113c2538cf08583142c07080df03620a3c160858304ae39d42c481771bf2137c0ad4e39838606c41478a99160a03dc063844f094e2bf2319c28f0116077c18d82470cc61c7c30c86650e32195430485f30362017c0878eab02f22a64079822f0072031c759801300ee10fc2858391078a0f5467840d9851e022c0ef831b048e198c38f86190cca1c6432a81b100be01945338bd301e608bc1b680c71d6610fc285857d1846162406780df01b20512236c08b051e019455e8c8b198603cc0d8831b029a2fac0898145019a070c6b28e390e3e18cc331824708da003c79a4e3980b618640638d63889e129c6b140d98216006418d808b051e023c1238eab0cc605dc38f80b10cee3ca203cc38d00ca01e46498d491ade02240d8831b0532077c12386690dd618e47438b811c7233340bd8eab021e03645fb4e398112042c089815702fa2fda03cc38d051e3a7403c8c8d0112332407b836d1d0e2dd40bd819b9c7238ea0ccc19b0bbe066271cc0350096345c11482611d59036606c814480ff017c79d866480f30a3c032808b03be3a1c03c8b4918fe096c12186630e3e19dc7608229190e012c03f4be381da096c0bd8eea80f30a3c0ef8f4100ca38e41148145019a036403c8ea100963aac0878be29e83042c0898eab1d433a840bd817916513a865aa817d17a538e6147808b03be0c6c12386630e3e186433287190caa06c402f8065042a142c71c825b04b22d545b080f70096031c2bd8079087e3a845d04e39851e022c18d82470cc61c7c33b8ec116aa03b4775817d1c7201245e94eeb81160c6c12386690dd61854755800301393b061478ec09c7305dc5aa817d1c722f4a760c0f706da0b02755c08b03620c6c7a081569d3b0a3c6a28c8b011606c418d8cc301ee3a1c5b5825b02f6091433486eb0c2a18e47604e87808e01947434dcb9d56198a314ceeb04890e361c686291abe364c64f8d79051a02240ef8ce101ee3cdc5c7825b02f6090c33486eb0c2a027435fc0351c7518a63148c931a9235bc625808903620c6c088805f0532077c1788dca8c530a3c79b86bf1d3a323462481b102220bc43148ecd1a2d18a602f81db045218a274ec28f0116077c74e8c2f167a06c418d80ed04b6091c33486eb0c2a18e461a817b1d83027400181569d3b077c045805f051e06d41788e9d169231fc076825b0486199433187190e3e195430c81470436031c5e0850b087e160c0248cad1c463a8606785889d3b0bc40da81df01160a3c18d82470cc61c7c34b8ea106d60db473cc31719ad1afe1478d45191631145b5808b03620c6c088825b048a19a437586390d7e055a1c6c38d15da397662f814b19c118960448f42871b0e3455e83ab188911b6045808f048e09140ee82571d8234221d5c14b19850e361d5805f05320e341788c2f189629dc6248089036208bc079831b03be091c33286630cd21c6438f86eb0caa186431c8215018e142c21f846d09621894637857f18e6162406f84e68c4b03cc26f80c688db02240ae815b0216043c0bb8bb10787013c098438d871a2a24617814b18fd0e3614c805f011206c41e1831b03be091c33286630e321c7c32a86971cf23a841c6836b062d0eae1d5846d0c4a35246a28abd19162dac147808b063603cc01b825b048a19a43758615013a1afe0bd8cc28c4b0bc435f8c2e88db0eac72e83ab011206c42368d491a8a2af46228b6b051e0c6c02d811104b61894122446d8362022402f829908da35bc625831b03be) (ReplayFast.packedGroup 6 0x11ae73e8039045208bc54c8ecd19750f1630f8f050572090a01cce7d03be0a2c0458079068a39e40798039145e2d5412d824308d63c1430a85fb0e21091618c83648073335c01c810119ee16641e2407f9cfe3a1a01cc07901160a2c73e81df1cf203cc01c8bd31e0230d40d78cfb01c2071467c804f01e601fc0ca81971c7202d41228cf71e1310bc756c5cd0bc1091607981df00be0a2c04584450c3e1abc7828ec70486096465d85cd0bc20914674803d07ca01da71cc1df00be0a2c0458257015e090c75c8efb088a38e267dcf01186a04440d78cfb05de189c6cc4cfb9e0230d404780f300fe05dc67d825704b2081465d4cfb822206bc0ef805f0516022c383824308d6199c75c836b1d323bec0ab8ead0632036c1af407f809e077c14580b11dd2095c65d8243007601fc1e2c5cf19f500e602f810f0072052461a84a7094a33c467c81b307893bae1c98cf08c6f055c31b82469dd3014409d4e759cea1782758c4651c3539e673e81df0516022c7588b5504b603b473c4e359c6a1992771c2b101ca10fc233861f03662c1276cc39307953b2e21780b49d7f15d413f4e79848611ac332836b1d92084c1778e789d67070433b428188ca039213ec2810bba09f2758cf3715313ab621f857d01ca0ac467e4eab8ace1ae274ec2b106c93a6e2b985e09d0f113c30f438d871a31b2742c2b101c939f603c8cc31cfa03dc1458f3716d6096c0bd8a331d9a342273ecabd1aaa05345f58f010296311273ac37d06c1364e2ba8282946701040ee85b3813a3ba412144db85fe0c5a1d0c5690b650e7e2e9827b8d4e0dc212fc3a1073e16ea122c05104f610c405a419b85620d9a03cc07905de091402f84db0336364c6498d6f14662e0414a831b036202240ef82470cca199c75c8ec91d32086c2e18ccd02f603ac0ad8e011df6137c12f85831cdf39ac2f24e4184ae08126fec0491c4515fe0be83aa8337136c122857f033635e268bc7290cdf1bcc275419b96ea33241b68c8d02f619bc68b819b159e052c0a68c4917e6044c5f1c055026d066e5ba8cc906da32340bd80ed01120a340cd466f851a08a4076804104c237f22bfc245051a136c02f807905de022c0ef866f0cca3c147648213043608a4117850b17c6327c63f8b49190e2a2407581ab0c3e15fc21f8cad0b12033c7574be3848a01e417781df051a136c33786651d92084c11782290cce1a647208be315d939067208e6f1d9a34d2737c0ed04b6366c700836d02ee3a8438e8cba9c832d545c7836d1b3519be121866f04b62d2232bc6c50e51189e32b8627027d38de0898f089c6b3b246cc466f848e090c18d825b171d136e122807905de3cdc26d8d93192635bc56b82950636077c12386650cce3b2474c82130456347c0288ccd0cde2fdc0a586971895136e79b84db159e33240a68bf3029618cc6244c5f894e35ea26dc2451e6e01e426d8aed19c2052c0a68c5f0c66303a34bc113026d136e0ef828d05de136c1178a9915120db418d8d9b048e3ae434b44db83be022c146805f05de366432986571cfe3ae4325824704860c6c12c8a8918fe321c079814d06da052c0d58bc1185e187c71a817703ae136c2528caa9c6b044c02881308757043c396424580f20bbc6458d5f1a8a352418d829507562dac12d82450cce1a646cd836d198538be088813e8757322c6af81b11a8a0a5418d8d4900f20bbc0478f37157a0eac622806519860db41a8814d0d2e2fac75c804f0226091c12281d903ba095c0198e6f1a1138260dc8e3488d70a2c2354e01852a3baa6fec0871d59083602f820c8433017c10c4dcb81d63a6a398c0691c5d17be03085ee8e5b0a54755424181160902395c0f51e351c960468f268e470184765471f88963ac238ec0551c6d01f6034807c8e37040c73e471980d23cca38bc4431e251c460438f168e0f0a4c75f407780b601da0abc08902ad084e02f82128143021c05042438116090a0acc08902b10576044815c879b01841e643cb80c20f2a04ec08701390fc604683f0879301841e443d180c20f421e7c061079d056e044815a842f017c10b421b80be086a10ac05f042904fe02e813e87df02341f743f3811a0fca04fc087013d028e04380a285d7170417542e98b820ba2176c5c105d9126e2df849a893316fc24c44978b7e125a173c5c105cd091e045824687eb02341fa44958b7e1252122c08b048914262de85088a0b16f428245078b7a141a382c71b0e2d1bf638d87048d131c6c344462d8e3618b237ac71b0df91ae639287228cd71c94335463f8e4a18fa009c7190025193e38c864e8cb31c7432c46a98e3a1ae2353c6a90d4d1a5635486948d0b1aa434246738d5219ca323c6a90c8d18c635486308de71bd437946e38dea1b8a36bc6f50dad1b1637a86c48c8b1bd432246c38e221b0a37fc7110dfd1c0e39887028dd31c1c374464b8e0e192a2f8c71f0be1193638f864c8ba71cb42e947298e56174a391c7230ba51c9e39485d28be71c9c2e940138be6004a2f8c5f10025366e18d81b1052a0d426ccc05f1e4919be0d3866e8dd7019c77146698b823b62331c0931c81101e04a8406816b023c05a421f80ce087a113c067044d088e03382228443019c110422580ce089212ac09304a919860498e0887ab01a41ea414580ca0512040c063010102ce04780b28163))) (q (ReplayFast.packedGroup 6 0x1c1e0278055149e1c1c5554afd834e077c02f8e8b088a110c5828afd19f6299e0ef82930636091c333869902220bc439681cb1b350eae54c81a714ce3ca40a38ee90755342601a8cc382060202383c17b0e0d311679b819897d704441788e090c492d8601a8c8b1da22af402d8cc301e205340a58d5517d6311478084a51abe35946b18cc3034e3a2c00781dd1d1a34240bb8ee516c13d2e35a83c89d1b022c14a8e8c9da300d475e8ed09d17022c14a831b1d153b4601a8e251a1207740818c8b17d6043c661814702f23554622872d1da2357a741ce8304293d2666b8f4785463d161bd8f249e87115c1ea4f3f951200e45a480eb18fd3b2e13c8eca9e773cec07580f917353cee5aa80ef19ed3cd65c480eb19ad3cce799810f0e5a2e3c0758ce09e672f4c0758b2887572bb41d58a669c6b38d41234f2994ce05e454c4f278546070417f83669e4b041c1674f1b86320da278bcf050486095c1644f13888a196271bc065038203921c0c3810bc12d867508b61167a05ec61a4b6182ee38dc5b0817b19753c262b985609dd329dc5708f011d0a299c18c810f0c6d3b8e71c82c69da339ec743c0191c453a160e082a306f60bfc1af4e7d9e1e090a73bc1a7035e30d2638c36506ce0cf46384e3984ae090a714c0e503862c142298d6f8e222c226a4c1b1034e3382666c36718e30b6c19a4b9f86f60a8c167435786ae0392519c1c500fd1c462c485b389ee15822bec393079100e6031871a806b00e401a8d8a818f070403280c6806b00e401a8d7288d7097c1dd43c588ce39e2051c3050b7501fe1588e2880f313dc29840358072326c1e281df051a01e412d803908d605ec388857d006a38ec57040798072326c01c8b8908d6069c07b808b078a0a3402f803900f23cdc570822f029a052c6018c530382044c0a284a505de129c6e18d9900fe36da01cc039014635246498d6f17020a4c0ef8ccd02f603ac3838d1f146616cc56b4a33970235241498c93199a05ec07587071d9a347a383c25d146516ce720857d806e03a42d940a3807201e41e2828d0afa028c6468b4903be1c1c5e08f01185e2e7c0a58a88973f0a346468b4903be1c1c5fb8bc08e0f03dc0bf803f0e0d028e0518b9f029a052c5f98f011891312e16b831e973f0a340ef8b9f006e1c425cfc14d16523c040a58b3c8147028c5678b9f18e231225cfc14717ee2fca35fc411013d028e6258035014638ec5cf40a3989600d40ef80f7051a051c35f8a4f14ce096c0bd804304862bd47828615026e028c0178409076d312e0ef828d0e22293c6258b3d18e339ec631c0191c75312e14681df0e22051c5948bf7809238ea5cfca4f14ee00fc7808a668e3b2e542888b9e8e2303dc0bd870784b616ca2becc7f08d633221e2cc8b1cfa351201cc0791e6e00e456b83c5199910be0188208885b0b9c33e869f06dd0f160a6814b17ee3c0462540399e6e01e401c8acf078a2fcc7808f3f18910f160a68cc880733cdc2be8039045e08c42e78b06871b04040cb842d016500e679b8079007238e41e2803901ee15f403c842f0e223c040a58c711e02013c08084690e0e095c05880b5032a065c2e6838c8e0f077c14582430e0e199428585110a7a3b1c63480771c3a00f46314711834e03dc08081df0516022c047814d02962ec403281c1094a129c60f8c19089e083428980c718450f162be81df1e6e01e41e280cf019a1c44114822f15562a2454c8e7714ce1c74052820486fb0df42f04e77834e0a2c0bc810f0c6e0c640a38ed114ed1c4679b807900721c4471c4e759c161c82388c3c5007215f403c842f0e223c040a58c6d0b3231c62e78c708e23069c073805f0516022c388814d02962ec42538c1908860f7c610c6590c42181435a8c208e23053460e43c58afa077c02f828b01163cdc04780790e2208bc5448b0308d6069c07d8e7707891c4679b807900721c4471cca89029a2f04780814b185d1c4601c857d00f210bc2e78710984301dc00383c88e231c447808c21029631c2610cf010296166463647118e2205346104711834e03dc0ef828b0116023c0a6814b1762019438884a7041a144460c4039807231fa2fdc65b0d6a0f322bece7d191510be2358e7d00f217ec21780cf019a03f40808b031e0229dc088804f01ee069c0ef805f0516022c71c861f1cfe084c177857c9c7311142218b0509462bf22bec36906ce0c6419c83350c6e0b8c0bb8130885f01e473e846b0bf638e402780f7034e077c02f828b011639d4581857d0c3e39fc78282130486091c1778257063202c405a8195032e10ba2bece751606013c7428aab1dd206540cb857d04ae3c2405a457d887e15f2742c43f04b215f6383850b0afa2c2473cc2b10b1139d604781df00be0a2c0458e770c3e3c14121825704b20814555442f885e39d273bc43f088a110c2238b0515fa2c240e280691d0938e60278e2299f712b453b4711887e30742228447183e308c0e28e848bf703dc0d381df00be0a2c04585fb019e033407e810114ce2c0c0bc810f0c6e0c640a38a7705fe0d7c25384a506d62bf4582844f09d239da2fdc1df051617ec121824704ae096418c8f3714ce2aac0a3805114ee02c405a82ff09aa06741a083608bf7023c07b81a700be0a2c0458eb91e0a3bec79b8a67028e29dc03281c1094a3b8c58284531611) (q (ReplayFast.packedGroup 6 0x17c3198b75006e05ec01c8d7d020e129c6bd844f1b961964204860d013a095c036c2cb01c611fa01cc4a51afe111430d83df18bd004e01a8b61016e039c01c807301e203d403680e919ee2d5466b8c7f0526077c02f8013009e3b2c1c680b1186a3c040898ce10636091c3328ec9078636640ca82ef0bc205141c1857e816302c47a38ce081630a4c0ef831b05e238d2009cc7f17622f4c0098ce11cf63a1400c811d1c660cd419e80b08027043c045831b0e5a091c0bb81290cca3b943278013197607fc12b80b100a6129c7758ce8807302dc01a8f3f016e2d8401a803901b2056c57080b701ce37f20adc0e70526077c75e8a9901d6074c527804f1d96056c53b8f0102262bb418d82470cce1a646cd82ef028a037c07081c3160a178c6b7415b9d7a299c7a38aec81b30a4c0ef83ab01b2039c71180471e69036603180e70e363a845cf8f32807302dc01a8f3b01b200e407c8b0281b32a6401c8f3a816f2d8414981df00be022c01a8707016e31fc0a6814b19362f046178f01094a327c65581ab02b632a406c80df094e329c227861481b31294655829303be017c04584a7194e113c30f8e7f1e0a38e406c415b993605345e0814b185e3c0464f81ab094a32ac14981df00be022c222861f1cfe3c1412182570bc632b415280d9019a0b2a06cc113028a0bbc2508d990456160c64340b78e0e2d8414981df00be022c01a80b702b6041c06c82a3063a071c7808dc319ae129c0d68db7089e28e218ec4a5038f0a8c7a4814b1e8a314a06cc03516c21c1c0ad80b70526077c02f808b1a9212cc18e80df038e136c6ec80d90c2b187c782824304ae145608382ca89b7056c05b831d038e35240ef805f1d16129c26d851508a6113c6f845159bde11446fc44db820e038406f87110aea0b2a18ecd490526077c02f808b09b6044c0a282ef063a1454745861f1cfe3c142508d99048608ac12b8d350b0707a47274515887e145406c8dd88a2b0a4c0ef831b048e19943338ec90d32086c6cd850b0b050c766a481070526077c02f8ce119f23a2c6af84530639136e6a481070526077c02f8e5d06363a2c123843f1e0a185426d814b18de114c2278c7318d20a9438c808f08fe2cf4204803702f6027a26dc31b0526077c0458c3517d633e2259c03516c21c1c0ad83a1820e389a1ccc4ff0ca90c767978cfc82b70a4c0ef805f0116056c151831d019a06940e081c50742052c6298afd07310e86151808b183a335c1ccc61f06f6342218ec15b016e0a4c0ef805f011612cc26d81131e0205146e18cd71b8228d418284a1035a111427484a70b76187c35786591b6e13cc7828eb50d8e0f7c1e785150792091c23c8399063a0e8226dc2a30526077c02f808b1cee18940a58c5315fa136a312c2a30526077c02f808b183a335c26dc61f06f63c5a259c4a502b60a8c14981df00be022c73b84db0c3e3c1412182570c4a052c2598c528c4b077c149808b00be187c782824304ae0a8c66b84b386f60b220adc0b70526077c02f808b1a9212cc06f80cd02b6070c3128dd71bb2111451cc61f1e0a39f2312c1df00be3a2c2538625088a113c6f646259bea110c6f7415b816e12cc6a481df00be39740e38e8b02b61892391c5250b7518960ef82930636091c3328ea519f630d2259cd490526077c02f808b05661894089814505de12945848dd719c228e46ec844509d2368c30f86591e720bec25084a71cfe3c1436386e90b76374410d824709c213cc1ef87230a2a144418e84b30e0a11e438685690b392c2614981df00be0c6c7458247087e19943338ec90d32086c6cd850b183a160e0e58e210b0518966a4829303be017c0458e5d06363a2c5848afd0222052c17886251c1233e2584c1df1cba352402f8e8b09b7136c0adc14b18da110c0ad44db99ee110c2518cf082b7128c63440b78526077c02f8bb11aca02dc0ad8f2703be017c26d857f81be3c9226dcd49181e3a2c21f81071762019426d814d0afe2d54252808f19f2039422982a519f9136e5d884a5094e30620adc05f03be0a4c05b8d651762136c5d88d49181e3a2c0ad81c31612053460eccf7088a33e20adc43f176201940ad814d0afe33dc5aa8447011e03fc67e82a501c9056e5d884a5161102de6b28bb106f635246078d6306363a2c6af824701be070c3338e99183a10fc0838d49183e308c26f815b0e2215d42b98177016e3a826b2cc03029a335a6b1cbb11a92303c18d8e8b1abe070c5848c1d821e053431284df19f12c265848c1c981f303c0a68ce09abf0dac032831b1d16091c21f86670d32366c1778145004e00640858f410e5a03fc0bb80e5058602c25d8cd5f186a05345d84d5f8292052c5e945838526077c02f831b03623a2c12386650cce3b2474c821b02b6137c2c18df89a133c147714cfb82220bc409f4c19981e307c60c81b1089e3a2a611cc0f1846307c0d884531d152c262228c1e95fb31b42228c6e8e0f2d8414981df006a34245448a9907562b845448afd020e1c1c5cf8aec8e0f2bf408382930e0e069c0ef805f06363a2c533824714ee19940898ec9161233ec527817b1e1e380267dc1df0526044c5848065087e041c0478ecb1c512c2606f82a5028a2c24177858304352bf65708b0315fa2bb41518293034e077c1bd8f0114ee04445cf80cd01fe293c0bd82450c6d) (ReplayFast.packedGroup 6 0x5c63781331af20554427884310420734095848308ea2f52009cc6f05ea357c0158027002e3804009884f0ec2210c09988210776214c0e6812b07622f3a009cdf5012a02440498013004e005c25a81331af21d1c3a14e01868217b417a80d501a603241b482cb070d37e604a809109a6132a6f7c4d51bdd37d606a8df18052087a6f7c0d701920254047802b002e0eec241843498df17b417a80d501a6358c2ef8c6e9a1331fc2764c7788de0eb46d74c6f86d20e22615ce030bcd1da62b78768977f135421c4bbb8ae21efa5dcc5890ac52e9e5e58bbd02f62c825bfc08f0126342413e4a618dfe1a02529c2d502520ba241dc2d505d11d1e3a38257002e00a4048820b0ed207f45dc8c77028e30aa3f3cc6f0ba51f8e12e825916fd1f7e71586688fb31c442af47d396be096c68d47bb8f7607dc0fe87928f771eec3ba47cd81262eec3e6817b02fa2f1a3e6cbbb011e024c58e8179169d1efe2b7883a85eb370c17a47bb83f21f4a3c2c5450a0d1d2e09682e90c5f37445e942f5804e005c098874f05ea1f643a587bb0fbe0b5c17486830c5e1b5c24b80d50052087c04a8091090e12243f184b30f0a1f9a3a7c74f025604a43e6474f8e8e04b43ae42f585ea009c00b813101aa00a410f8d5f0eba1e2406480171c462eb40e6884685eb009c00b813101aa00a410f80c91c46357c069809301221efc3a787470e7e0b64174867b0d061a1c36b8bad05ea296c52982f106d2298217ac2d902962e9c17a85a9092d2eb65e28a5717520bc41178bcd06f62f223dfcbbf0f7e1ddc16a82e90d0618bc5d64bd38912125a5d6c7f7039a054403a87ec974f2eb418d8ba6977f009c00b813101aa034c1b4834f177d1e1604a808f039a054424d8bc5162e2f4c2e7840f17b208cc3c24ded892e37661748dd18d0a1b626e1c08f004e005c04881370331366e167827c9b0314642dd4d7f8e4e17fc2cd470f8e1e1c9a6bec7270dfe14125ddc08f012602445a08c7902fe2eea684c017005208225dfc08f01222d4e5df8d09179a05f45a94c7d9c921cd25dfcbbf18f935ee2b487289af3023c0488c7b168605fc5de4d6f85ae38f26b2c4d90971358e04a80911ddd357e01380d302891c1638287349a9317fc3934b6196c217ca6a2cc23092934d62ef838e977f2efc0bf8b449a1305e40bd8b2299fb0a9c0f582209223246c48883af120d09962e0867d0d72099417641f183e207cc2dd4cfb8dba1bbc2764cf981160a2c30f4cf783c60882678c513079d33a614c81b90d5d33862058411171d33260de832b02d932ee2e185e6995b159c3814cab891212e2235c05908d5329e206840b1649327e15d8e14871b0e341e74c8d896a0fba309ce990c26027a0abc1af0222055a63fc6f30e5131ce04982a901c931a6156821e94cf04841b14a3980b200ca42ec1dd04ba3bd242dc45d18e52156195866290930d1411f832e85a303fc05a42c985a2033c16446a19c8a1a82409c35305b60cba3fec4d5015e068a3eace030bc91c0e27a85068df3145c38186f88ed713b438dc6f30e71199e3698734864b17b42f0413b822a05b209ac13b003204d20c3c6670c8a021c192876b0112061c0e6885a8c7f18fc37746678e3621742de8728882b159c3904325864a21544248b95025a1f52192c85d0ace16f426983250cce17842f688130112022c20a87fd14570d242e986950645105626983250cce178442e85670b7a17b4409808701161c9c20a846d147110560b4832510b610540448087011628ac41ec24f16811ed61548366864b02240458343067a1ed43ea87fd05ae0c94348846d0ad6299a20ac4d30cce178420a81a28ccf1594333885b0c9e15cc41e4c198b7e1c9a333c56518d110562698089011617b442d88130cce1ed4057883d0ad2193c3608e0b082a05a460c46678bda204c043808b0ad60aec13586730cce174a515c4d3031a1056044808d011610541ff8573099a132c64685b50ab60aac2338588882b02240468087107a15a423984150d8a1ca45158a2908aa1206080848098e70e8c1ea4c6f8c8e0622636c5750bc131a636187d518bf170439343b5876a00741df4c538e4e17fc2d04c49820202d261ac2d50d0a0b9a611c6d70e51307e26c84ec983b1b4437d85050b5a125260cc7fd181f0d241914bf38ad2193a347c68f1c8a3b6a5f5c24f1c652ec626883ff098d2e7e32287288977136425d4b958112023430a84890dbe2d86369849696130aa41b24b0583aa13c257ec4730ad21052576c169159f122c2644a9986761782533c08701160d041a1881314731ed451ac2bb04d51cb609781888e3f093c2ae471b8ace217225ec6e309791c1e39082d71c160c92333c5c10fa91996127832e8cab0b5c192464f811a021c23984148c670224043862583a2061a30ac4890979160e02f86b31d6a39fc357800b042915fe26a8e430682039426dc08f033d12ce26884cc8787183c35643ab87960e36795807686a3017438f8e31027d0c76147836d06a1090e27b855a83ff2e842898b9483a7138c24584c6838f06ec08d816c82b715dc21d40d981a213dc73c40b785460b2a058c1bb028900e607780430822028201ac16d02e2048c2634013806a004c6a28cc3159e33240a6814b1ae62fcc62480390466173c6c04039894a35fc7808d79053203c464681a70112)))) (q (q (ReplayFast.packedGroup 6 0x3d862b2808b010e07f413686738ce617042e94f5f8ae61e9a3e8c2db06151e160fd878484d309a42ba879905721dca134c5650ee615d42b982690f321f443e4866d03f2151437a8509075e1f1a134c565010e022c2ba87990fa207e41344f5d8a7607e42b787029eb70a841124f5983c6088a10bc00d0791001600282169eaf16dc2984f558b720c3a7a9c39307993b0612c8ec08bdf00142f74f5188ce07142734f4f8da2125a7a6c3df1bc13d264c18a03025e229a53eca9d14fa051c5354f4787660ec44824f458e1a1672260c123098101fe03180fd00fd13ee27d80329e830da41b38f3f86720cd279dc51f1775131609184c506c529d622f8a749e6b046c73d488b8ae613f41fe855a90c32184445887303f621ea445c1f703f2222a430c86110e207f44314f3382260bec0a24f2f83820d9a795c24f04fd1be627a8cad0af61be2794c5b503de0a841104f278726110c01c86111e2f3ad41e44f0f8ada141263bc51318ed3c0626a81a29dc705fc7714ef589121252618c1db186131fe63f84f09dd7130c0b74ee986ee13c4772c6f30d493b8e130809c9da30aec1bb4de19bc20f941f38df29bc3377c1f48de09d97159c2e94bc582fe03ac04f438387ba2f12050c26101410e061c183809d6f076c1094e778af60d2c65d4e358d0a0bb25dec4b51779372e2dc84ae9af3077c106485d85262172530ca610a1131ae1498eb687df103c1f74aeb86be2baa618c2291af1304e0b482db06612f9e1158d2a978b0f6457b4ac39cee2b0a53ac4c309cd29960448dca8f8b1f141e84a63989e052c669482387b636ba40cc3ff0ab520062bb80af08791f1679183ee8efb0cf41b243ab872e0fba012cbab15bd005601285cf0042005409b8c30819717f476d4025804a032c03480630042005409b83ab14c6208c53a814714d60f7453243ab8042005409b880110321f145e2877c800b004400283aa978b04b45e24a7580d201940318a7d07ba29d2531c06900ca0fa41ef8c6b029633d2411c06900c62a741ee8a968ee30cf4411475d8ade1d72012c0cb00d201940318021002a1dc42e7813717ce00945318c131c6a0f5c56f4e3580c62b72609c3e50292313a531c06914c60f7c1f28c1294c701a40318a6507ae298a618c06500c630c25f3c021002a04dc032806310321f140968baf14bd2eb62b285e097570f7c1f28daa94b7181435583c8904f0f0c04f47718ee21f6e18a87468ee317b406587db0ba21dc41ef806307ba0f5c57d8025804a00541dd4787828e2a723b8c06900c6209c580854900c601a401080150ee204dc3c3812d14c9209e034806507d238d463547db8fb6296c03380650042005440c87c5026e04b44138baa94b7019c0328063004200543a388190efa1f1409b812d104e296c0a58bac904f1f143be8063002a008c413820903f629641198be69d4312542b38c22885b0b542164e498cfa1a7c71cc2bd06ed19be337871298632ebc6188a5f00ca018c704c14714e130c60328baf00c62a4a5d7cc31029605345d74c319796052461846278c4e086a53cca79028e29a2065c021002a032c7048e39026e301271cc06500c62b8c0a48c549c13173c7048e391c921df2745c14b19b53a162e18e848fab1f5437647398e7217a2742c4eb0dda380c741c57b0bc91ce633787389cfb0d2c72d8e7986de1a9c39d4e7784522b623fec3430ff9208e26981690339200641181d510012ece0a5814d1765397672286f09c931dc40348021002a1e1c09b812d18360f846134e398efa01a40318025002a2bfc58683d907762bda71ac5cf004200540a58149026e2f62704c015004608247044e3184622a8a717cbdd17ce08ec52c4e2989a617825e2c06700c62f645e2823314ad38466e88eda9c13019c0318e091c22342e6858233155938460338063045a08e455f4e0980ce018c5868d69045634fa700c14b19a937be117822b1a3137b600883d081bb08ac58640cb81ba032c241431d83560c726bcc28d041917be2f782149abf0cec1984c7785360852637c04d1c752eee23283d4946f161427b852c90a70e7420344c189820d8a423c1ef043d210e19e8e10906f12d40ae4833835e38ba1d3c48d074e16ea417c0cb01920e7402b80328277063409d43f789a20fdc0e94825822a0d8a409c339102520864108129025a22ba410c88b0256264240ec5a90b5637b23fbc48b098e216c25747df8ace150c1d88c1c8f7f1c2c2d047ab87fe10ea20cc7270d86106225bc4d9096d1ea61a18577015e0a0a2d9c095012616ca3cfc387056616723b4c5c10fbd1d8655b8d5107b6354a3abc54b0e8d1c3637a870c8e8707d42e087428e8f17b42e847438be6391417342079d0601da009c0130fee1e7c06b80d50192005c01487770fda0b2c24187fb040e0ae40fc84751a410ede1308b7080270bd406b80c9011e00ac00b80130e8631bc6f7847d076e1d1c4238825109e20dc24483ad092a2e1436786db096e10346d7474785ea17b400987430056005c6f783b701ae032423e8c6f06821d843ab8c770f521efc3a388328eaf1e9441087570e8f12243a347618f562074417875708de13ac3778a370d711d760fc85088eaf15947088bba8e8f16fc04780910e521b5c0cc8127092d1d0e00987470eca1d742df87430ed2345c23a87568e8f0bd406b80c9004e) (q (ReplayFast.packedGroup 6 0x6fc0725099961206f40cf46df8346067c08a8be2896f1b7c25b5097975e2a4c7048a5ea12b0b5c84450939c06168c2f450918122024c19a508f8bb2068a6b6c3491ffd0ede6b683b71a251e963b780750f4941f604a907ca11b139c53a908b838a0cc2499c34b069224ca844c3490641421e06480d5058d413e0b3904ea10b122c2dd5083853e0a942ae447d819a11f2840cd851706098469240ef808603ba83fc1bd06c541f61ce8032a0f724641088a18874b0e9420345fd8bfa0b9a833c34906e13c2e0b184c8933f41cc2dd48ed8692267a471c8ed1e16238a6f7d067154a37bc6835079861e047c2dd5077819e03341b2507385ba41ca83ac4a10b7541be245905ca0cf41bc833507385be00ca476c34b069e23b2838c2af044141be11a8229156d363e5738d8f045e356a836c48f05be16ea62cccdd15ce052c62c506b815e2efa834c5b906151c1e2e08706a0cf351c6f78ad0a0cb015c09b49ab93920d3c4d55063828612ba830c6890e69045e08b81190b75417e16f830a86af0d5c6a3823315a1056e26a815aa0bb134c263466d8cda3e4a82dc2bd1cf9416608a819ea0af173c6d75055869232ea829c2bd209711c482550518ad2174a827c493099125961a48964a09b0d24468504b8ad2314a1abc23104762ada1aac35506ad298653082e6a09305a42664367819e03341b34fbf83fa3efa69ec5cf1a79406680c8720a08f0d2c735ce6b19751d761d885470eb913ee2dd84f909f541161a28e58a08713646b28edf1cb541062db852ca07f1aa43064c2b98561c2281ec34b138140ee0568f009f2b0b547ca4fd983f63f623b5c76b0bd140e62398c7e9fdb07547f65037825a40d62f98e3d0da63e2a819c69f05764002818c6b9205f1a7c76847d58faa13b272acf670cdb39547da426d83fa19b413646318c621bda816c70d0b4140ae72c90298d420ba2813c67d0c55145e1088516850301a41404cab8dbe32aa812c12d2005408e0ce82c1033d408616a874aa03f04b4380447d81c211f280ec2bb057223f280dc2b90b391c3e15d870ea0331b6c25c5017803600b409b46df8dbe1b4c77a501588ea27f2389c6f30e25404e15e88c6a023014c0d0500f85fa0cba3dac3350f6a0cc2806c2bb0b3940268048941057a2322804c2bb2011402e0968e3ca0130ae447f50078d721ccc2f55005825a2f4a801c2d51c7940060ea83768dab1b0c36a4e0d9c1a32aa6b2c4891ac93ffe15b836e9ffb0b841974ffb88e611d44bd4ff988e63ef27fbc4730b353fd6198833301260b8617082e3006538f62e08e3c9fe710ec7f8c1010905179e73c85e69fdf07dc173466d9f0619b27f6c5c11fd13fae0fb8fb49fd31ae47f3c69f06ed3f9613082ec9fc713643974fe1839a06127efc5c1173d3f760fe81fb11913e2609481cb1f113f6e03a81509fb307f44634fd78b6e0cba327c2d50252193c0c44fd583ee24827e9c2db06b60cba61ac5c118693f461a58e149f9f0adc70a4fcd85b616ea7e5c2db066d3f262b786b8885b07ec21648c183fa07ec4604fc780b20eea7e2c4891a893f0e0e88f88999b05bc66683329bb307dc48d47019bb2126a36bc6d70e013f0618a830a9cc30d147304fbf83f623127dec1d518fd3eee16d830e9f730f8c5ec4d458b7e35127dbc6a105d93ed616a82e69ebf134c19e8f5e9c6b38d42e94fb386720c9261acc350ba53ec61a5839e9f130d2c7c443738c8e1a9c0e8833b1c660cbc0a983450c4a0dcc04b82b305051b5e36b849a9f5f054c5674c239846126a13dc27b0e7533360b78ccc9f5b0b6c1ae832e9f5711542414fa99db60ba416a89a49f4f17942c584ea9f4b073463f4fa3839a227a7d0c0e106cd3e7e19f83249f3b0aa47cdc1bd06c93e6677283768cab054c32a4f97805e007409b42eb85aa0baa7cac12d05d13e4e2e2834b0bcd3e460938153034135be2e08d6e9f1f393430a4f8d8376046c0b74f4d8cfa1b447a64f8b8b62125a7c4c5fd10753e1e61184989f0b173c5494e838b863a0a605cc0b0b2230127c1ce4505d93e064b6834b12b13dfe1d2802f095e0e9c16d8144896f122425b4f7d80660b8c7bdc48f0b75392e24486151c9612527bcc5b5095d3dde08d84ae9eeb123c0a084ae824b050424781249ee72fd45f4822917bd3dc600e82089edf0b141434e538caa394c3344f6d80b210f265dc57b19753b161a48ec49ed730145e584e9180d374624d8dd105d93da60e881849e9b125c2d882e88fcf16fc09787e69dc7074463f4e8d83623a3237cc5390df11f8e07b8ee28fa71f8c3e94ce980be33a21a8c1b706a11e162b387849e5711a47a6407f811e01fa678c5751e55028602080a087070f841c14837836620da3d5c4d10f551afe2288cf081df03bc35f4241852a09027b1c4d31ec529d60df8a749dd706fc7754bc5807e2f12400c4d5100132b629c8cac9ecf0d2c72d4aed89a62bb2058c11b016101f6081807c898306fc2604f298a3a3ca2330c2a70cc13d9628985ee9ec705a42654f5f82d213242dc833495af022404586549557119c15580e4908b2114555822f1a3d2116114822b15ad193e72382e884d309a47af8565108a193c36185c10aca1c9a422cf5f0aca0234043808b0aea1ebc42c81fd04da19c43628417076621127b0ce0704d53d7e7af857310713d7e7b085751ebd) (ReplayFast.packedGroup 6 0x17441b285d907dd1c461de80d70122024c7e58777004e005c3ba87111b8604c2388c77b011e024438881990e7d1c460498091039604a45db8bc706362f3206bc3bd062e035a2b1c0d50192005c01482c7040614c206bc5370ba2035c06a8095012617543ec43bd8a6e1f6c1de82f50e8d0ef600f80d301ae032406a85370fb637c40498091149a3d042db8f57077914c6119823b04723412259ceb521610fbe16d9090844f024c04882db1c65044604780930f2604445208259148d044612d825d154502660478093163a2c6412c8b1e80f301e406480171c4501e604c807901aa034c29b8111044e1ffc3ed8365102a0d2406a8017005208843cb8209157208b455342278222026403c85310a6e1444113853b01aa034c01487db06ca08843bb87c31571089e06a80d300521fec3ed836510220d241108ab88223026403c853101aa005c049802901220b6c719820b0222144411387b30f76088454f42278a62144400b8029041601e429d80d5005208843ba876f03fa2a7a088c0170052024c04882db1c66082c40980d50192217c3eb87b703fa08843cb82c71c622a7a04cc0790a620fbc06a80d70b1203540148227012a2af4224808f148602445408093156601840698ac50a1a157c2b185750ae616dc3db883f1e82044404d80991d1a2ae21f7c51110be20ac2a387968223024454080d3004e04440a28a6e877b035c06a809501262ee203cc4b314960ef409e853700f23de429640798a6e01e43f680d5005240b41f744b3812a024487b87ed0a6e035c06a80d3012a024c0488f3d0bb6175c38885330a5a16dc42e85d087df217406b80d5012a024c29b87110baa17421dec50b0a621f142528a4b0962025453b83970892023c51e802b002e024424583d109661ab41de86bb07de29ca525c0d701a6139a3e2c7c50a6e1fb40698027028a0c2403c47c58a1614c404a809114da29ec53b84b5089e0e5c3e2809514ee023c51e802b002e102420783b914e51fb629b87ed1bea01e23f6c09101263f2c29b87db14961f0c3fd87770a8e1fb23e1c017005208240498091069220443e1877b03f629fa525c01700520824049808f14962b2c553825d150e2a9c06a80c9046e0b3c5694a8781aa032416790b294ff29fc18d8aa0949b024c0488a4586720cca3c9ca451542098456345318a621e4a42ec0d501a6024c04882fd1e8114c629b85310ba217542d94531811e03540648017012600a429b85310fb608245548d9b011e29340498acd04ba421c3b7823715a914c628580d5012600a40488537043e14c42db885d1e7e0bd242ec0d50052087c55d801721e6024c566822d10ba3aec635485d81262b340ef8091150e023c52680d501a6097442e824106322baa3c9d0f50a7214fc3c950f78916133a87ac79701aa005c0148221157608b4879c209155143c642d8f430871432e01784910966432c26350eb868643aa877c28501fe02ca854c3492152419a7eec8db133207e4498442f80b210bc1dd4fd59fba3f544ab45af8b5e0b9a876c1fb131d43ae161838aa1d3076c1468214a1cf004410a50e58aea13dc2ae45178b8e145a871c1170065438682b8de8a117092c719502d8606087a284d02d0a113d8e1ff8f629a9b06fc8454d0f89160e92561cd0f15862ac2687cd0f045e08ac6914d0f9a1e08d46a650db857a23127fec4e903ad31ee2508846804700c4014802300360cf47fe40b5808e02d218fc34f05b20c7a4e8c9d118f6436a4e8c17f21b526ce4e8834f13653d962288f64a1bf06ac07c86209b3316fc35c4cf9963e2c6c58a8b17164e2ca402f8d99034e03dc2248e7f19f1437600e8e22a1b72d440bc8b4298f705f463d4df19be2039286cc1ef0441435e0f48eeca1ab0d040cf41f183e20952869c1bd065600d2868c1eb0a4208820b7c4b102dd433e28e85baa19b15ac2b3894886430b6419050cb837e05b25a0c08b01122d02864c1471641431e08280809173012c10448a19172075445042a783d60a9c10f4ee782063b9a862c049026d430e0068011041939e665d82bd1cf14306229844709d542fe1ff84b2a17b0abc11250bb9c8e398a656c05904151e7e095849a8e0b1c142f4470b8ae60c92381c57b0e0632b437d83450e161e7a761c405098d32b665d8ec3195942e602c907c890310842404c7d8b8a31f472d44958cfe125285bc573108542d60c6816e8c37016c30d50b38126023c13e876ea16311241cb83c8a15f09540f9855a9dd7046c77550a9a1521a7a079c0f300ed3a2e27b871e98af315c7458ae4a15b36a42898da0a1570cf419850a98d1a4122827c12f1075412616b83209fcf0f6c6f4478782921e1a7f2cab70a262b7a034c06900ce019429885b70625199619d86648fc71c7c1278fd68e3f15d438f46f98b861be201fc03f0fc5056e057815a99e3134c824407f838a01fa3d5c33b19e1028607680a0886f15cc3d5443589a6413a132c4370bb610d2131cfe504c609947f34fe58d7217cc34f8e451fca0dda7e4c5bd1f91308e2df8c2285870b1416180e4a14f0af470a50a58b2a0dda728c4890256125c7288e62a05340a483350a389b2396a7b7c0a51edd19862ae86610a69136e04884daa1430504187509f8b720c3205ac0fd01694176269905ca13b0d244b144998912126284dc1c506c9417682e84cd03a6))) (q (q (ReplayFast.packedGroup 6 0xbfc73d8b150216129c59383df01e62ca485886ad1d2629ee78d883681e70bfc14480f3163e0dec79740f385220a2c5598b3080fb08bc079401788ca069415289a3002e01f2539c4b109c129362888aa09497041c040461b854a3b520d2ca87034a2a045958a73164e03841f283e9164a2cbc70d851f14962cc20d2ca81165606942228b2d14e6128c59341a595022cac548861b14f628ec55a8a8116562a445268b1b034a03347578cc3163230c458f40098532002255aca8116562a445268b1b011202fc58a81bb037a2c4c0048b2294f72c5c53d8089162a06ec52e4a7b95022cac548861b149a2c6c0d28ab5165e08cc53d8f1e956b173c5904a9181f22c5a30dc50b0c362a4451d4ab38aae2c72554c4790d921aec1f84a9194e62c9c07080cd21ba0f5230dc50b14e62c9c5268b1b034a038454883d510b60e6c5948b25011a00f430d8aa784662a8e5908aa18b9e2cba548ca4d14f62c6a547c03d164929ce5268b1b151e2c4c0e08b23053206940dd8b1501122a045958b1701f2017c5398a3b07be110c3578eb501c2037c5484a9f87ae15f2548c3cf0d7e142c2c48b30951f2c5c0a58a8794e628ea540c0e1019a120a53fc0f1162d29ee14c8a7b164511fe592841b08fd29ee0e08a7794ba2c5a536c0f7162d293653680df149a2c82536ca6d14e70334040485f90be2c8a537c523044129b65368b31149628ea536cb1301be29b4110852113622cbc6618b1f218e086a536c0cd0036388c58b8a3b14bb052c5894a59963a2c6458f827d04b222fa52ac2cb163d292e58b80df02962c4c5908a4b163629361808c7a9497291c0a58b13094e2c9c07881a500b60704591829d03762c5404486af1d923ad452586bf07a201d48734a4b8a2628f2523c45108a62c9c2518b2c947b129c5934867802628f45918a4710ce2c7251ec28f053a28f2523c28b052e28f658f8b31020e116c78e400587c208cc2888004947303d411c8b1916420c0473849d188820e541f84627a1ba38622c6c58d16550bc632d86b51ea5086e2cc8b2a801f0f9c005c3d507362c92004c1b500ba0bc400486af1d3e3b24007821a80130024005862693672c4c1848b2291db23b459549b19476052c58b49af8296051458949a7835a2c5a4d1c0630206039249dc1ab051e196249acb15063205b2499cb2106022c6a12fc25f14711af62cc8b2e89671e2407c839700c211040468cc3163e22c425986bd0d5e06ac0d68b23165a11042c88b3107ea12c47a848b185120a2c1468291163a2c6c8688b308f130f5c0f5cc6f164907660f581e304fa2cac221806104ae2c5c07c8933067e0a142ed81a303b207b61bd8b2083b307ac58e808b03da07640168b23065e22c414a816d1df61e2458a493383d6078c773827c925b164459548ed8b322c7a07ac0f500ed22c60d58b16911b0c045904867854e217e17e8b2090bb022c6bc4619845208bc58c8a3b0b22186459540fb81f60a6c11783df1ec9081e000800b040d20fe0d281a9034e2c4c58a811b09863bac1b1833d1e0120ae58b81a701622c5240ac513072611441e846358d1e41220abc8330c6a055a409c343014a068a408cfff0d423fba3ffc4e9198d1fee4e88ba68fdb0d2447847d793e20d244ee47cd8f9a26c41a789ce8f9b0d2c1a489a48f8b26cc1a58349134d1f0e4998935069e24ea3ddc9af069e27323bbc33b0eed1ede3db825d04b22ce23dbcb3504b630f23d9d07306191e963d28877025a21ca3d2c129025624b23cbc4d31e1510ce26a84328f27298c56e478d803a0f523c4ceb9048104e602b81388ef71dec6978d5b04562b9a3bdc77b046608b4552477b9a0e08e455b47779c6606f41974775916204b4446435786ae363a3b7ccb504662a3a3b2c239045a2a423a9c3490696268a333c66703aa0734433466791fe072c43745f789ce358c07245319586199c29885f71586199c2988aa28e9f04146fe473f869623b2388c8d311822402333cac3046e08e41168ab48bef08c454f45638ada251a26dc1d51f3213b2193c32720ed0fbe3338ef485eb0f7c1eb8afa84d7040c0414209803600c41dd420388da09aa09bc47309e104460978e3c81331224095849680f315942d94029811e024c6c940139b86004a00fc5d70bb2136a009c013019203541678013002e009c099874f00f200a410480170192388c047809304fa007c3d283bd013101e604987cd178e1d4c0ea8764803f024c047827d0122295452b81111d0228ea009c02b00f2035400f80c9012a009c00b80930052024429b87db0e8e004c711821f05ea0cd47fa849f09460b4c1bd84cf026e370c5bf874f04060fbc2988a59046e29721f7c7750f121d2c3c643bd84ba096c5ee42f78aee384a163c1f504f909162b58c9e80270cfc19c8012835f33440a58c4c81d30b5c81440d78a6e0f846f0407980f2035406483bd01ae0b3c5bf40d7848a035c1de80c901aa0b1c11c823b00b602540478085002e024c01480910406158c68c8d1f190634745ad8d1104420c0417e8449072e0f84074850b187a346c1e581af052a17da122c0d705de0ef406a80c9012a023c0138017012214dc3bd871107de0bf417b87750b821e4c1228777067a089c39f8131058e1dbc0e581290f9a098c67c4245877a1c4406a80d304891e4e06a80d321220d921f7c0d501a6) (ReplayFast.packedGroup 6 0x2cbc18d8b31002e2c7c10a81050435085618d8b31002e2c7c23281d7165e004c58b8063034a039414482af05560ac458d8b1d164608c40ef83c70a16085476486791d823abc58c43c786362cc400b8b1f03ae2cbc10d8337820a189a18ec2910d5d091e0f188b883af0c6c59881d7164e3cec00e8e3a83af0c6c5988cc3163e22c48638b2b15222c5c0eb8b130352017422190c918de3b345928b1907ae0c743578eb5048e0a4c5268b1a863b022c3bf8b1d04522c6c2908cfc8637330c58f90c71259075e0eb90c71655075e58b8011034a075c0d681ab034e2cb45918b15095a2c9c2598b2908be20fc261840706c60ca41d341eb88c20a944d141d783ae330c58f41d7802206940eb8b27164202040a28e3b01a212ac17d801d0e61075e0f5844311622c5c54883d70726129459684e91642018458b8011034a051473d82ef16460f241b686b11d6a192c34c86af03ae0c74044817712690a4e22183d71db1091e221808118de38ec0678b2500360f5c1c982210a160f2a120cb2716360a340308a91087e1644598846108ce2ca4596808d072e18ec4d38e90837306dc0dc89b283633d6c0aecb1702372c841808a5c818b0e6c79d40738aea0a1a013c1070c3500862c190c307a1004600c80111c7628ea008ca77018a042c08d811d023e2c5404480110042009c59882a505620aac1578b1f16462c7458d8a6d0636017c0398b27095a2cb45508b29106e112c74740738022009c59882af16360aac58e81df0032033c1528b1f0362046c58a82b116460c6c08e83370042042c0168a5900e6057431c8f05048101ce00c8011019e009c59882af16360a9458f81b105562c7403981df018a08547118a3b00be29b4010811b162a022425882470c0e3bec2248443078e2ca4595807d1c2e2a3a123c011004e2cc415282b1023a046c1558337162a2c8c58e831b0032033c58f82af163606c452c81df005a3ae4120c617048106c611783f280e700440138b31055e2c6c08d8b1505622c8c1558b1d0636077c0628aba804f06c43298011004e2c7c1508b1b00be046c58a829f163a077c0108089018a217c77d8247164e31dc66180731475091e0088027163e046c1518b23023a12a454341b182362c540088027163e0a8c591829f163a0c6c1508b1b03be03141234027823e04740168027163606c459382950282088a0d8c027163629b40d88a3b005a047408f83f11642046c58a811d023e031401683010526088a1f8c23b165e2c8418090cf044506c600880cf1d0d009e30c8a6d094a2cb4229802100be046c58a8089018a1abc75a861f1cfe129c59385131bda31da010c11b07ea2c52008cb170d7e2cc442f811b162a069c35f8b310af61e2458d80c5004e00840d2801101ca039c0d88b2907e2047c08e885d163a08662ac85ba83631afc598844d004e00840d2801101ca039c0d88b230f122c6c02f811b162a022408e80c502160864593814109520da4596831903663a3c41b42198d7e2cc43c48b1b0a26086235fc0110b12047408f8aa11652142c3918b2704330fc40138021034a004407280e703622c8c3c48b1b02362c54062810b08920864310c4a516590fd60d38b168433017c04481b304323ce41778e9914f50fc60138021034a004407281b116461e2458d83f11662186458f8b2105fe0dec1b343f1804e1e2458d801115722cbc08f811d1b021622008c01103db07b4106ca7f147507b65488b2b162e03dc5258b1e802306c4591801116420bfc4154011887e03440d88b230f122c6c02f811b162a022406280190c3e1abc3108e7f1d6a1a6c1068b3107e2117422a8b271656144c1fa801118ee186458f81ed059d0fd6068871707e50fc608d8b150112031421f87891636017c310869b041a0fc21f9ce2314750fc65948b31087e0224062805f0c421a6c3578eb507e612d4596846308b22c9c5958513072e0f2c23883f087e710fc017801907ea0fcc1ca840907722c92106c43f08ca119c2308b27165a1c9459441b18f122c6c02f811b162a022406281b1041a1afc559843f08ca119c2308621164e2cb4594869b0e4b12d43924ab3841a046c58a87891636047c08e80271566142c6c08b2f15722af455a8b1c957b03140ef831b18d62aee32982479d72091a55cc1a5046208cc58f89a314752ad62aa85ba956716241064aa18aa616ea35fc021004e06940738a9101ca116c595420d8042009c0d28b31041a039c54880e516561164543420d9662046c58a81b10f122c6c02f8089018a217c3578eb515422c9c28988150d7e0f445928011041a31bc03a8a3a954312b4543c5e31659217e08e811b08a6114459684a9164d1e264468788852b14a42dd429385262cc4228850b011216ec28e8b2f07c220ac2fa40c5818a2a1c42f82df053a0a545988b1d0aaa3dea543c0c505121e26016821e8c770f7c3c48a3a86a30d4458942938a4e16ea062cb1b05262c74062802f004e008400c829b166200b42aa8f7c818b2c6c1468b1f034a009c14480c505322c8c01080e505262c7414d8b31005a198c2aa82c520da0d7a062cb1b05262c741468b1f05322c8c14d8b3105120694062836906ca0b7c1bd855520f1031614d8b3108c22ca42328b27072e119c5968293163a0a6459180c502160c641958b15096a20dc31d869b07e903ce14481a51e6a)) (q (ReplayFast.packedGroup 6 0x22c767446580ae0eea1c3c3870f6e2cda1dfc057077d1136186830f055a436221fccc11886052c55b43f58ad240e21f9c5bf16c10fc61a58e78879b07ec1e643d389162ec21e6c5c10e4e174c37f86850b5e141a1bfc0c30b6a42fa1b4c5c1206d0426034852e81b300541e682b1038a0f4c1f880d906d20ca41f940d9856207141e983f107ea0d040d1811506a641fc00a83cd02120f1406c90850606128c7ab4109856207141e983f107ea0d040d1811506a641fc00a83cd0af2135c29b90c520ca10dc23d8109068a0dfc3848e030bd50dfe159837f175a16721fac2b1038a0f4c1f8836502d23d421f9c0d9093a16ea1f8c19f21aa1df21e9c4d31ea10f360e282b108ce28cc639809118e243542698ed2879704a4096889a878f04a4096889487830b5c530431b82da05cc0df84c685e30bc418d8914871b015c7cb83ba870f025c3db8c3b04c2311a12dc09704b60eda1a8c983063b25ec1d9897c8637244417883ad12190bc67a38910853310442078dd685031dd409581291325090622a8406845f112c646421b8016110c52d4215833e013c0ce42138aea3e7a059c04f016508368138eda83df13643ea41ed89b233ec25c41eb83d614e429e890c83d7243c2a1892482b315cc40c40eb808603ac0bd861302b1078e2a2856b0af63d147ae41d98aea093c19d828481bb03740ec876f03c613a468541e39a1a08cc55741d98eca08e41168ac109d22afa06ec0dd197a35042748d3e81bb03740ec822b198a13a46b541d9953a13a458740dd81ba35a20ebc3b31e1d06e60958b60836b06d44558129131906d6095812d110d06ce2b48567141d06c6838855c834b0d0419c816c82bb17b43ed8fc1061a0e1c79490748237159c29c84f50b361c3428240fb9c22126a07ace2b1fd503ce342856b0ba5036e2ba824f0ac1030e1ff8f0880fb16fc706407b8aee41aa034c5b70615019e09a909680cb045485a403d81ee0c72010c3410715005e2eb908e802303e4789400f80a641f2003c58908c21582002c3f90ae6090a001c017147629dc0028003163612840f786eb1266000e00b8a3b154e000c0028b17020e2cac00b8a3b094e12945938b2d088606b40038299164203cc5914005947a2c7c0028b1b0c420a3400b8a3b045e113c4d380078006039c01040058022069444681448007019c51e80030186001a001c0171476000c536803d16360a34117800f000a2a8a003c06700ca01a4224844f1652001c5964069800600f458d828d002e28ec1178a6d00430084007c5111545001e0078b2b08b2005c51d81a51d4e001c1ed847e800f000c01e8b1b051a005c51d822f14da3d945988aa30556144458e8c6b0cb63a5435a8605079a001c03e40679626005c4d8400f8782000c01e8b1b051a005c51d822f14da069407d824107be110c59885ef0a16003c58e8093055603940328b1300d21cf40334069836a01ec591400f807a2c6c00b8a3b000608bc146844314da0f7c2f7850b01f62cc41e08241001e2c8c158806900f62c4c71b8091162a06cc310407b836e0f145964069807a2c6c0458443002e28ec1ef8003051a08bc536806780b63082007c03d1636077c0458443002e28ec1ef8003051a08bc536805b1842110c00b8a3b07be000c01e8b1b051a08bc00782130cb63a54302807d000e3d2a007c1b5001d00f600b8a3b0022069458b811b135d000e0018b1e801f0bbc4158b128007000c551400b87be03d2001c0171476000c28581b10006004c0d2850f0a222cc459382a50501000e00b8a3b0006019c58d82330f2a2c84001800b01b63bfa005c017147614dc00881a500d201ea001c0171476000c119823916362c640ae8e708007000c59880130a6e005c0d2800b001e2c6c29981d71e42039458e820d0546022c6358b231d92128c5238ce91659003e0058003002614dc00b8a3b034a3c7421f83d3164e410401e8b2b08aa11644338b29165a06e47388b1914fe003a0dcc017147602341f081b914fe17d201ec01714760f8400980111522003c58c81e304be2c94149803d0d6a182c07a400b802e28ec00581b183622c6a007c01714760f8401d843f0719002e0018b31002e28ec0d2829b03ae3c8458e820d18d63a54302800b164e1144002400b802e28ec0078017147601dc01e800a83af0a6c009801714760694071843f03da001459387190b1900161f085ee8007004c0d282a501ca069400980271656005c51d8461165211945938f110d6a182c3598e7f08ce2cb421f83e91522001458d8003147229da001c01714760044001803d00762c9458c8e7103c6097c177830706a1001600b8a3b0022069400282ef00f726bc58b401783b2142c10d801703d62c7a00bc21b03b2142c00b8b2706362cc40eb8b2f0026018c0d282151656116c03d80e5164a0abc15583d907262c6c58e82310bf631aa10ac1d70d7907660eb8b2f042a005c59381d7165e076458d851106362cc40098063034a07ac58f859904622cac22d807b01ca2c9415583d9163a0bc463541eb802e2c9c18d8b3103ae2cbc0098b1700c6069401382a503d62cac0728b291522110c1ee8467072e2cb41e584e91d6a1b2c23c8083194d076600b8b2706362cc40eb8b2f0026018c0d282af20e2086c072845b165607642cc8a548437075c597821582060414476401783ae) (ReplayFast.packedGroup 6 0xbd4580485f88ea11cc4e9485d8b9e346234cc69905d216c47c348339e0213542ee843c87873f547ee417d878605f40bd8bd48787000c0bc8b5686a30d444c883ad1315096612c8b5c85270f0c14947f7810e02345a447f186760cba3f4c08b010e02345ba47b78b761e5e249849100651e5679280e30c751e2606d84610e3d1cf62ba84ff049a157236bc33b049e364a1e1c3c3007119d60498aaa80c7018c02490e2877b0ef4001465f81160a2c357463b820e120a31cc08b010e2dca1d5c3ab1e4642c22d3cea90479151e5cf8f6883af0ecc36b81d684f709ec65d452f8b6e14ba1e0c1fb0a8a0f02106c545079907262de8eaa830b393425d4099813208342a38185067e072409485a708ee27ba2d3cedb0d0619140e68e62839306142a38099041a169c2a38129041902661068547030a0d0c19d833f04ae072409480990c7214dc32f4639826a276c42e8bd303961b643c48bd8813317040e88675026a2f6431c89d5013221743c486d88c7318e423a863a8ceb14dc0e885c10cea18e43ca856711ed19d6477872f13ad07260e489cc839f19fc60f41c9938e11d43f487eb0b82273c2a185670e5e1ca463f8d7f18a61bcc0e481cf0522430433a465f91ea1cbc4f0420d8a8e0cec19f820d12d625840e889630f2a2342106c1850a8e0cfc106898112da0744728897c841b06142a3833f0cbe25dc19f8547030a197c4cc8547041a0612340c349214d197e0aa865f12ea25c41d884d91955197e2de820d131e12241d88ea08c33159c2f9420d8f6e236c0e88e5111ad06162a3818506760cfc10689cb12e627cc47e89e5039a04a476d90271fb508362a38185067618640e58129041a197c0fd8e4905d90836502820d0cbf03a4479420d80ea054410689de8c3326542fec1d111b21e544bf4547830a0d0c2a3886d067e227445988870676225c16b81d5116a07ec1a485fc8a8f0d0c19d833f0e7a186444c8889114a21bc03a88b703f6151c33486810cbe0af411e461986860cfc19d873d0fe2186443587971145186630c86ef0da2401230cc4d90c311fc644188630f2f07543cac2bd08ea3ba2216c2bd08591cf6449888105ae22043a5889a858f1a7c3ca4097812e0b1a31dc5950c7505ce0b98123005e1cf40b88f8d01c206fc83181bd0f2e0f523d9c1d11c711e2635390a48ecb1184203472f8ace0f32309c0d520e63a5c3d945e9825204ac4b345a79db6072c85d44779c222f4a20cc6ef0c310fee1a487210e5e382c2d59088878f39d476b4321868e0c820c2c33b068611dc1fd833f083206144b0887f12ce25ac6cc81d10d3e0ddc15e88d0830b0cfc19d834307f611dc20c85a70bd217041a1833b0bbe0fec2e986850c8e1a9c19f89c913b60744245837705660f1c0c581851c7a0bb404b815305a607d413e82191ddd17a620c885c8b4f0da444a44198bbe1d9420c88851b321a7c42f44198832169c6cc869f0c25169e4c7834903a2419c1cf869f0d3a168c2d3868d1c0617a43c49088883325bc4ba897112da366437785bf075a11bc61184f102fe10623b2c2d70b821d9408887f08ecb170441b88a911363fe4456447787f60d0c19d833f0bbe1fdc3b28477106620dc2df8d990d3e1bbc42f85d30c8e219c309897490cf177c0e6812b1cca1e240c2485f91121e544404833826a20cc4b8898f03aa0d241cf85bd10422882419c5c10fe335bc2e986a70252226c45687958692396226ec1d120cd11de09a885f112a27244b389d50fe6276c3f881290f2a3e242e08fbd1fbe34245d4839f030a20cc222847709ba0d34751485f826a16fc42e896110fe258c4b5812b0f2a3ef47dc8c2290bb16fc1e39034907f04a40dc85b11c7920de16b900a84772f6452b823b17911e1e5ec8787187120ae2db844c8fef0cec1a187f6903336946c285911b511fde09a85cf0bbe1d943ea90968edf16fc2e088d6890b159c48a43fb890a1dbc271848b07f51f562ef85dd09b73cdc63790c7087912163b78569067e135c2b38a11122a136c4f643fb8686177c19d83fb07fe0c6c00c83bb090a3fc421b47b7857a11d431d476f86860cec2ef8569067e1dba3cbc29506251dbe24584c7159e071c257845d0fee0ffc27b84ad0ace0b4c4ec89ed1042262c3b78a108f2b07540e588988f13135c7d7477f97fa33440a38c4c8efb07d4762477582f2419a3b7c34920551d9625281c7159d0c6e18d84cc8e7b04840b94731869e396a392c47508e22832391c56b20190bd61ee82f487f70fec865444986823dba1d5c44907551c6620589d08e2f041c2f7470d88862a7a240c45509011c260438b4082eb06ec0ba46bf87ae3c9a35ec45f21191ad6245905c8d670b7c83c46b187463dfa34cc5bf1c5509b62b7826c8cf3015472f442580a60e7421283b88cb706f46394025804a36e2325c2ad044910ce23483ed086518ee0e88ee889b70af426d463988ea3b8a313c5771085188626c87388c3f34042e78cd88c3715a47fb461983aa13b230bc1552031184e0e590668c170d0c05786df050d06e62df81b88c0f15dc54c451789ea145a2fdc56b0be50fc64c2896d12b20fc446a41af835e2b6a2faccdf18b6052c57445ef88b6120a2cdc30b0289163682e840301ca14ce272879683c70ae40f144b38b7a16fc50144ad9a1e16ea255c2ab0b1112a62bd811a88ff))))) (q (q (q (ReplayFast.packedGroup 6 0x273639d8f929293007452248e18cca39843d5453b89ee267a200c57b0801145e2588e1e880314ec28b402b80561002456c4d312910ff627e83fc8e07159c381489b86d6291a04ac0951135030e06188ac8783159c1e041b582ee06d2075c1a701d5112616a82d711c1023e2ba87ab03b2112404780ab139a0d543c485b7073205945f54a4581b61e2420349cd849e22c452287e308c2273258ac3450af21f8a04ac091012a132a589c3411c5122fe15e88be960f038c733482b8b6a20aa10ec21d000d2c0615d90da95e7040c143494b8ad215ac4a54aeb8bbe0a1a55dccfd201d17e62fc8aba80530e6406482cf005121164228c8a95ab216c5dd855e84ef014413b4ad38ad228424f6c5690ace27b2242c5690909232e2b58567119522fe15d88be8c37186c09b4acd8a8613d2563c567158d1c3e2b5870e94f711c453d4acb8af239b253ccbb314f100ee0a28786801700ec0054879877a2f6a1bfc1d510f10c86190837f1bfd2b1e2b5895690f3072c43c47bb8ad6159c4a147538ea61eea562c1d50c012b0e81e89f286ff08fc0a9837e8f6b02c43da81c10661026e04d8f6095830cbc0de8334957b052c6304a7d982231840a38ce48f0f1e1c53e49ab95e233940a68c10812713fc04947cd8f9a0ec44d54abb8bbe177421e843b150204144d740d59f5610ea049c39901aa024c38a49499bf21e5c26446b581c63e8233ac6b50cea37241f18dd28d6b375455d8dda8aab2e4c6ed84111b9d153606780d10b1103561cc85550a9a035435a45638ac628042b8894884ff43bc13f49ab93560d241a589a095770f5c6e7467587ba0f646e641c58b72071433a46b589fa1c54716858887fb0ff478440b5816a067a0e9c40303a5100629984010d6925362b585690ace253255ccd9d1ad208a469f4ab39e3218ea53bc4b5160d19263248a768f0f1e1c0a6814b1769123627b8f7b091a00ca557c02f07752aae23a847112252a9e6778afb0296319a551c4d50769100620080e4953f2a7c55b4aa18b6e157254fcd5307be355a003c0070ab9208e38a8e21000e13f471647158aba157c04a83988dd71bac634838a8dff0ed4012466f9a0e2d9c12e8d428c6336246c383db15a116862d08a811ce6120a17ac4570c75035e06b82f480db041c0364025804a18c44118ae28c632eac1eb8adc8b43038c38a45078cde16820dcc5670b7e07e42fd8507037114e623a81cd00ea04ac282c4f10c62054227ac5bf0e4e1bfc1d885050b5a35120ebc53909ea075a54ccf8515391dd684a87751db525060e68940952320845e54a8f9e6e2a1e5fb81a294ff20044c9807a9183230438881f9125129ee23a8a1094db04ac0968882913f072c53642a1913e072c7d189f882130a8408442078172081a53bc0f914ed22c619d88b08fef02243fb42638b82098a0aec31502b91636245858c84370f7c10d425b8566096a103c0bf040d24ee07b893a802306b40084a77835a3ff244fc89f03aa22da536c1d5111129860538f0085a317542ec827e84ef09dc16848c5918a0aec47d4a5d839a13c252cc16b14b2132c2dc8d4c94b305ac2664383825e1c0206bc0d707062bcc1f18afe8d0f19ec3438e3e94ab091445d437d99fa0df208fc11f0619293602880550345046608c906486fb0884150827e86f30de41be4a4b92d60d244ba41b199fa06c2523c1cb114128f60de8e9c84cb216c7a182649477093c3d44a39a13e4362299c48b0a6528ce7ec88d894430d6c1ae80e4941b16e418384ae93df31540a58ae293cb0c4418584a71ead042615182a502111a8633486a11de116562c985951dd11f8e19d87e2891b123427d49db86f61eaa4d4c9a91409180e301867a93b30d0c4e9c0af09aa067a4d4c4d9140d0f1e0aa83c68b0f16142c380e48e7f1cfc4d4873f069e271a22ec585146e117412149d18b7a35f24e7c5690ace28024e6c161058527260fb81f9130526ce4d9840d08162e124d9cdad08222e224d8c2b310cd243e1a1890e8ceb07042574015802a19d23dbc0150f6d1e5e00a87968cf3005433c4613802a184a2c6c0150b19196e00a865a89f7005427d49af802a3a9a007c015001d097e00a825e934f005485c4027802a009a4d1c01521d5267e00a899e8bef00542fb42c3802a0b0a35ac0150d69264e00a907c86ab00541aa42e1802a0b824c5c0151e41259e00a8c728aff00542bf4961802a28ca49ac0151e61039600a80e480670054019420d8ace2604106890a9267072c1bb45638ade158a065c1cb0252032a397c5450e5d24b61b7823f05661ea2492c5771f3d198627b8660922b0d0426a870a9223280c4be8567041a241a37ac3450489141e37a85ad0a0d243e2bb80af050923b619f838e917337ac6f284b51949066e19d819a9163093c7eb80da8187030c19590be878b119c79e40c38ae60ffc061855f09ee0f12456cbb11ec616d426883ff0186434c265489b802a1e5c76180328e2716ec1ccc0150731186e389861a8c0318042784777802a15d436b824f01b6157c2db8777004d1c0e29c870291332a4c57284e915c5224e2ba855c911b0cf460947858962101a2d7c6fb0cfa16bc3c24867868602bc2bb82868e3f3b941ba41af868e06ba196c0572021066e1278beb066616dc16d81c503361c7a0f8c5bb065a07c217ac2f5161a3f9c6f942f59e56) (q (ReplayFast.packedGroup 6 0xee607f8d4705220a2c6ae85571a850e761ce8d470206129c21f439d80ee355c2c885991aba356c28f854c81db16446ae40c580ee355c0628d5b07d22adc08185991a8d03161ce80771aae034407680c50a3e35442f3885b020603f46aa89b31a8e2d9c050860d0d521c62076c39d1aba0ee46ac86051aa2129c621805d036e03b421f465580ee16446ab40ed80ee355c22380e7020603f46a38b6719820a44043865101d9181603b8d5707ca2adc08185911a8d0ee6251839d80ee355c54f8d5307ae31bc6a841f3873a0ee2076c04d014210346aa839d0ca902860508ecd1a0d03261cd846480ef041455b805b02022d9c01b80871982041c6a380cd019210fc0a6841517d2044c25384a50942354c5978d59035a250c03b86051d8e1aac49d80ed0afa0f246a78d431aa20e4459181f300ae00ca4a1c105156e330421f814d17d2129c08982b5a0ca1d8203bc05b020a041c07380c900ee37bc33c8391056a3a42345c4a5087d0f3e21f84a7079e354a32ac3b908ca10245e28be88bcf2adc6ab8a9f07ca386c6a8441599822adc21f814d0cee2fa21a3c5bd08290c861a3868b0641157e34f8d6c84bf171c1a5857b0bcd01ee057843712860ffc2bb81590e7a157c2da85b7049242fc03d825f00e506860d0823f0ca9066e0b4824f0335250e0b38493217d24f62ba8343050e3afc0558b1c926b07d44d8492d840a0b2469148a394da228c094897c919f21ac09488d680f7135403d8935098d066e0cd8f5e91833d4435e855e90cf1ff40938edb0cf619f4705869f125a312a3bec349015e1df434f867d0d1a3b6c7c890488efb3bc415989d310ce054c3be46998b7e1a62003c5750cca093c2db80068cff073433f48a18b8a0d3c7f148798252294c0e689d087df0fbc85145b38b66161a424c34b11c90e564b688f90e5e279a117c395081e08bc81f809e8a2716f459343bd877a21e203fc07f01b10f3e2be83cf1b6a144c6a847d385ae0b6446742f38b8a0bcc8308e5a8eff0d1458f4775948e2912388c1fb0d41099e122884904cd19d635386850d2a1dd2149c33b049e3332146d09d12d907a62dd81e90242269a0d2c28d04523ada025cbf7009631bc6cf8081020a369479b8ecd020642045c1877f094e1afc6d0404b9d9a012c8638c6f034a330c1498d370b32346a149c5031b2216646e641a5834a0c54025853718de431c79b8cc317ee0a8441982990cea129c3e9829305e20f8c11b8d948533281c0ea89e6834b0c5c5bf8bf70fa6173466181a4852731740a38c0c834b00841c5833f0aa9012e2e7804b0a163cdc5c98d391986365c13081a51baa2fdc2538a7c834b3cdc5c990c718de376c1498dce809731bc86385cf0096330c0408e3b1d9a0694068801d07aa19d414c8343096622840ea893d11f10a6604080d11c7600741ea86751e6e2fdc41981a513c6176c26982870966251c20388a105320754698893d0e2122861e18d371a36166469c478d87860754180c8c10e2225dc0fb8942841f1e3471d41a58bda0082025c20f0bda012c19f8cc30715012e09a820f18c6228486385ed0102012c026801d00363cdc06780cd01a2040c1c583d50672069412a8b5310c20c02450c5ed062a3cdc71180cd020605141c5833f034a2d4c10288610fa72f840a38c408aab21840e683c2860334dc68a8d3316be34c43e986be841f0c5c44d86671e6e173c8638c6f026a14fc6088b931bb6155453e8087178a0c043068d6100be083c00884a51bb9226e450889b039a27ea5bfc0811c76033400c814496e725446ec899085330a646708b9096b72b8457284b515052a5e5ad83d907ce2a5a5b0cbeb0b6e036a350c2bd0d411cae2e08e34843b026431d828681db03b432f41b199fa08740d844418b1e332a205c44108161caa194c32914cd2d6e67383e115292d5e0718f14955f00645574b25874e101a579cb25120127f679b8af30101278e79b81a2928f27f44a389e30b7e091254dcbd51536052461b4b4988a611446dd4b419802297c1ed8bfe9673302c5fa4b359e6e4164862458988b61622598c5d71a692cbe6a9844f1ab12cb62bd8280892b16a424a428396123bdc141445f88be139a309c14106a6184c1104a7b89b2395c5e94a0189a2249233fcc1f0cfe2f4a4f4ca7b08e6280208fc11f0b75049616f8124863713441ff831a886712247e28d171c1e0ea4219493d927a27a42b5853f0af6352480d4b2b89b23a1238dc71b1d052ca626c8a04964f16fc2e089909047420c41149d19c8e062a0f6c48903d9073e0e790048b5b35142d689d0964b23ec1d888f8946728cc7ec81f9125d035606a847a947328e418843bd80060ef41308bee96471284051435385be42820aec2db06a60ce40ae4b218baa17741c7435986820d641c449878762261a391cc2b0e452b362b38acc963f0b6c33242438af2090a166cf2d05992c7612680948497092c0114a598776119481d482f89aa02b47b6443d815e0d0c2b984d5121e219c3fe819f049209347928115059e2efc417843c878b0cf452c85b507890256269843501292c6e74483888bdf15342f74b19822e408a52cc3ff19e10f1626a83ff02b23d8c0b48a5907892c5e27483c2948f00c47b849cd96da144c5cb48e18642056434a8579139922c60fa88e08c3316f430c40c387fe036c45885b50185) (ReplayFast.packedGroup 6 0x44433d90cd1c061cc472d85e5162a275a063ca0705de260c259823d13ae1cc4399867d0d1a3ea47da812703ea1ae486680c7139d08f611789e70bda42dc4e789e90966345a117c90d140e08bc4da823d04de416c453828b89ae2bb4594426f930605dc7a48fc2847b08bc4eb8349136a08f450384b303aa0e7a11ec9cf140e243415e905b06422ca2117c983047a159486689cf04de08bc4eb426f86d620a416d833b01862c7c1278beb158223041ad83fd04de3e341498629095e00b400c848d15a909be12783fd06d6243c3d487951f8e200211ec36b053212cc35c869f1c722432117c34910ce032c453421785aa3e4c7b38c351c7e114c0d68c3083e707cc4cc4159816616fc0ac898912ea26044cc854320a6236a0acc8db042e26642b385bd12ea05644af834b0b8a09bc4cd822f047a2224145810315963a2a145c26f133613dc2b385bd12ea0f1c4708994847b09bc4cd85670b7a05644af8975045e08f411f824f020639d418f423da1ca1ea42bc82b30e6e3e4a0acc23d02b215e44ba88db057a3b7435185ff0b3a159c4cc415984de266c27b8975045e3a2c4498159020608fc4ca828b0d1a1a7c76e88da851708bc191815302aa2764444426f92ea09bc4af8e770e6a1bf44cc840111b509be4ba88db1cf208f61178345163e292a0fec5c70af607f2117c93111b60ae44c0854900ea236c4988999078608f432e86fb0eba02ca10bc545133107f61a5872283e7260456680b283c3159c56941c78ba61a541fd9089181e137c0f0847e834317642eb82cc82ff17042b5872882f705ec2b781fd057609bc2e08e2b05da05fc818417b8ade19ca0a8c1530c6904ee3c382ff135504ce5ab8f07020e3c944c58fd28263169c33441138b9e3012085cad10b9e2b62081c9e112d61cbc47a40ff939a2e9207ec3cb110103d667a8cef07b62a7204bc0970c4903be1168a4281db2d8c5b6822b14a103ae2c38e8a81cf04ac094895a81a7013c08a818d0261031e26a8343015e068448740c59fca2ba2059c98f0143285c3978918813b3b344fe409195e22af4672407f8aca38a203bc5c101e9018650c807700c2253a03bc1e31231018619f891921da17b450c87030df20c5483d89bc809b30fc552814b1971010e16a86871075002e0058cc0806f044c832402b8c560542005c02b156e002c040402b80d610fc253802b00d61a2c0a68be9087e00dc09a81c102ee037c0698d59035a044c078906500d61d846a88b2f1aa6044c250804d16ce013c389403780c201ac345814d17d210fc089803705822d9a01bcc89165e354c6ac81ad01e205ec01b81130112016c005906500fe35442be822f0d5a3ad40218d5480c301ac3458b2f005635640d6814d17d210fc08980f100b6002c04881bb0162166c03b8b67010e01840bb81cd1f1a05b466484b11442350c30e84e1052e1ba46ae86cd018e11846ab8a9f1aaa103423c4077812204ec0c6806514420fdc05940619aa6044c01b80611aaa419403f8d512162103c4134061810e06ec089805b0016419403f8d510afa1ab475a80438c1e1abc0778289135e355a015c06b0d1635640d6814d17d210fc08980f100b6002c2dc804316ce021c01b8077060a0b6c16e8d4f20ca354403f84a71aa62cbc0508061191202440ba81c7037641bc0bb802b135e027433c8d570cde1afa030cd59035a03c40bd806081430a243578eb50af9027604382550aae095c6ae809d053a194203fc11320ca01ac253876080ef010c5b3806b0d1635640d6814d17d210fc08980f1082a3acc05884a701be32246a98b2f02f60ad4030c217009b353c01b808700b6002c2be86ad1d6a183c357809d051e095c1658d46808701ac0a68be9009e1a5c21f400b80160e746a9804d16ce039c07e8d5100ee355c0818d4701da018403b8d570886104403f8d4f00863d4203fccc10206351c043893b0c1a0282021c0771aae10442218061018a12c40218c8909860eac6aa4043808601dc6ab84111982040c6a38a6501d60a3c085810f1a9e2fa403f8049026503f663780e78d16002a026c00b01fa1a2a005c0771aae356400584e91981002e6ac839d1aa6002c5b38cc1010e018403b8d57088a031407381ad01fe004435786c7072e11e455b8409081a10446aa8d51009a07ca07fc0ff00ee355c22280c507722adc0818d470516350c1e486cb1d6a155c8588d548793031403b8d5701ce11e420685571aa90ee60d680771aae111406280e701a20e5c36586e708f2102420684111aaa35445398852872f01ac03b8d571d6a10fc0a68be902261c3410bd0651aa103fe03b8d57088a031407380ff1aaa0e5c2068aa881ff357432a8d47020601842c08ab7198206b404380771aae111406280e700221abc3638eb508f205342048be9079e015c0f9400b873a354c6ac82171aaa03f455b80771aae356407f800b1aa103fe20586c90d761c62005cd55072e33040d680ff1a8e018403b8d57088a0314073800b1a863c5c32f400b80a6355407f80fd00ee355c1dc8efd156e37bc0058d0687730e5c03b8d57088a031452d4217998206b407f8d4700c201dc6ab8445018a039c10b84790b2210246ae85571a86197c1e48eb507710f261c98d5100a607ca1dcc0c500ee355c22283c8842f330403080771aae111406286cb0d8e3ad41dc82170021))) (q (ReplayFast.packedGroup 6 0x22404588050fd615a438387c08127005405580af106a15a40cd84d30126203404280890116040c60786950e7641540c3840509ee0254456879709ae267c39887e4812b0224045824d144e174a049c80d010a02240468a29099a132c249849109ae0b841fd8102802b10342ea80dd01b6058c0b380a50156024c2ad8561049a005404a40db81ba0634057825701120234043808b01b605d4075818583ce1b0457e88050fde20c40c28c0e83cf02240458e0b03ce202460787f483cf1b6c044808d097503ae05c80bb017a02fc044808d101a20d442681030ad2071c5178a25028e288a06dc0dd081a175405581650126036a06ec0dd081a29d42ea80ab015e03ac21a80950806024c0f384ac81d729d405780eb14ea0b460ba8e1f1b9612bc59280e1098903ae05783f7015602140b081650d6200ca06ec40d0baa02bc0428089011603ac06e880d03c2216408185bd145503ae05280ab015e066c0b08165049e1eac07583f70126208a06ec40d14ea12042ea8343084a0f2c018802f09fa10141d1836305a2155c2088f3706fa152c06b80dc8823172429642d19e0e0b421e5c085081a29d42ea80ab015e104416883cb012a2d5c20343cb814a02bc1e5873d02c6100c2d98e208823064c0558343049a15640198e05024216ea06ec0dd00fd10360c982988407021c04588030f4601fc40d82b7040630621a3c0870116062c2b58e06830711b40c540a18306028420683470f96023404484bb0bda022404680870dc21b9436186470d2a054456b875b0fe642dc57e882c868f2e541a3812b0e8a104448a87c8882302340448e4b075a1f1a206c5ed010e1f3c420881f04d204b420687f502ba1f8420888791062210c3af4411811a021c209440d8d1e2b5a050c183109a07cc0508347825a2e520c1c34702ba17b40448087081a09a47d98b1309a2104420a81cd0256060c3208e450da61e7c24b85b105d21f1c1d687c8882b023404387450eaa1d64096841388de0eb424d86d508251046044808703e61f943278762881b02cc1a3815d0bda021c3e587dd04d221e4589875a868f17b41a3840d0fe61ef404480870fce09a4589874c881b15ac2b4879d14021fba1a3c5ed0112021c1a38269162610340f987450f8e04ac1d5863f03111036044808701162b5c34886930d861914396876317e61c1c2b5840c868f02cc3e58ad70d221b0c5f98ad71c160224045882d0e0e0d1c500856b0f6103fe0c38087011603fc20a8b6516d2155c2868b6e81ff061c208808701162dec2ab80fe882b021c28785111732155c31c4411811a021c38e8b6a881f1b146bd440d8eb228043a0440b83ee1e3a200c34309a624f4526809480e317047d2406f80e201bc03f431f863e07ca06ac10708f615dc06a43fd94f22a6a0f2c1e5050d0fde01883cb8aea13fc12683ca85c300cc170908a879f2c340a58c74879715743b28560879307cc44f81cd110107e683a830c81df20843d281f9051502d61e28169016903b607680ef148208cc5ac40ef847203ba1e3ca8f02690ee60678f02875711d452e423d910625f411e897e81cf039c447812d10f90e760e68fda872f2a3c2ed809c86ff17b417b43299dc22f8a191c42908f50c860058d2d04562b9218fcedb02050c166908d4b045a2ae2179cbe715c5084610889b6846308c41798cbf046e3312179c22d0452333a118ccb7196a08c465e42eb86fe250443a42d798662a540a48bce859b0b5472a834b1cfa08a417942bf825a1a6215ac72f00fd0a7623a85670fbe1efa14cc34318d901de2b58076851f1364803428b919e04ac0968862842f1ae4399869f0be61a241a58fd106e20afc10b426f8db60d1a07aca9701e9098e317883a847b04ac33f41bd837a0ca2002c5850009073e17c8aba831715ac51a409389ee024a0a8c1291fc101fe03f88f9047a05441a2818b121607541a488ef111a242448588d5039e241a03fc23d11aa062c2f6834102ba23bc48382d70e9604b4484807f1c7908f6472823d04c6230a11ec23d11f223940a885ed04de23541a2818b0f020d3c47782f1120e04b4145890909321b6434282eb03ea023a145c53315da138c4d1426f8316189c1a788ee84c715ac46a9025120d08f64248151920e08f446a890b031604b4131890909a6054426b826f11de057447c81d5103a1daa137cedb103a180a131c8d5025a11dc80288ef0db205743538e5911f1054646a818b15da2b3c0a888ee847b2394483890b11aa0b54096902b11f2062c2f68341200640842b28e29121100866618020831708bc11e88e511aa09bc47c88691216074409480e911de0b6c2e0854702a609bc47c88690252072c07488ef0b820e7c7ef83450316098c6af88c284df21a446a8907025e242c33f8909107e09bc5008569120909be2b588c2847b2354434812905aa38f4117c567018d04462e085fb03ee3e0a063c22f13ce260c06389b502ba275c16b8a03022238f423b90cd0516273a088c983025a280a063c22f13ce260c16a8a0304de08f44eb80c7114e3d240888635219a273c0aa828b94022812063c22f13ce260c50180c70bda281c5948b130aca409211eca03018e260c16a823c84df280c063898305aa0d3c4eb823d847a0444453828b140d08f611789e7018e43344e78a011351031e4c182d50b8a031c4538a03209e) (q (ReplayFast.packedGroup 6 0x2140198047015a014c0288e1f0482009c006800101122a0c6428c99004a327410d89c90f45015e027804902ca0492027c00900920054129804f1c9e0944049808d010e015c3fb832b171e2d54031c36d05922e0202bc127011202340c68ef91e6e324c5448c87046a02ea027c049002a094c16d80850112021c1d38559022e00cc027805716860cac0fc405780920054129808505b60e9c2ac81170066015c031804905b6002402a80270b9a42da013c3a71c3e09042e780d70ac6080a00ac04905b60154004833d066a3eb4197801505fa009c03287e90b9a173c85b8b251c3e28dc07f402780920cf416d832f0012015400a82ff066a021c0458027166e021c001808b028e2d3a013c19304d23ab200ac2db067a0cd40468087011635cc5b883a70d7a06346bb80951a2600540568241004d00560458d13011a35cc0438b71002a009e01387af081607ca04ac08b17e202346b9808716e2014400a8027020d0156024816900120f14049833d01720b6c4468095066a0d1417e82530ee2393c05a80550eda1dcc3c787830b8207542b8839e80ab0224046808700aa172c71482c90aa2211202ac53100aa03b205ac4d3067a02d205dc08701161db43b9826d0f2102e60248009078a024c05c80b30f5e1f942df894b05763f4205cc0b90f321e9c2e080ba81730234043808b017215ac0c586710d8a2bf462f87c88173021c04581828127002402487a1101a024c40483c5100a15c43e085c10cae2fca049c80d0012024c3d0409585b60cf40428089011a134c0b48c9b066a094c2ac82150f6d024e3e08089011a01ee0bf86e30975015614f8ef880930024044805500f61e743cc80492151015600487a10fd60224045805480f70224045807b0206303c346855f0f1d01ee8198087011619ac0c540558f82394c0fb877880931ebc0ea87a0804f1ffc6ba401588423122004c0bd002a01543fb8087011a022c5ba804900122e3c83b865a8013023402a8087002a002404a8ba0801302fc05e80270092005402a87f702ea01ec0468087173a28f45c78009095e123c1b1847d16aa2e6c27480928013023404387f702ea2cf40458b75095602e4060808d010e142c295800916d502fe05e808d00aa021c00a802700921fdc0ba807b01162dd41a184d50aee10e40ad9099171e02fc5d082ab0b12142c0468087167a02e4060800916d614ac6e5846b043902fe1a18015011a021c02a804901162dd426a9099171e025603d8094817b009c024801500aa01ec043808d01162dd407187f701c20d8c0918a671f362e3c55a808d010e02f202ac07b0092009c02a80e301c211841b280bf07f20b4202ac07b0092009c00a80550e12036c3d48f0701a9036e168870881ab0d8c01781150ffa101a02ac049004e155c02a8b09017e299c2628218817f01ec00a8089010e035202ac07b0092155c00a83430112021c05f84d52132015406acb4b169a178c5a240558686222c39e8015010a057c780803300aa10f205fc07b0092009c1d28e1f10a62c94168807b009200540448087168e022404381c520c62d143e6873e80f70054044808700f603340df81c303322cfc5998dfd029628fa03dc0270092005422f87f706c6299c260802d0b76139c043808d01c6119c23184f700f6061a024c04913b2012485b8015010e022c05f832b0b9a2dc205fc24b02ca005402490b7017e200453f8057002d02fe05f84d50836035436b40bf8ae602143bb8bbe809302fc0248027002a021c04580db01ba03ac3848b79037a2c9400a80870006022c22a8b77169e13a4083c0b3025a07ca075c32b0331037600a8027017e07643f185530ee9036e0448087011629d441e40bf802a021c046808b049e2dd205ecba1012b178c5ce407b83fe08845b54049804e00540ec83f71dd9009e00a834309a6009c0b4819e804f012400a809502c615dc1a1808507fe10dc03d8bbf004e0a1c5238a58812b0ffc3fb404989a600541a1819f011a012400a808702c6022c5ba8b09171e2d5404a836d002a02f4024ca75009102f624584d30686068c0468087098e2e0475e8a4f011a021c5aa808d010e052c2528b3c809315d40b384d3002a0214024858d049202f2024d06f09a60d0c00a81630aea0a0c0b380bd049a156440984d303a641bc2568405010a059c01980cf053215d40b1808700aa012402b840105ca041c05f850b01b617345248b5102962cea06dc0871e660c1c0058a4917162e145ae822b07ca081a05fc087036202fc7998b8d001629245c58b5116ba08ac274878e817f173451c40bd86860a145f181a28177103c5f9409381120234045880d109a040c0598f8f181d00560578257017202ec05e80bf011202340458093002a036c4068835109a040c2b48c0f038e1a4c2d284bc81b7022404680870116061200ac343002a029405580af01b620d42b480a501560d0c042808901162fac2ba824f0b6e0b6c171871506661e243f281f3056238dc63c9003028e30b206dc0850112022c5f5857516c2093c17184810e2a323c199896118f213a46484093802a134c04980db015e0224045819b012a03740758c8f194209cc13882a9213624f2075c47508e6205a06ec0af01ba11cc1a487ee81bb0d0c044808d011632a4647827504e2155c7148c951966163c64e85cb1961036e2408eee812b) (ReplayFast.packedGroup 6 0x2d648b891d00a21bbc1d5408d910e07cc0468006813704a409688aa80ff001c03f81f31166270405982d507060ec450d407f800e026c00380b500fe224445582d5203e0ec445a40b590da001c1d580b50dde01444dd409b910e02364c6853911b101fe0da839d0c5619f4028883b137501861a4839e800f031c1068911018201fc00380c700c212cc4bf84d90912023404d84890ace030c4b184d900fa383c0a983ed16c1030e1a484d91c1e0a3c1f68242811b0234030897f018e12cc4b6815d0fb6258c05e85670c2e2454441407f818e018404684b3013603044be892b12fe15bc26c807f12da05743ed8963017a01f40aa8433110501fe26c80c71f921062030c0610186031c15a81f312da074405f807e81870184063808d0fb614dc03f872f12fa02f450081b912550186063807f011a12cc04d872f110601842f68b1280c3159c4b6868112c622341a28061033624aa05ec3b501ad023606382b5017a25640f98007011a1d1c06a80c3017a026c7d985ed216e2a8c06bc06308f602e482b40d5800e02f40f98959011a159c2de85ed0136258c06a8b13114225fa06ac1f30187220c4518027826a009a046c5c50136173c06b808d12c60b640618883114604d406a81cd06f22f32061c97d0b8a17b404d8b13068225fc26c83ef2086030c63e80630a02054c279813d09aa136c58c878681af25f42f6809b1f66035458990b712fe018c26c8ef5096e1b3c1f68e030486179206ac883114604d411e81cd09a20ed40318bce817b02f41ca40c38b7e136406140bf9c721a9c02340bd817a01fc1a58edd0d3e072406340bd80fe031c3978958800f001c06382b5130901862de856f1f9d001e117857b0b8602fc04d8061000e17b47cf80c1017a2c4c48a897f1ff62caa05ec883039a12cc1fa81ef12f613444bf40078af6170c05e85c11cda02f405f850b068a001c06a834906d2275206ac9c7106e0282003c0070cca1f8c15282d30e861eaa05ec07f017e142c05e4061817e142c03080c100fe02f605e83f080c3031c05f850b00c203544ff406183e617b417b88a5107e018206ac1f30a16018409681d68187122438240bf818e01fc0f180c1125502f64b68e79068a2c7c146409b8ae6030405e896d01360af403f409b8aea030449580bd12da12cc05f86f50966031c060892b12f6030c06a82db0bba15941978331047e09442a7815303e2121c04d8883111a25fc13784b8817f031c05f84b3017a03044b680d70bc61c3a06bc4b3018202f4122896c81ab02f4060896d0aea24ac2598f810489030e03f80c7017a16f4060856512da1a044b140c1856a031a05fc54500fd02f62ba807f018e1cbc2ee85db12561c2c4e480c7040a15141da80631a7a349a052c0a501562c7c16d8a2117d61e240b2839881770e343fe40b99ff607ca000c5c1208e000205aca531cba0eaa056caab00fd01261db804904b22df2053c3411c86029c4128f00814327c447d872f12e1025671e85b107e5024e0598159020604b407d408d869e258a000c001042d00f6000803c80230004008408b80021872044c00121bd021e00085f0810b000432c407b90be040a032cbfb029a2b62031c31d075e261a02bc1cd039627ca02ad01d202624fa028c12d1e99013e2b581d1206101261db825b04ba3462019cf37067e330c7668b21050d009e0e68bca802b0754059400d922e1cbc50a4009822a4192000c0a10002003400481290f8100260008089010e0624050800d0f8219140508009001a05fc3d0400d801200343cc800d000200240448087039604a40c086450d4a38e43b6400d8002021c04582bb031611b43518932800300043a2800101421d442e08009068e1d02004c00d00120054059884d0112023404386150dca191c39681f2802b00043b1800d801200040508089011a009c3a8875f0976005437287490d4e1a5400682db208a1992013c089011a009c319863d0db612ec3238009008e2142013c0090142022404687c1101212ec372864702a1002600080a1010a00cc00484d101860ffc2458eef17620c6c09084d7005a0064403848d0b7e061c407857b0b86159c737400980660284013880517e615a43618008806702240458027006618cc31e8e0b181e190c3618647011a021c57e80471072030c3fc40478b7a3b2a019c02700020234043803301861d643b385bd0ada195c57e40338002009c3a6800d0d1a0b1a013c0a1101a009c061883510b215b42de808d010e1c9c3618417076602ca013c1030112022c607868d0d3e0d2476e878e801b0004050808901161d3460787508013317c3e04001814200040498009001a1ebc3f281f306960b54408878e801b002404980550002009c3d687e10f9e003416a88110f15009e00a8089011a1e6c03d87b8802b0d2c044808d09763b7c851400d86961f82000c04905b6003400a855900020cac0fc805700920b6c00683a700aa00542ac80010656094c042803304d2013c19e903b164a0b6c83a85cf062611740e7400d802a0124000832b012600240468087001a2e3c5aa808d010e018a006c015009200041958269009e09440498009067a02340c985e1034217346d18cd706da362a000c04f00920b6c044808d215600045e087f719360bfc79b8c2f02922a22000c04f0332015c02482db074e0154004801504a6)))) (q (q (ReplayFast.packedGroup 6 0x2942e9872b0d4e22c2052c9f903c202bc05280dd03ea3eda110ce3906e20d14833834b02062c7c475402b825a0144015421d8dde16a47a7421b81420744435421995b6349411a8d84842f06346de4215830a36e202ac00b00aa0d5c3ca818c802b005405041e796b6062c0f3420d85d60ae4333420783e621bc39788b68407015c0aa41ff89d6125439c41f1811a04642d641ef868204f42f041e9868229820dac1b516b606240f3cdbb193212d46db41a18a1a1444574800b055e16220c6c1a10306063457141a183422b9a0c9c193030e2b7a0f2c1c717fd078e66e844119bd04763da811d028904260848de883b332c46fd84b51bed075e5348c270306306a0e9cb03096a2c2a0e7c171016a28420a7c62d029d07260b8850682b338046284155826600340aa81590bed06d60da8dc082c3054409e8160838f297c0c58c00825302340318109025222a2032c12707160cfc3d282b900ca333a0e2c0751549070e5878a77151906f65c58d8d04c234aa0dccc55028e33620dacdc5096a32720d9c119054106c61b386b5090506860c48dc6833704cc06b400787d6001a0c9c3d7000d06361ee800683170f6c003418987be001a0c3c3e5000d06161f4800683070f84003407580ea001a0c0c541000d05fe1f1800682eb0f64003417387ce001a0b8c475000d05ae2a4800682d312c42734167896205c20b1c4b106c50036264800c82c3132c006415f899e00320adc3ff00190566271800c82ab1394006415182d2003209ec4d3001904ce245800c814b089c0524123845243a2090c5670b59047e52c83b481d70b7c08f408f89ae03aa016c33f0aea093c3d58789011e00b44a4827e8233150c0034109875e001a07fc5cf19a903d607a800681f711bc00340898dfe001a03ec34d068a1224855815300fa185425f85e306da167c044869b0e320afa076c32b1f39008e15382230c96008a075c4d901c900be15c82bd128900b619d82c505860d540b58332803300b400c802f0c2503961e9800c81bb1b5c7308b1e81b70d0426a8e9a81af131c00640d5875a001a065c371073e424c34e4099815e02642bb81e5050e20bc7708a7e8153001458f86d701522882063cdb11b5a12d464b40c39b3a34fc1308ba2817b001c86387170c622d0414582b90f4902de54284b515e9029e2ed8aea813717a444a812d10fd01fe0848f2480c33efc5b9405789a2003202acdbd04662b7a006c00700c2003402a847513e50156030800d13ea01fc4fb80070a8602841d884f70ace23f44b981fb0782015c28489cb056601545228a470f55015e006806111fa001c2a1856700ae07ec1e0850913960acc51d805480ff0184006809b0141018603f8409000e0184237847b014e0ebc2a183b521c1029e03f8007014e0eb450a40a780fe102423d800700c211bc1da891f20ae15246f4406180fe018400389c103e602cc16a812d075a1c0203fc0c300fd0096012800680ff001c5048acd141d018602b8061062a17b41ac815d06820e241c782b300fe135449280a7016d01fe030807f132e17043ed8537000e412c507407f80ae01843ed8537000e159c063837f00fe02f2063c2051466031c0308315000e11ec3928d2a818f0184061c91500ad026e00383b109510186006806081170d0c1cb400d811600344cb408b801a001c46c8545057a07cc14e898c8087151404d82bd0f7d00a629e8006801b010c006802913850036045800c814b02940ec408b8ace0da2021c043069617040ea8e59073e1a747018f930b162b12021c34b109602cc7ca812d0cf619f40218e030d3e3e4c7b3836f06e20a6c0d6845301ee022a014c057018625541a18a1b06d6247c063856503661354057877d13be10f436b824f163e3b840998b571e0e0a8c1678c710fb220044178029102604640f440c7857a3fb2061c56b00ae247c0fb86a113be0cf416d81f7056e170413340c1867a0b6c510832f215609440b080e4816b11c4003408d8762001a03fc3cd09ea245a02bc07f00ae0186063897280af0184443805712d202d426e808d0d3d018605a805700c2225c43687111169018603089df0692032a030c1d10b82159c030872f11e502d602b807f13e607cc0818a1b0e22247202bc057018202d448e81f300fe27cc50d8ac3085902d605a80c100fe030c7c480c791fa1cbc4fa40c380fe17f44b940c1816a015c03f895d135a270406088e8812f0cec3f8833305a6054c04b82e681831ecc34f809b138502d603f889d00ae2244443886d069610b445a405780ae21b4443872f1169015e03f82db00ae02d4405893f163e0d141ad835d17d60a4c31489f5003200bc0e4853b0e6632ec4fb40b580ae03044a98b1f0182286c2b3805712a6213c05a85c100fe0b6c1a2835b06ba2fac1498629003200bc29d8e6b1439030605a80570182255439788c68183089c19d81d105b601fc58f8beb049e15d41a2835b06ba0dcc666827b0c52011c00c802f0a76287a05ac05700fe0b6c0f9892f12e6093c2ba899706e6011a02bc07f00ae07cc4b9804f0b7a265a02bc0b50ad6170435c869f00fe030402b8ed0818301fc4fa40b580fe1cbc0bd88fc813707ec2d7408d8392265a03fc07f062a04d4046815d0fb6026c06081730169030600388b310da11d403a8113218e297a05ac007016a01d452f8f370ff5) (q (ReplayFast.packedGroup 6 0x46010812d000a0c5401a856b0ace004449c8565000a173c01085ed04c607bc4a68057064a1f5403240118aca3e7c01085690ace01e413180570ace00442424079800a0c54010807900ae11dc5e986d90d0a0ba417682d303ea26944ed866480f3001418a89b8806b0254010402d800a173c04e8184804f00142e7847b076a02b417881191bd1004623d81cf000a173c0b5822f17ee309a002c7570022008400280270ace00b40b880a7006701c4435402d800a009c2b38011004202cc41f886e804f00144908011000a21c448d8021025e00440134005806a02f40168005004207ec019807900f605c4010809502060f0c0f0847700ae084a03dc747002204d40894079804217044ee8edb0d061a143799051141602cc0b8808f09d500ce01081fb00222082016c011004203440fd8821004203440fd8011005a01e45b98135006601ea03cc02103f605744e2802103f617b416a82630e0203541e180db142100b60ae802d0dde19f4368802110760ba47c589be805b05c40fa83390e8e14dc2f684eb071e0acc01085c109b2314c2b280791f66015c4a684f70059036e02b860681a300d405ec011026a2f7c766807a806b0044010872f104100162f68a81000a2c6c2d0833f15660e12002c47b000a109c2158a810fb6249401a863b070a0044557820902da198c05e4035802211ec0028427124a1f6c20d842b06462a04071845908b642bc01a8ab3017b14dc1d48011155e082409c8cad0ff6012443d812110ed0016540847b002217b405e81050906038c0688b1b000a1f6a068c33f0bf10016082848308f600142a540bd88f602f455982f5067e15dc0688324817b1d5c2f688ed1642036c0088135017a198206dc011094e019a068ca8108f6004420e80571662059c1d080c6818734a4693818b154901ee03a8a5e80db11cc80a405f82c6123c7bb401181b611ec1a085ed071e036c0088e2500be02b45718cd9029631541da81bc80bf0d042f6838f0022389402f807515c5017e1a085ed071e036c00882771c4a07d415980210ba21b7c29b83b5027a01d401281310946129c28b807b212e2d6c0b28be28023036c1da85ed0ba214dc1a0838f00da036c23d8389054605dc1b580250946129c0e48f97202e3cec5378011015a08f2008c00b00be11ec19082f30bea01d414d8a9300221922036c0330bda0d041c4838f054639a406d83410bda0e3c03683b5004a008425180c305e201d406888991fa9072623d9097037b129c01240f3840a01341138c5681b717b42e88537216e0d0426a8a8f06fe0e241c782a3068a008478c82cb1e1a2acc2bf81e902a6049c1c68635004a040c25384a311321e4c0c3823c81a30ed46938aa500ea0bc2061c2051a4e334c6d78b171b61018e0318350814f159c0f8402183e605c4010409194be062460040218042237401088d7011a070c0904021812200843ed84a500ea070c5bf8b0d150211ec33b8a6b161e17b406d80a71041008604885cf00ea07cc252802115ca030c5714007800e307435b40c388f6023c0f940219e6e2fdc6618ecd218e00cc7b581bd00421e92053c74700ea07cc09a823b14d62bec079806309b2015a048c1c303920d042f68021047a09040e48021047a0d0406180750bda1f6c3a38787202e1bac194853106f61c5c0488b110bc60e845874021868217b479b8bf70042330c7668a8f18de431c71d8081106606642ed813d014e006c00e80cf01a21e1442a87d8818707241a085ed04623cdc6618ecd151e431c1c780a70b9e030c45d423183920d042f68231047a08fc120c5cf071e2acc17b847a847f3e5c11f8465154d08fe46b808d11b908f630f89ef0b9e0f3a118c231212d08ce26c81328463173c3c341c983e6072411985cf026a08c41fe8787047608fc0e6823d02d60a2a11fc16b10c508f652b817305ad08ee2e7847b0852109c0324231862a173c0f98f3719863b348638e3b0102006c067821f046207344398863046b05ac0614231826a08c41458bd4846704d42f685d1212e431c0dc8112839304d40e485ed212e330c476422f80ea05ac58641c9867e04d40e483fd1e6e330c76680728393173c8638787038704640b588dc8253135c26c84af027a216c06b40f382d6041c0b880f305721e944928821076a11ec0948de881e7041c0b887db00ca159409a81c909ae01d43c38b0d0162128423d841f03860032032c5ed06f20e04079822f02d60192117c381026a3e7c11780f2830b01d40b58a6a81e73ecc7cf81350fb60a2c11987d301e621ac4318701011a21c2079c76f030a2324079831e830b07345ec8a5702e606140c18bcf17aa2f4423d849f0946106c5eb84d901ad08ce14581350fb6040c43288f111a207342248bd914ae05cc1c1422f847608142aa8e2e844f13641e142159fe611ea0f3cd3f155a05cc69d41d982e605d457f41d39be6062c58640b783b2079c05b821502e6074c54542159bc612d465140b7830a05fc05b41e783ce06140bf8af883cf2c2c0b98de683b3070c45c818703b1031e0f380c681bb063456f80a5831a08546de407d80fa17b40ae810308ee35bc2b281ee80fb27e403e81031ade0d240f08867158d01f64fc85bf10ae0b6c0528ac712ae1c9c2e987211c7a0aec12285ff0d4e380c36d85ab06ee0d1403e81512155029616d89f90b7e) (ReplayFast.packedGroup 6 0x14dc54c818901fd0006001838d007e173c0018bf7000206e40d94001807e012c2e7804100062fdc24f84a7006a0ca40f38097000100d617c8294800300fc2e7800317ee0ca40f38135036200d400080b705e2059404690b7100223dc0be80e8816f000c5fb8af718ca052c6754041800606f4064803f000606c40de8bf70b9e128c7cb849f07aa038c86c80e1094e216c0258135022e16dc18980ed067a058405b81910bc215940204117807e2fdc7cb813500960f5407190d9022e3f345f182c103ce099404b82f1012604a46f341bd807e2fdc2e781b9071a06ca0dcc1d903a506ce57b8de90306377a0d8c5cd007d0016002821a80ab001402a4015800a00520d3c00520110696002820c832f00140d840fd800a03f20c7c00503650476002811c805f0014017417d800a1e3203fc00500fd024e002809282f7001444d4179800a2c1a0b6c005147905a600283c882cf00144964165800a2bca0aec00516ad055e00288e2829f00147834147800a1e5209cc00513d904de00287ba826300143a9412f800a0a82091c0050f89048600287c2822b00141934113800a0c02088c0050ccd043e0028f9a8213001448040a1800a0282081c00513d503d6002896e81db00141b240e5800a0d8206dc00513f1034e002835e81a300144bc40cb800a234a05ec00512ed029e00282c88117001447f407b800a240a029c0051251010601a80950001004e0cb82790bc1000e03d801300062fe40208c1502e6330c53440418026000c5fc826b094e0ff2009c5371836075c0ba8c6f1829000e065800500062f940208c1500b20e6c009803f1d62149424f899f062d01060b98ecd14d1000e0028237000630540b98a6917aa199c045878c800708dc0658eb1017a14ac0298bed0006076c02080a68197163c61440bd87360eea053c0290245010602082610ca6193408c820080030004059404b800a0c5a000c0050096028400680a70ace1cbc00088e6814f012c0068005014226fc48d85c50696000416686210ad2135c0728a0a80f300844574077804221aa025c00505de02840ea8ac5160a1bdc35390011c7200ce0028011118900360f980b9001a07cc025800503e600fc01a85cf0066234c1178f371d9a330c05e8881011608d44944033807e173c0f98077001a00d41a481d5160a1bbc37b86dd0d4e029c03c88d11de600cc493407985b642ac0a98d6502a1003601a81f3007e01e417f80b1000a00fc17f836706c20c6479782b1055a0a2435a81c112ce032c2528133001a176c2ef8aa10669032e26c8169195e33fc6128d671b06069c0bc810f03be18da03cc005068a00d40f980790196034456280a081a3001407683fd01a2075479b8ecd198609f449483bd028e0e1a068c00507fa054c27886ef0dba35940a890770101032e002803503e601c405e8881113e029e5ea828b02d6187a03cc079068a00d405381f2817b07340958bd4814f00141fe83c91e6e2f54640817d0c0203f203cc035188a0ff201ac00503e6049c05381f300f20d1409a812714f604f401a8133001a135c275821d0e7102e600280a103aa235c05f899080f3001409381f300f229ec053c0a111ae075403a850480f3001401f807705de04d40bb812703e600d42e7804b00f214140ea88d317ee08ba03cc079069207545828c810de2055c0a74079800a01e2025c00519c6012c0ea8aef00f301d44694035826a04f40f9818f01a604541e386df20ca00fc2e685e10aca00d400281d511a601d403c8aad15ee140c4bb4097812e35a411c8237157e3af41824097845a08ac1148b0d1d7a3672025c04b19c501e603c803e80f7044c61340798b9e2c3203bc005062e00fa038c0211109019659a801680c33e5c1ea403f99b200fc571814d13de301401b81bc807f3cdc5c58cd917ee31bc7668081198630146d78d2b019e36340dc803f16fe129c252861105de36e46e284a11d6a3b241c9844f07a2069428590d90015015e03a816b15cd013e07a85370b9e03fc54c818b19a5011e059808d016607cc0838700807711ec05c861e806b28c463f402d80ea06142e78a5e80430014010802d006a26fc01d83450fae2c7c4c889511042044201dc00501423b7434e86a50d4e380c37980b303a200ec06585eb0b1613ba01dc08f1416144c8284035800a02841a5905b1dba1a9437980b303a2023c09b8a0a805b008448d402782e22b12010c0b3000a02840e885bd004e00842b38fb0804f001405081d10b7a011c2b380bf009e1a9c1cf8377068a436c58f87ec8043001405081d10b7a256c30c80470ace05ec72286a70c8e19d41cf893706ee26841a282b3049e025a008c005068a02843f68b1f11cd001601a8027002200840028b73067e0dfc2bb8135104200b2010c027004207ec002c02702d600440598171000a173c03a803b1a7e431c558403b804e05ac00880b302e2001418a85cf06523b84766822f150200ea01ac027002202cc00285cf004200d450581fb0a8a05c423d822f1d9a34fa01ac027006a151400880b308e600142e7847b076a042201ac011016611cc2b48027000a0c542e78021137e01dc038847b12a222bc019c08b045d009e008891b004e00cc14580111236159c01085ed216e0dfc47880350ed100ce00880b31236159c0108d6f11e217b40b88027216e00ca01ac0610041))) (q (q (ReplayFast.packedGroup 6 0x6e27b8fcc8007003c00280090006174406e85d70bb2006c00e84a7061e3eec16f852f02da408a00ec3030529006e0018005093e0372009c00f09423d52001c03f0026001484b84a7094a0244033800280270024002838d004a127c1c680250a36148c2e4803f001e435c051801b05ee02b40098dee803705c4026401988f60ee454090b701d900160028f37198631bc8638bf7007e20cc0148bff17ea020c01a80c8801704d4044400580161d3c044800b08d201ac2de81190ace001c0598c7f0ace0284059807100860012003c08d000d002e01f813502e207cc059810701d2011a004c00f0012002c7578e25048e04142a68353007e43140b881071671002e01b801914be00c401b800f0032297c177800b094e128c42d8a7115ca2b8402e810d036e04fc2258ea500360bd41dc858915a22a4c01e8ae8803700dc00780090032002c00d8add05de297c2538a71021a128c57281b7027e188c35d885b15c21c6401f401b87363f1a005c00900160094557801a801700dc00c8a5f08f62a4c26a800b15ba106c215805f1c11002e01b8a930772006423d87fd0a2a2b4407b858915d20a4456f8451003a00240ba8ae70b9233dc85b800b018a043c40a802f15b606ac2c1401d803200240078125003611ec0cc84d5020210ac2408e27018e0ee40aa401b804a0ed402c820914fe082a00cc00f001200645f14009806e007400d8adf0a96174457380dd0bae17640ba847b03422b74549817b0856005c004819e8063041c596817115d217bc01f4029820e11ec01c803f025a01b200dc54b1e6e17442eb85d900ca04d40188029181220840838b2d02e2006c08d808d0029007601b84a3093e129c007882b1f9a012404c8e1b001e0bbc03083d5003a0e4471d8add14e22b9452f804500ba06dc086813f0c46021c0ed81dd001633f45644049954a0264107403780ea00dc0248f431f2e129c5d74049806e00fc0c3805b001e128c6d884a7189e127c226814900920b6c049405b806e129c04f403780de01ac02d818b031200fc042814d006e03540f285c9026a11ec17b90b7012607540508137184500de007847b0856106c213809f094a050c0a0803700be066c6018c0702de2ef204fc06b071a425a02fc00f094a050c01b819b002e017c0cc408580d6013c23d841b084e0e3484b8bcb094a041c66d84d90335017e85b805e80b7016c252815880b7003c7ba8dbb00d602d46df8b4919aa02c46d582f100b60294160814d03c9016e0b98dbd0b9206b4078806b029a071c09a901702ee016c20482f7216e027c306808505120a5c12a8d70816b01ac2f7802501630e34600814d19a902965c2818b170d026600780e302f228e2033c14d1132041a018c28100cd006e0b8857b007e0ee42c48cde801f006c05284a7094a12840588031013200fc0128037085e2abc10483b5028a037c066814f108e080c0018def036a044400781988133029401885c9003612842538a81077211ec0a38145108e2abc770804f1bde030c088804185ee05f2018c01b094e029401880cd15020102018c01b0ba2176404c85d7016219dc0ce8030815f06d40af40a596fe006a04cc1c1023a0392044c12f152101060c6803f03260294020407b8dde40042cb8b0480cf05ec5e5404989ae012426c81350266019c7b58337095d015623d8088808f04bc5e540318062038441081191b4d00e623d8ffb007d00c609a8c09031e2f2a011c0a7040a0f0c0d38d18803700c40f9801b11d60b540238920803700c40118cc301023b3471d8bf7019e006c10f81071ee5008e03d802301ce0264053801301762002009c0a70686095c01f807500aa015c84b8a7115260efc02e81a901f2009456e85230a3e002c2fa84470536021430680390026292204cc07b007e00c407380af013201d456880b5019102be10283c3038901ee01880e708f6051c86384d5012e013610283c3009900c6018807b057a05c401f8147218e01d456840978aee182a01ac47b006901ee0b8803f07722a040a380b70062039c86381d51526332c15d807b0b9242dc17b80d3117e06bc45e407ba18e425c62c8173071a298a02ac5d70bb2172454780568063039c0b8803f218e11ec01885c900ae316408c81088063425c17b832902260132011c0e70062008a024c2330251008e23d803f0206002c3258f5b217a008c08b403181ce012401881f311d6248c014808b0af607f412f866d126a2322024c0e7006205c401f8147032e01241dc82250b12002c02a85c9216e0bdc0ab90ad00f6361202ac0ff03d63162024c4d50ae6025a018c0ff01ce00c485b80230b921dec02a8357148e05741ea403181ce135407f80e5015e18247ad82251eb2088c3d480cf01c60864018848307aa048c09080250302012421882170b9217840ca9096815f135409882f7015e15dc2e4877b00aa291c8784131814e152c1ab4117807e05c40988818820702d405b81710422284a07fc54b1e6e039c5fb80170ba103ee09a828b02222f2a074c08d0ace1a62073c0e7020e05c401f90c700cd039e09a8bcb025e00540468bff18de019a070c0e7069603f409580a081ab36cc6d5818315b901ee01788cd057601ea04bce1d012d032648982bd020502de056847b007d025e22b885b0429020e06a80fb016501066d5808315bd00d60b8803e8007) (ReplayFast.packedGroup 5 0xf4013807502d600b45fb8a9c804f00a446883490052009c0f9403d805207540f940399b9e0e346084037814e00a40f981710002431c01981d5000e333c51685951fd100ce02980cb057200ca014c029014200dc04a8051103a1bbc3998fa7011e04e201bc02901161cbc06d402d857a05ac0168cc317f500ce03a816b021500a601480b300a21a7c04a85670ad600cc0e58207001e01f40594033844238e446440298052075401c90011cb238e401b80328073075435286f302e213c201bc36900a201ea01ac99d017e0342018ccf31a0605d4676402f83aa1c7c582402b871a31bc535402985de003a001c5cd0005009609d800280470bec00140218b9e000a00fc2ff0005006e050801b1fd100760a981ed02a1006e58080a08033026c095834901f9005e70a801588e603d2009cf370bb61774543400f8096000a005c07700e21cbc03c400785760af445d4005826a095c0028007014e0aec007800b0041003e102886117b9002e2b581cb1b3240ba003c00504ae04d4003800b03ee08140538bc3034a2f72005c135000a001c12b8111000602842e78bd9005605cc0898dd0801331bc60b40078006032c0b485cf02d62f62002c28b0572095c0538e41104203bc2a2885d02cd000e0018005001214dc09a80fb001600b403a8567020e2a4c0b8800700290026001800500ae03ea001c003001e001400480130032008c0a3847b09aa006c183801d0b6a13e428e85290ba2176400f81e3028213ec08f8a4d002e05f40614023801e006c183801d0a3a14a406e401d83f2003a00dc00f00d2129c29a40198026000c0028009001e0c3416f909f062217d484b90650f26006462c817302fe163c01f807f15a100662e4852321ae009402780c3008211ea00bc0ab00e5004e00c801b0012003c001801308b6120c23d8a8109ee040426a8e9b0ae603ac00b819f20ca058c0ad843a803700642348579000a00242ec83430ba2029c10285370a4237bc3b788cb1afd006601f8019068605c4011401980060014007801b00320c44185906920be129416e84a7004a02bc551832d1325006600480050a42006200dc009001e000c00d81bf03760c44186852b1419006e004800f000a000c009801b0b921464290851f0d660c44834802502c6129455180d70bc2108c02a401b8006002400d89e5001d006e0048005003314ac06e4013801e0b6c3e8852703f1000e004800307722a0400c80ed0b92006c2da8013093e14b2009c0030012003c00981470612006400f85d907722a04076847b09aa001422d80c1015204040cf80d901e6054200dc01b001d004e004800307722a04076800f0026)) (q (ReplayFast.packedGroup 4 0x1ff4003400383e602e40018009002a07cc00081270026008c0b8816b001a431c3c34015a09a032a009c00903e6000c00981330b7613dc01a853f0af6186c00a808f12ca03d200ac71b09d9004e0f984d9183e1bbc37686d11c063bd474183a9006a13dc2dd849d093e00c2004c1f3000a000c1a282db003a42aa002c003068a00040388005163e0062003c0a70065000e00081f3000601c4145812b01fa0af40b8802e800707cc003800902e2000c00684d508f500263b78a550195001e1a1800103e6049c00380090c421ce4006813d0266135c06b8481034500260b881f2800f170c00385a303e6135c26c813d03360d0c000800f03e6049c3fe81a31e6e1204012800d0b32164c00b4007800207cc093800703aa1ff4050801501ea07fc1d980bc800f07cc27686ed0dee380c35385eb0af2001c06587fd02d600ea003c37520ce0af44688e8b11bd001600287a48007029c000812700ea05ac0018033000e2b62001cf3718de004c547808109b6066408a80631b9d000601480370002002403a816b0056000c0318c1717ee2bea001c33b0aee02740c28003108604d2004c00f03861dfc46b800f11ba023401c801f004e2fdc0044027804a0e345534001805200dc01380a1019601d40f981710002141453d847b028e05a409e8096804f) (ReplayFast.packedGroup 2 0x210002000c09680a1020e075400785c1024e00140058007057a1cbc7f485690ffa282a003c2ef0142246c2b38011073d00160008003025a028408381d50b82006c2b5856712a1000e00781f30002049c002800303aa05c4006847b218e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24602 : (runProg 6 (evenMask 217) (s24602,get4 s24602 0) p24602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4422 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R (R Z5657 u100 100) u114 114),Z887,Z887⟩,⟨Z1908,(R Z7130 u28 28),Z1908,Z1908⟩,Z3337⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4939 u90 90),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1125,Z6766,Z1125,Z1125⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7302 u80 80),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3568⟩,⟨⟨(R u71 Z364 71),(R (R Z5121 u84 84) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6867,Z1375,Z1375⟩,⟨Z2563,(R Z7481 u80 80),Z2563,Z2563⟩,Z3782⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1643,Z6986,Z1643,Z1643⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7676,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4484 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z6109 u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z7161,Z1954,Z1954⟩,Z3390⟩,⟨⟨Z270,Z4986,Z270,Z270⟩,⟨(R u71 Z1161 71),Z6794,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7365,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5172 u84 84) u112 112) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2646,Z7517,Z2646,Z2646⟩,Z3873⟩,⟨⟨Z703,(R Z5421 u106 106),Z703,Z703⟩,⟨(R u65 Z1695 65),Z7026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7734 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4559 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z6717,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z7206,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3454⟩,⟨⟨(R u7 Z310 7),(R Z5060 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1203,Z6815,Z1203,Z1203⟩,⟨Z2334,(R (R Z7413 u28 28) u80 80),Z2334,Z2334⟩,Z3671⟩,⟨⟨(R u107 Z535 107),(R Z5240 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1542 126),Z6920,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2676,Z7564,Z2676,Z2676⟩,Z4055⟩,⟨⟨(R u71 Z748 71),(R Z5481 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z7062,Z1765,Z1765⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z6739,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z7263,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3517⟩,⟨⟨(R u71 Z331 71),(R Z5088 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z6842 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2423 u43 43),(R Z7455 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3738⟩,⟨⟨Z628,(R Z5327 u90 90),Z628,Z628⟩,⟨(R Z1601 u127 127),Z6953,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7603,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4092⟩,⟨⟨(R u1 Z828 1),(R (R Z5566 u112 112) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z7086,Z1828,Z1828⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7801,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4439,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5709 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R Z7135 u28 28),Z1924,Z1924⟩,Z3353⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4945 u90 90) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z6773,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z7322 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3575⟩,⟨⟨(R Z386 u80 80),(R (R Z5130 u84 84) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1384,Z6873,Z1384,Z1384⟩,⟨Z2586,Z7495,Z2586,Z2586⟩,Z3826⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5366 u90 90) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1655 u80 80),(R Z6995 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7690 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4152 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4492 u100 100) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z6269,Z971,Z971⟩,⟨Z1962,Z7166,Z1962,Z1962⟩,Z3428⟩,⟨⟨Z289,(R Z5002 u106 106),Z289,Z289⟩,⟨(R u71 Z1169 71),Z6799,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2226 107),Z7383,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3620⟩,⟨⟨(R u12 Z452 12),(R Z5195 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1485,Z6895,Z1485,Z1485⟩,⟨Z2655,(R Z7524 u28 28),Z2655,Z2655⟩,Z3877⟩,⟨⟨(R u7 Z710 7),(R Z5431 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z7038 u80 80),Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z7740 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4571 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),(R Z6721 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),Z7232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3469⟩,⟨⟨(R u71 Z318 71),(R (R Z5066 u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6819 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z7428 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3690⟩,⟨⟨(R u12 Z548 12),(R (R Z5252 u100 100) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u63 Z1557 63),Z6926,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u56 Z2685 56),Z7582,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4063⟩,⟨⟨Z762,(R Z5511 u106 106),Z762,Z762⟩,⟨(R Z1787 u43 43),(R Z7071 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7769,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4909 u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1099,Z6743,Z1099,Z1099⟩,⟨Z2030,Z7272,Z2030,Z2030⟩,Z3524⟩,⟨⟨(R u7 Z335 7),(R Z5094 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6847 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,(R Z7462 u80 80),Z2463,Z2463⟩,Z3754⟩,⟨⟨Z635,(R Z5332 u90 90),Z635,Z635⟩,⟨(R Z1605 u127 127),Z6964,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7625,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4100 u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5593 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z7097 u28 28),Z1837,Z1837⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7810,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4448 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z5732 u112 112) u114 114),Z926,Z926⟩,⟨Z1937,Z7143,Z1937,Z1937⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4958,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6780 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R (R Z5138 u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u123 123),Z6883,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2623,Z7501,Z2623,Z2623⟩,Z3830⟩,⟨⟨Z685,(R (R (R Z5376 u90 90) u106 106) u114 114),Z685,Z685⟩,⟨Z1659,Z7004,Z1659,Z1659⟩,⟨(R u56 Z2888 56),Z7697,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4523,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z6329 u80 80),Z977,Z977⟩,⟨Z1969,(R (R Z7192 u28 28) u80 80),Z1969,Z1969⟩,Z3439⟩,⟨⟨Z294,(R Z5016 u106 106),Z294,Z294⟩,⟨(R u71 Z1175 71),Z6804,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z7390,Z2295,Z2295⟩,Z3647⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5201 u90 90) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),Z6900,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2663 u123 123),Z7531,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3881⟩,⟨⟨(R u7 Z719 7),(R Z5437 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z7047,Z1726,Z1726⟩,⟨(R u57 Z2947 57),(R Z7745 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4627 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),Z6729,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),(R Z7250 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3498⟩,⟨⟨(R u71 Z322 71),(R (R Z5074 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6829 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3708⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5271 u106 106) u114 114),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1574,(R (R Z6936 u28 28) u80 80),Z1574,Z1574⟩,⟨(R u117 Z2755 117),(R Z7589 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4071⟩,⟨⟨Z774,Z5516,Z774,Z774⟩,⟨(R Z1791 u43 43),(R Z7075 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u124 (R (R Z3119 u122 122) u123 123) 124),Z7776,(R u124 (R (R Z3119 u122 122) u123 123) 124),(R u124 (R (R Z3119 u122 122) u123 123) 124)⟩,(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4915 u84 84) u114 114),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1105,(R Z6754 u28 28),Z1105,Z1105⟩,⟨(R u56 Z2042 56),Z7281,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3533⟩,⟨⟨(R u7 Z339 7),(R (R Z5105 u84 84) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6854,Z1358,Z1358⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7468 u80 80),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z649,(R (R Z5342 u90 90) u106 106),Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2792 62),(R Z7645 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5611 u106 106) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),(R Z7108 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3319,Z7822,Z3319,Z3319⟩,(R Z4381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4474 u100 100) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z5769 u106 106) u112 112),Z942,Z942⟩,⟨(R Z1950 u46 46),Z7152,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3384⟩,⟨⟨Z263,(R Z4972 u112 112),Z263,Z263⟩,⟨(R u7 Z1146 7),(R Z6787 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),(R Z7355 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3610⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6887,Z1447,Z1447⟩,⟨Z2640,(R Z7512 u28 28),Z2640,Z2640⟩,Z3854⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5397 u90 90) u112 112) u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),Z7021,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2897 56),Z7712,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4531 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z6577,Z986,Z986⟩,⟨Z1974,(R Z7200 u80 80),Z1974,Z1974⟩,Z3447⟩,⟨⟨(R u7 Z302 7),(R Z5037 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1195 56),Z6809,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7401 u28 28) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5216 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),Z6906,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u56 Z2667 56),Z7537,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3885⟩,⟨⟨(R u7 Z725 7),(R Z5458 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7054,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2963 121),(R Z7749 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4651 u112 112) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z6734,Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z7255 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3505⟩,⟨⟨(R u71 Z327 71),(R (R Z5080 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z6837,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2404 63),(R (R Z7448 u28 28) u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3715⟩,⟨⟨Z621,(R (R Z5315 u90 90) u100 100),Z621,Z621⟩,⟨Z1585,Z6946,Z1585,Z1585⟩,⟨(R u117 Z2764 117),(R Z7594 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4079⟩,⟨⟨Z811,(R Z5536 u114 114),Z811,Z811⟩,⟨Z1821,(R Z7080 u80 80),Z1821,Z1821⟩,⟨(R u126 Z3203 126),Z7784,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4316⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4930 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,Z6759,Z1118,Z1118⟩,⟨Z2052,(R Z7295 u80 80),Z2052,Z2052⟩,Z3547⟩,⟨⟨(R u7 Z343 7),(R (R Z5115 u84 84) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,Z6860,Z1369,Z1369⟩,⟨(R u121 Z2547 121),(R Z7476 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z653,(R Z5347 u90 90),Z653,Z653⟩,⟨Z1633,Z6979,Z1633,Z1633⟩,⟨Z2825,Z7654,Z2825,Z2825⟩,(R Z4139 u84 84)⟩,⟨⟨Z877,(R (R Z5632 u112 112) u114 114),Z877,Z877⟩,⟨(R u117 Z1900 117),Z7123,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3328,Z7841,Z3328,Z3328⟩,(R Z4399 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4423 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5666 u100 100) u106 106) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R Z7131 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3341⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4940 u90 90) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1126,(R Z6769 u28 28),Z1126,Z1126⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7309,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z5122 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z6869,Z1378,Z1378⟩,⟨Z2576,(R Z7486 u80 80),Z2576,Z2576⟩,Z3784⟩,⟨⟨(R Z674 u46 46),(R (R (R Z5357 u90 90) u100 100) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1650,(R Z6992 u28 28),Z1650,Z1650⟩,⟨(R u63 Z2842 63),Z7679,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4486 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z6145,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,Z7162,Z1956,Z1956⟩,Z3424⟩,⟨⟨Z271,(R (R Z4992 u100 100) u106 106),Z271,Z271⟩,⟨(R u71 Z1163 71),Z6795,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7372,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3617⟩,⟨⟨(R u65 Z431 65),(R (R Z5173 u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6892,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2649,Z7520,Z2649,Z2649⟩,Z3874⟩,⟨⟨(R Z704 u80 80),(R Z5424 u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1698 65),Z7029,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2933 57),(R Z7735 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4560 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),Z6718,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R Z7217 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3455⟩,⟨⟨(R u7 Z315 7),(R (R Z5061 u84 84) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z6816,Z1210,Z1210⟩,⟨Z2336,(R Z7417 u80 80),Z2336,Z2336⟩,Z3675⟩,⟨⟨(R u107 Z538 107),(R Z5241 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1546 126),(R Z6922 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2678 56),(R Z7568 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4056⟩,⟨⟨(R u71 Z749 71),(R Z5482 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,(R Z7068 u80 80),Z1766,Z1766⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7756 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,Z6740,Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z7266,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3519⟩,⟨⟨(R u71 Z332 71),(R Z5089 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z6843 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2438 107),(R Z7456 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3739⟩,⟨⟨Z629,(R (R Z5328 u90 90) u100 100),Z629,Z629⟩,⟨(R Z1602 u127 127),Z6957,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7612,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4095 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5587 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z7089,Z1830,Z1830⟩,⟨(R u63 Z3231 63),Z7803,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4440,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5711 u106 106) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1925,(R Z7136 u28 28),Z1925,Z1925⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4946 u90 90) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z6774,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7326,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3589⟩,⟨⟨Z387,(R (R (R Z5131 u84 84) u100 100) u112 112),Z387,Z387⟩,⟨(R Z1389 u123 123),Z6875,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2613,Z7496,Z2613,Z2613⟩,Z3827⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5367 u90 90) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1656 u80 80),(R Z6996 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2881 56),(R Z7691 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4496 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z6273,Z973,Z973⟩,⟨Z1963,Z7174,Z1963,Z1963⟩,Z3433⟩,⟨⟨Z290,(R Z5013 u106 106),Z290,Z290⟩,⟨(R u71 Z1171 71),Z6800,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z7385,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3642⟩,⟨⟨(R u12 Z453 12),(R (R Z5196 u90 90) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1487,Z6896,Z1487,Z1487⟩,⟨Z2658,(R Z7526 u28 28),Z2658,Z2658⟩,Z3878⟩,⟨⟨(R u7 Z713 7),(R Z5433 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1713,Z7040,Z1713,Z1713⟩,⟨(R u57 Z2941 57),(R Z7741 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4621 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z6722,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z7242,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3472⟩,⟨⟨(R u71 Z319 71),(R (R Z5067 u84 84) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6820,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R (R Z7434 u28 28) u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3691⟩,⟨⟨(R u12 Z551 12),(R Z5261 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u63 Z1560 63),Z6929,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),Z7583,(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120)⟩,Z4064⟩,⟨⟨(R u12 Z770 12),Z5513,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,(R (R Z7072 u28 28) u80 80),Z1788,Z1788⟩,⟨(R u124 Z3115 124),Z7770,(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4911 u84 84) u106 106),Z141,Z141⟩,⟨(R Z1100 u30 30),Z6746,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2031,Z7276,Z2031,Z2031⟩,Z3528⟩,⟨⟨(R u7 Z336 7),(R (R Z5095 u84 84) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),Z6849,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7463 u80 80),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z641,(R (R Z5333 u90 90) u112 112),Z641,Z641⟩,⟨Z1606,Z6965,Z1606,Z1606⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7630,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4103⟩,⟨⟨(R u65 Z849 65),(R Z5601 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1844 u44 44),Z7101,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7815,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5733 u112 112),Z938,Z938⟩,⟨(R Z1946 u46 46),Z7145,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3376⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4966,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z6783 u28 28) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7347,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R (R Z5141 u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u123 123),Z6884,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2632,(R Z7502 u28 28),Z2632,Z2632⟩,Z3831⟩,⟨⟨Z687,(R (R Z5377 u90 90) u106 106),Z687,Z687⟩,⟨(R u1 Z1663 1),Z7007,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2890 56),Z7699,(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z6509,Z980,Z980⟩,⟨Z1971,(R Z7194 u80 80),Z1971,Z1971⟩,Z3443⟩,⟨⟨Z295,(R Z5029 u112 112),Z295,Z295⟩,⟨Z1182,Z6806,Z1182,Z1182⟩,⟨Z2308,Z7391,Z2308,Z2308⟩,Z3649⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5208,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1497 u125 125),Z6901,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2664 u123 123),Z7532,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3882⟩,⟨⟨(R u7 Z720 7),Z5438,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z7048,Z1729,Z1729⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7746 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4628 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),Z6731,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),(R Z7251 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3500⟩,⟨⟨(R u71 Z324 71),(R (R Z5075 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z6830,Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710⟩,⟨⟨Z599,(R Z5285 u112 112),Z599,Z599⟩,⟨Z1580,(R Z6937 u80 80),Z1580,Z1580⟩,⟨(R u117 Z2757 117),(R Z7590 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4072⟩,⟨⟨(R u12 Z775 12),(R Z5521 u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u107 Z1808 107),(R Z7076 u80 80),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7777,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R (R Z4292 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4921 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1108,Z6756,Z1108,Z1108⟩,⟨(R u56 Z2044 56),Z7282,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3534⟩,⟨⟨(R u7 Z340 7),(R Z5107 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z6856,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,(R Z7471 u80 80),Z2507,Z2507⟩,Z3762⟩,⟨⟨Z650,(R Z5344 u90 90),Z650,Z650⟩,⟨(R (R Z1630 u30 30) u64 64),Z6975,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7646 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5625 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u53 53),Z7112,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3321,Z7825,Z3321,Z3321⟩,(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4475 u100 100) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5817 u112 112) u114 114),Z943,Z943⟩,⟨Z1951,Z7153,Z1951,Z1951⟩,Z3385⟩,⟨⟨Z267,(R Z4981 u106 106),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z6788 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7356 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5151 u84 84) u106 106) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,⟨Z2642,Z7513,Z2642,Z2642⟩,Z3861⟩,⟨⟨(R Z700 u80 80),(R (R Z5398 u90 90) u112 112),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1689 65),Z7022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7720,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4532 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z6713,Z989,Z989⟩,⟨Z1975,Z7203,Z1975,Z1975⟩,Z3449⟩,⟨⟨(R u7 Z307 7),(R (R Z5057 u84 84) u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u56 Z1197 56),Z6811,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7405 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5222,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R Z6907 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2670,Z7541,Z2670,Z2670⟩,Z3886⟩,⟨⟨(R u71 Z742 71),(R Z5465 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z7056,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7751 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4655 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z6735,Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z7256 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3506⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R Z6839 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 Z2409 63),(R (R Z7450 u28 28) u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3733⟩,⟨⟨Z623,(R (R Z5317 u90 90) u106 106),Z623,Z623⟩,⟨Z1590,Z6948,Z1590,Z1590⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7595 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5544 u106 106) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z7083,Z1822,Z1822⟩,⟨(R u126 Z3207 126),Z7789,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4931 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1121,Z6761,Z1121,Z1121⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z7297 u28 28) u80 80),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3563⟩,⟨⟨(R u7 Z344 7),(R (R Z5117 u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,Z6861,Z1370,Z1370⟩,⟨(R u121 Z2548 121),(R Z7477 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z654,(R (R Z5352 u90 90) u100 100),Z654,Z654⟩,⟨Z1637,Z6980,Z1637,Z1637⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7667,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4140 u84 84)⟩,⟨⟨Z879,(R Z5633 u112 112),Z879,Z879⟩,⟨Z1902,Z7126,Z1902,Z1902⟩,⟨Z3331,Z7846,Z3331,Z3331⟩,(R Z4400 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5681 u100 100) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1914 117),(R Z7132 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3351⟩,⟨⟨Z194,(R (R Z4942 u90 90) u106 106),Z194,Z194⟩,⟨Z1127,Z6771,Z1127,Z1127⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7310 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R (R Z5127 u84 84) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,Z6871,Z1379,Z1379⟩,⟨Z2581,Z7490,Z2581,Z2581⟩,Z3787⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5358 u90 90) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1653 u80 80),(R Z6993 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u117 Z2863 117),(R Z7688 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4488 u100 100) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z6209,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z7164,Z1957,Z1957⟩,Z3425⟩,⟨⟨Z287,(R (R Z4995 u100 100) u112 112),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z6796 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7375,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3618⟩,⟨⟨Z436,(R (R Z5178 u84 84) u114 114),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),Z6893,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2651,(R Z7522 u28 28),Z2651,Z2651⟩,Z3875⟩,⟨⟨Z705,(R Z5425 u114 114),Z705,Z705⟩,⟨(R u65 Z1703 65),Z7036,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2936 57),(R Z7736 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4563 u106 106) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1047 u53 53),Z6719,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1986 7),Z7221,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3456⟩,⟨⟨(R u7 Z316 7),(R (R Z5063 u84 84) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,Z6817,Z1222,Z1222⟩,⟨Z2339,(R Z7421 u80 80),Z2339,Z2339⟩,Z3677⟩,⟨⟨(R Z540 u76 76),Z5242,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,⟨(R u56 Z2679 56),Z7572,(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5488 u112 112) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z7069 u80 80),Z1768,Z1768⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7760 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,Z6741,Z1095,Z1095⟩,⟨(R u71 Z2022 71),Z7267,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3521⟩,⟨⟨(R u71 Z333 71),(R (R Z5090 u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1282 u90 90),(R Z6845 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2440 107),(R Z7459 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3741⟩,⟨⟨Z631,(R Z5329 u90 90),Z631,Z631⟩,⟨(R Z1603 u127 127),Z6959,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2772,Z7620,Z2772,Z2772⟩,(R Z4096 u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5590 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z7090,Z1831,Z1831⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7806,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4443 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5725 u112 112),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1928,Z7137,Z1928,Z1928⟩,Z3372⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z6777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7337,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u123 123),Z6876,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2619,Z7498,Z2619,Z2619⟩,Z3828⟩,⟨⟨Z683,(R (R Z5374 u90 90) u106 106),Z683,Z683⟩,⟨(R Z1657 u80 80),(R Z6998 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2884 56),(R Z7692 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4515 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R Z6305 u80 80),Z974,Z974⟩,⟨Z1965,Z7176,Z1965,Z1965⟩,Z3434⟩,⟨⟨Z291,(R (R Z5014 u106 106) u112 112),Z291,Z291⟩,⟨(R u71 Z1172 71),Z6801,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z7387,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3644⟩,⟨⟨(R u12 Z456 12),(R (R Z5198 u90 90) u106 106),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,⟨(R Z2660 u123 123),(R Z7528 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3879⟩,⟨⟨(R u7 Z714 7),Z5435,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z7041,Z1723,Z1723⟩,⟨(R u57 Z2945 57),(R Z7742 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4623 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),Z6724,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),(R Z7248 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3489⟩,⟨⟨(R u71 Z320 71),(R Z5068 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),Z6822,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2346 u125 125),(R Z7438 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3692⟩,⟨⟨(R u12 Z557 12),(R Z5262 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1562 63),Z6931,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u117 Z2746 117),Z7586,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4067⟩,⟨⟨(R u12 Z771 12),(R Z5514 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u43 43),(R Z7073 u80 80),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7771,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4913 u84 84),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1101 u30 30),Z6748,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2036 56),Z7278,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3530⟩,⟨⟨(R u7 Z337 7),(R Z5102 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6850,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7465 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3758⟩,⟨⟨Z646,(R (R Z5340 u90 90) u100 100),Z646,Z646⟩,⟨Z1614,Z6969,Z1614,Z1614⟩,⟨(R u62 Z2789 62),(R Z7633 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5602 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z7102,Z1871,Z1871⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7818,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩,(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5762 u106 106) u114 114),Z940,Z940⟩,⟨(R Z1948 u46 46),Z7147,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3378⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4969 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6785 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7348,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5142 u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1427 124),Z6885,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2633,Z7503,Z2633,Z2633⟩,Z3833⟩,⟨⟨Z695,(R (R Z5390 u90 90) u112 112),Z695,Z695⟩,⟨(R u1 Z1666 1),Z7016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2891 56),Z7700,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4527 u112 112),Z35,Z35⟩,⟨Z982,(R Z6545 u28 28),Z982,Z982⟩,⟨Z1972,(R Z7196 u80 80),Z1972,Z1972⟩,Z3445⟩,⟨⟨Z296,(R Z5030 u114 114),Z296,Z296⟩,⟨(R u56 Z1189 56),Z6807,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2310,(R Z7398 u80 80),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5209,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),Z6903,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2665 u123 123),Z7533,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3883⟩,⟨⟨(R u7 Z722 7),(R (R Z5448 u100 100) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z7051,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u121 Z2961 121),(R Z7747 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,Z6732,Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z7252 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3501⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z6832,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2394 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨Z609,(R Z5286 u114 114),Z609,Z609⟩,⟨Z1581,(R Z6940 u80 80),Z1581,Z1581⟩,⟨(R u117 Z2758 117),(R Z7591 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4075 u100 100)⟩,⟨⟨(R u12 Z777 12),(R (R Z5522 u100 100) u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1814 u100 100),(R Z7077 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z3201 126),Z7780,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4924,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1112,Z6757,Z1112,Z1112⟩,⟨(R u56 Z2047 56),Z7285,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3545⟩,⟨⟨(R u7 Z341 7),(R (R Z5108 u84 84) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z6857,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7472 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z651,(R (R Z5345 u90 90) u112 112),Z651,Z651⟩,⟨(R (R Z1631 u28 28) u64 64),Z6976,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7647 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z864,(R Z5626 u114 114),Z864,Z864⟩,⟨(R Z1897 u53 53),(R Z7118 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3322,Z7834,Z3322,Z3322⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4476 u100 100) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z5818 u112 112),Z954,Z954⟩,⟨Z1952,Z7158,Z1952,Z1952⟩,Z3386⟩,⟨⟨Z268,Z4983,Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z6791 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7357 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3614⟩,⟨⟨(R u65 Z427 65),(R (R Z5165 u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z6889,Z1464,Z1464⟩,⟨Z2643,Z7515,Z2643,Z2643⟩,Z3866⟩,⟨⟨(R Z701 u80 80),(R (R Z5403 u90 90) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1692 65),Z7024,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7725,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4535,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),Z6714,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1976,Z7204,Z1976,Z1976⟩,Z3451⟩,⟨⟨(R u7 Z308 7),(R Z5058 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1200 56),Z6812,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7409 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z493,(R Z5235 u100 100),Z493,Z493⟩,⟨(R u126 Z1536 126),Z6911,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u56 Z2672 56),Z7544,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5466 u106 106) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z7058 u28 28),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4675 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z6737,Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7257,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3509⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z6840 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2411 63),(R (R Z7451 u28 28) u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3735⟩,⟨⟨Z625,(R Z5319 u90 90),Z625,Z625⟩,⟨Z1591,(R Z6949 u28 28),Z1591,Z1591⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z5545 u106 106) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z7084,Z1824,Z1824⟩,⟨(R u126 Z3208 126),Z7794,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4937 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1123,Z6762,Z1123,Z1123⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7298 u80 80),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3564⟩,⟨⟨(R u71 Z361 71),(R Z5119 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z6863,Z1372,Z1372⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7478 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩,⟨⟨Z657,(R (R (R Z5353 u90 90) u100 100) u106 106),Z657,Z657⟩,⟨Z1639,(R Z6982 u28 28),Z1639,Z1639⟩,⟨(R u56 Z2831 56),Z7673,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z882,(R (R Z5653 u100 100) u106 106),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z7128 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3333,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4431 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1919,(R Z7134 u28 28),Z1919,Z1919⟩,Z3352⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z6772,Z1128,Z1128⟩,⟨Z2083,Z7314,Z2083,Z2083⟩,Z3572⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,Z6872,Z1381,Z1381⟩,⟨Z2582,(R Z7491 u28 28),Z2582,Z2582⟩,Z3823⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5363 u90 90) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1654,(R Z6994 u28 28),Z1654,Z1654⟩,⟨(R u117 Z2864 117),(R Z7689 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4490 u100 100) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z6245,Z969,Z969⟩,⟨Z1961,Z7165,Z1961,Z1961⟩,Z3427⟩,⟨⟨Z288,(R (R Z4996 u100 100) u114 114),Z288,Z288⟩,⟨(R u71 Z1167 71),Z6797,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7377,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3619⟩,⟨⟨Z440,(R Z5194 u90 90),Z440,Z440⟩,⟨Z1476,Z6894,Z1476,Z1476⟩,⟨Z2652,(R Z7523 u28 28),Z2652,Z2652⟩,Z3876⟩,⟨⟨(R u7 Z707 7),Z5426,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z7037,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2937 57),(R Z7739 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4564 u106 106) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),Z6720,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),Z7227,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3458⟩,⟨⟨(R u7 Z317 7),(R Z5065 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z6818,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u125 125),(R (R Z7424 u28 28) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3689⟩,⟨⟨(R u12 Z547 12),(R Z5247 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1554,Z6924,Z1554,Z1554⟩,⟨Z2682,(R Z7578 u28 28),Z2682,Z2682⟩,(R Z4060 u90 90)⟩,⟨⟨(R Z754 u80 80),(R Z5509 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,(R Z7070 u80 80),Z1771,Z1771⟩,⟨(R u57 Z3033 57),(R Z7761 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),Z6742,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z7270,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3522⟩,⟨⟨Z334,(R (R Z5092 u84 84) u106 106),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6846 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7461 u80 80),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3753⟩,⟨⟨Z632,(R (R Z5330 u90 90) u106 106),Z632,Z632⟩,⟨(R Z1604 u127 127),(R Z6961 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7624,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4099 u114 114)⟩,⟨⟨(R u65 Z845 65),(R (R Z5592 u100 100) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z7093,Z1834,Z1834⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7809,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4447 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z5726 u114 114),Z924,Z924⟩,⟨Z1931,Z7139,Z1931,Z1931⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4956 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z6779 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7338,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R Z5133 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u123 123),Z6881,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2620,Z7499,Z2620,Z2620⟩,Z3829⟩,⟨⟨Z684,(R (R (R Z5375 u90 90) u106 106) u112 112),Z684,Z684⟩,⟨(R Z1658 u80 80),Z7003,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2885 56),(R Z7695 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4516 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z6325 u80 80),Z976,Z976⟩,⟨Z1966,Z7182,Z1966,Z1966⟩,Z3437⟩,⟨⟨Z293,(R (R Z5015 u106 106) u114 114),Z293,Z293⟩,⟨(R u71 Z1174 71),Z6803,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7389,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3645⟩,⟨⟨Z459,(R Z5200 u90 90),Z459,Z459⟩,⟨(R Z1495 u125 125),Z6899,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2661 u123 123),(R Z7529 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3880⟩,⟨⟨(R u7 Z716 7),(R Z5436 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z7043 u28 28),Z1724,Z1724⟩,⟨(R u57 Z2946 57),(R Z7743 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4624 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),Z6725,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1995 7),(R Z7249 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3491⟩,⟨⟨(R u71 Z321 71),(R (R Z5073 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6823,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R Z7442 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3707⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5270 u106 106) u112 112),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u63 Z1566 63),(R Z6934 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u117 Z2752 117),(R Z7588 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4068⟩,⟨⟨Z773,(R Z5515 u114 114),Z773,Z773⟩,⟨(R Z1790 u43 43),(R Z7074 u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7774,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4914 u84 84) u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1102 u30 30),Z6751,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,Z7280,Z2041,Z2041⟩,Z3531⟩,⟨⟨(R u7 Z338 7),(R (R Z5103 u84 84) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6851,Z1341,Z1341⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7466 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z647,(R Z5341 u90 90),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6970,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z7637,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5610 u106 106) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z7107,Z1893,Z1893⟩,⟨Z3318,Z7820,Z3318,Z3318⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4471 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z5768 u106 106) u112 112) u114 114),Z941,Z941⟩,⟨(R Z1949 u46 46),Z7150,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3382⟩,⟨⟨Z247,Z4971,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z6786 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7354 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3608⟩,⟨⟨(R u65 Z421 65),(R (R Z5149 u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6886 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2635,Z7506,Z2635,Z2635⟩,Z3837⟩,⟨⟨Z696,(R (R Z5391 u90 90) u114 114),Z696,Z696⟩,⟨(R u1 Z1672 1),Z7020,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2894 56),Z7703,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4528 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z6549 u28 28),Z983,Z983⟩,⟨Z1973,(R Z7197 u80 80),Z1973,Z1973⟩,Z3446⟩,⟨⟨Z297,(R (R Z5036 u112 112) u114 114),Z297,Z297⟩,⟨Z1193,(R Z6808 u28 28),Z1193,Z1193⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7400 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5212 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),Z6905,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2666,Z7534,Z2666,Z2666⟩,Z3884⟩,⟨⟨(R u7 Z723 7),(R Z5457 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7053 u80 80),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2962 121),(R Z7748 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4649 u112 112) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z6733 u80 80),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z7254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3503⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z6833,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R (R Z7447 u28 28) u80 80),Z2401,Z2401⟩,Z3713⟩,⟨⟨Z620,(R (R Z5292 u112 112) u114 114),Z620,Z620⟩,⟨Z1582,(R Z6941 u80 80),Z1582,Z1582⟩,⟨(R u117 Z2761 117),(R Z7592 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4076 u100 100)⟩,⟨⟨Z782,(R (R Z5526 u100 100) u114 114),Z782,Z782⟩,⟨Z1819,(R Z7079 u80 80),Z1819,Z1819⟩,⟨(R u126 Z3202 126),Z7782,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4927 u106 106),Z164,Z164⟩,⟨Z1114,Z6758,Z1114,Z1114⟩,⟨Z2048,(R Z7293 u80 80),Z2048,Z2048⟩,Z3546⟩,⟨⟨(R u7 Z342 7),(R (R Z5109 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,Z6858,Z1368,Z1368⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7474 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3764⟩,⟨⟨Z652,(R (R Z5346 u90 90) u114 114),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6977,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2818 126),(R Z7649 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4136 u84 84)⟩,⟨⟨Z875,Z5627,Z875,Z875⟩,⟨Z1899,Z7122,Z1899,Z1899⟩,⟨Z3326,Z7835,Z3326,Z3326⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4483 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z5823 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,Z7160,Z1953,Z1953⟩,Z3388⟩,⟨⟨Z269,(R Z4985 u114 114),Z269,Z269⟩,⟨(R u71 Z1158 71),Z6793,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7364,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3615⟩,⟨⟨(R u65 Z428 65),(R (R Z5166 u84 84) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6890,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2645,Z7516,Z2645,Z2645⟩,Z3868⟩,⟨⟨(R Z702 u80 80),(R Z5419 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1694 65),Z7025,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7733 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z6715,Z1023,Z1023⟩,⟨Z1977,(R Z7205 u28 28),Z1977,Z1977⟩,Z3452⟩,⟨⟨(R u7 Z309 7),(R Z5059 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1202 56),Z6813,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2321 u61 61),(R Z7412 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3670⟩,⟨⟨(R Z519 u43 43),Z5239,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),(R Z6917 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2673 56),Z7559,(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5467 u106 106) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z7059,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4676 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,(R Z6738 u28 28),Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z7259,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3512⟩,⟨⟨(R u71 Z330 71),(R (R Z5083 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z6841 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2415 63),(R (R Z7452 u28 28) u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3737⟩,⟨⟨Z626,(R (R Z5320 u90 90) u112 112),Z626,Z626⟩,⟨Z1600,Z6950,Z1600,Z1600⟩,⟨(R (R u117 Z2769 117) u125 125),Z7599,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4091⟩,⟨⟨(R u1 Z823 1),(R Z5560 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z7085 u28 28),Z1825,Z1825⟩,⟨(R u126 Z3209 126),Z7798,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4938 u90 90),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1124,Z6765,Z1124,Z1124⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7301 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),(R (R Z5120 u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z6864,Z1373,Z1373⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7480 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780⟩,⟨⟨Z663,(R (R Z5355 u90 90) u100 100),Z663,Z663⟩,⟨Z1641,Z6983,Z1641,Z1641⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7675,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨Z885,(R (R Z5656 u100 100) u112 112),Z885,Z885⟩,⟨(R u117 Z1905 117),(R Z7129 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3335,Z4404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24602 ok24602)
