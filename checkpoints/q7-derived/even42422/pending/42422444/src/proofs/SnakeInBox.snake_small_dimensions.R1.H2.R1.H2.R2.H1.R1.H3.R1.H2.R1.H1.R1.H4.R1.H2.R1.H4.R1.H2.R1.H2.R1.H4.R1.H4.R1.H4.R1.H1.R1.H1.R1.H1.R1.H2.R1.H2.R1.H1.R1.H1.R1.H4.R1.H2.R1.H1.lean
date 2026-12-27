import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 6272568606372032331796) (lf 90117)) (node (lf 126455515504802) (lf 954875280517398604) (lf 126455515504802) (lf 126455515504802)) (node (lf 57730333745161) (lf 128657491050586) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076773038304034852) (lf 1130511268542185492) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155211) (lf 3440987) (lf 7453367393773962166294) (lf 1155211)) (node (lf 11879702699) (lf 16643981336) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 1008918473160097844) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 1103492970520854566) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 3539327) (lf 7969930279830390702118) (lf 12013707411)) (node (lf 16644513974) (lf 16643981340) (lf 16644513974) (lf 16644513974)) (node (lf 1728707) (lf 8043735281518988918842) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 1130517869235929162) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 864785690750451723) (lf 8781650096957661364312) (lf 1302559)) (node (lf 106115557171377) (lf 128654404042796) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610379350171) (lf 1053965465221365856) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 8560172030501967134728) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7969741118750436147220) (lf 1204363)) (node (lf 129205167038635) (lf 1053958870366240852) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 8043600165833586163756) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394278) (lf 1130500273559961622) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3391845) (lf 7453277323980437848090) (lf 918813498284261508)) (node (lf 864788446912544912) (lf 864791188308672536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 7379535399074901999670) (lf 6376005711) (lf 6376005711)) (node (lf 131407344877742) (lf 1103492970789290026) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980732527781374738436) (lf 229387) (lf 8191327239711350259754) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 837769590141796380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9002984002601856041108) (lf 954868680830386240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 1130534363252768862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15101075615) (lf 109955995041803) (lf 15101075615) (lf 15101075615)) (node (lf 14161584323) (lf 112162400469046) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1103466580228128776) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1044936278552674324) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 128649974808587) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410416455883) (lf 954857685714108460) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644907208) (lf 1103492969715548186) (lf 16644907208) (lf 16644907208))) (node (node (lf 1433745) (lf 3408241) (lf 7453250307880231714852) (lf 1433745)) (node (lf 12550824099) (lf 1008916274136809496) (lf 12550824099) (lf 12550824099)) (node (lf 44535523156041) (lf 8486421108292781178934) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260282928) (lf 1130517867491098672) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 100066162565266) (lf 119856096296988) (lf 909834889216999492) (lf 100066162565266)) (node (lf 4228341791) (lf 1035933474257109020) (lf 4228341791) (lf 4228341791)) (node (lf 53332287332425) (lf 954873078876897352) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 7453160220494521352200) (lf 2105595) (lf 2105595))) (node (node (lf 11208532131) (lf 1008906378532012043) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1130522262853320712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 7969687071156861091852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 6272586621870053474326) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 6711115800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 900822184887795764) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 1130514568150859812) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9731940489) (lf 3539321) (lf 828759099599880230) (lf 9731940489)) (node (lf 105015777091751) (lf 128649974808600) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322191048) (lf 1116992771199893558) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007219) (lf 1103492972131467326) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 14227767303) (lf 8781560010671462629438) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 123152013983772) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272265) (lf 1117004865827799116) (lf 15101272265) (lf 15101272265)) (node (lf 7986864191) (lf 7969786148149640167432) (lf 7986864191) (lf 7986864191))) (node (node (lf 94569074278532) (lf 1116994970222805003) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695945) (lf 136352864600136) (lf 1695945) (lf 1695945)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 936849886958714892) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 7969669061156398088212) (lf 155655)) (node (lf 1400875) (lf 112159514984524) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 128657893703776) (lf 14564270277) (lf 14564270277)) (node (lf 13208400238713586335782) (lf 1103496267847827476) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1155085) (lf 3162463) (lf 7969903249436533407766) (lf 1155085)) (node (lf 11745452199) (lf 94564711235608) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 1008922871206674484) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960551) (lf 1130522264866586662) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 9328558104) (lf 909828291207708714) (lf 14161207443)) (node (lf 34638576115739) (lf 954857684640038940) (lf 34638576115739) (lf 34638576115739)) (node (lf 1744981) (lf 8634058113476532584506) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1130531063375659082) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 954857688331354156) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 12885426228) (lf 141300197695665) (lf 141300197695665)) (node (lf 120410684874907) (lf 1117019159478976612) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 8191264170624869285896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3522875) (lf 7969759133148945661972) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1008926172627337306) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 7527109346167288709164) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498697) (lf 1130517865746268182) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139275) (lf 3539301) (lf 972878684917268506) (lf 139275)) (node (lf 105564995944592) (lf 864793387331960856) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449862223) (lf 837769592960401462) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1130525563669954602) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14228299922) (lf 3489890315) (lf 7969849220534656024624) (lf 14228299922)) (node (lf 12685107373) (lf 1116992771199516700) (lf 12685107373) (lf 12685107373)) (node (lf 14564352151) (lf 8486484164185122619456) (lf 14564352151) (lf 14564352151)) (node (lf 141303956185273) (lf 7231754255613330292744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15033958558) (lf 119852807651339) (lf 15033958558) (lf 15033958558)) (node (lf 1859779) (lf 12214632502) (lf 1859779) (lf 1859779)) (node (lf 6376087631) (lf 1130494775062216712) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 7453367392674450538516) (lf 11074084997)) (node (lf 97318390292621) (lf 1053968765970890854) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 9150566939844758159404) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 3359091) (lf 7969786163542802956324) (lf 1695883)) (node (lf 1387172460461703188) (lf 112156897542168) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5436448841) (lf 8634031089679745056822) (lf 5436448841) (lf 5436448841)) (node (lf 958547) (lf 1103512762401538096) (lf 958547) (lf 958547))) (node (node (lf 48929945329673) (lf 9328951324) (lf 972888582535184458) (lf 48929945329673)) (node (lf 106115691405495) (lf 1117002666804314140) (lf 106115691405495) (lf 106115691405495)) (node (lf 48933972287513) (lf 1008916274405441608) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 7969687068957837836296) (lf 2105589) (lf 2105589))) (node (node (lf 11476983971) (lf 864793387331960843) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 119859653066816) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212113) (lf 1103512759717183496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 8560027917512914272268) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 7453223278585886048278) (lf 9740205143286557491204)) (node (lf 8707709976289488437388) (lf 426008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1053944574500094004) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444022773874507946) (lf 1130525563267301412) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187977) (lf 3391869) (lf 909828290939273254) (lf 1187977)) (node (lf 135802102669479) (lf 426012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322158224) (lf 7822284280641524072506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419))) (node (node (lf 837756402512576650) (lf 819211) (lf 7969903274725300846660) (lf 837756402512576650)) (node (lf 21475369022) (lf 1117021358502264860) (lf 21475369022) (lf 21475369022)) (node (lf 136904298930389) (lf 8634058127770183745620) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640652350) (lf 882806691161735176) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 94569074278532) (lf 981890281211904064) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892559) (lf 13691027532) (lf 1892559) (lf 1892559)) (node (lf 15772475619) (lf 1130525561656688652) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 7453367388276404027404) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 7969687075554907602964) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1117004867103031372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638077641) (lf 16643981412) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1103509461987557396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 3318163) (lf 8781623039076013375510) (lf 42334217805837)) (node (lf 16040452263) (lf 105557411659800) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 1035947767908483124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 1103512761730449446) (lf 909415) (lf 909415))) (node (node (lf 1220629) (lf 116557561364504) (lf 8781505956480817807402) (lf 1220629)) (node (lf 1414164371814629402) (lf 102258474123292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12544308436063486623764) (lf 1116994970223149114) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 1103509466014089296) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302679) (lf 1008900883859898412) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 14630469684) (lf 1597507) (lf 1597507)) (node (lf 9224362949183415074970) (lf 137998776573974) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 8560262102494514708488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7674638249566820237332) (lf 872488965)) (node (lf 1417261) (lf 1053962168901124186) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 8043645201829859950636) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047258185) (lf 1130493676758532122) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 3359083) (lf 7674755346455666966554) (lf 647185)) (node (lf 3557187619) (lf 1116994970222805016) (lf 3557187619) (lf 3557187619)) (node (lf 16040730831) (lf 864791190724673590) (lf 16040730831) (lf 16040730831)) (node (lf 7449944145) (lf 134702523875376) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238650343447) (lf 102258473926667) (lf 7969903263730184568880) (lf 30238650343447)) (node (lf 35738356244535) (lf 102261292744732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777815) (lf 9150593972437638709312) (lf 1777815) (lf 1777815)) (node (lf 9445854497302812360888) (lf 828743704423596040) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1335331) (lf 136348770959412) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 105565599039546) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025195679) (lf 134702523547656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 7674755343157132083220) (lf 13221601413)) (node (lf 103915460059277) (lf 229400) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1116987273641754668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355929156955920744490) (lf 1130494776941264932) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 927837191354318986) (lf 3539315) (lf 7453340379872779288612) (lf 927837191354318986)) (node (lf 30239992635415) (lf 1053958868151468056) (lf 30239992635415) (lf 30239992635415)) (node (lf 101553310987325458780586000) (lf 8486484158687564480566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 134703731900490) (lf 811091) (lf 811091))) (node (node (lf 32437673631771) (lf 11543085063) (lf 1044953873154637912) (lf 32437673631771)) (node (lf 106115691372703) (lf 1008922871206674460) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769369) (lf 9150639012831959007304) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007277) (lf 7231871349203642138632) (lf 2007277) (lf 2007277))) (node (node (lf 15235113123) (lf 954865381221548043) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 136352327729216) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305049) (lf 1130485979237498892) (lf 15101305049) (lf 15101305049)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109960827576452) (lf 3424597) (lf 7453250300183650320406) (lf 109960827576452)) (node (lf 4228259887) (lf 13422362648) (lf 4228259887) (lf 4228259887)) (node (lf 12249124497688531386380) (lf 954868679756480564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742797) (lf 1103475378334548006) (lf 7315742797) (lf 7315742797))) (node (node (lf 1712273) (lf 3506557) (lf 1044936279760633894) (lf 1712273)) (node (lf 9076653869361651925158) (lf 13422362652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933443) (lf 8633941019886220738618) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1130514570298343492) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 15704612970) (lf 8560262135479863541828) (lf 8043618172539877081226)) (node (lf 106115691421873) (lf 105564659515436) (lf 106115691421873) (lf 106115691421873)) (node (lf 1794139) (lf 1035944469373681748) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 1044936277747367944) (lf 17249018049) (lf 17249018049))) (node (node (lf 56628540203047) (lf 1116998270033264704) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 119860995244116) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772442787) (lf 1103472078591655956) (lf 15772442787) (lf 15772442787)) (node (lf 3195179) (lf 8560199054298754662412) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 7969732111551181389844) (lf 1138821)) (node (lf 102816082665643) (lf 1008922874092453972) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638012041) (lf 954857684640104492) (lf 15638012041) (lf 15638012041)) (node (lf 15504007335) (lf 1130488178931875862) (lf 15504007335) (lf 15504007335))) (node (node (lf 95117487743109) (lf 3490145) (lf 828753601236353050) (lf 95117487743109)) (node (lf 4362477613) (lf 6711312408) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 126450683117620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 138001058709546) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 6711083019) (lf 7674755355251759988778) (lf 46732801155093)) (node (lf 102816351084699) (lf 116553870114844) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307415701) (lf 8043699256020504772672) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 1103509466550960216) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 1116987274916986924) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 15704342580) (lf 6644392003) (lf 6644392003)) (node (lf 14832853197) (lf 1130480481410842632) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 882806691967041556) (lf 1409392645)) (node (lf 59926403964941) (lf 1053965465221333003) (lf 59926403964941) (lf 59926403964941)) (node (lf 99739700883462732043010058) (lf 918828888695078956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093896) (lf 1130500273828397082) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647215) (lf 3506539) (lf 8191327230915257237530) (lf 647215)) (node (lf 3959840787) (lf 1053947873035026456) (lf 3959840787) (lf 3959840787)) (node (lf 1827023) (lf 8633977046484216512566) (lf 1827023) (lf 1827023)) (node (lf 7315529777) (lf 1130511270421233712) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256632915856673923078) (lf 112159514787868) (lf 909831590682116158) (lf 10256632915856673923078)) (node (lf 4362592303) (lf 918839882200645660) (lf 4362592303) (lf 4362592303)) (node (lf 1826967) (lf 7822338331533634011208) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 7969660047360073564168) (lf 2056427) (lf 2056427))) (node (node (lf 3422871587) (lf 954863182198259723) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 119859250413626) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 1130511267736879112) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3293515) (lf 8560226080294565445652) (lf 73735)) (node (lf 103915728511117) (lf 105557411463192) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478159274122) (lf 954863182198259764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 134702523777060) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957261) (lf 3424633) (lf 8560262117887677497380) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 1117012562409111576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556937) (lf 8634085132875273601078) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 134705745166440) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 12214255627) (lf 7674755366246876266558) (lf 50031738740763)) (node (lf 864796144299327662) (lf 1008926169741606940) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 103972048137830297449857048) (lf 9150566957436944203852) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1941693) (lf 7010555456314998652936) (lf 1941693) (lf 1941693))) (node (node (lf 55528894341157) (lf 102263910334522) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 123158724870216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17248821457) (lf 1130494775330652172) (lf 17248821457) (lf 17248821457)) (node (lf 3473693) (lf 7969786150348663422988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 106507) (lf 3227993) (lf 936849887629803542) (lf 106507)) (node (lf 7449468971) (lf 15033171992) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 1116998268757737524) (lf 130306155323595) (lf 130306155323595)) (node (lf 892973) (lf 134702523793446) (lf 892973) (lf 892973))) (node (node (lf 1812111379) (lf 3408255) (lf 7969876236634862157862) (lf 1812111379)) (node (lf 136902151184567) (lf 15033171996) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698586323) (lf 9150485882748046737466) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 1103512763743715396) (lf 991349) (lf 991349))) (node (node (lf 156132597514260) (lf 94567328546860) (lf 8191327257303536304202) (lf 156132597514260)) (node (lf 141300197744825) (lf 119858310889516) (lf 141300197744825) (lf 141300197744825)) (node (lf 1558297154224275530) (lf 1008926170010091610) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 8781505937789120135176) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952352403462) (lf 109960491728968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 128657088397396) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304280644) (lf 134702523645972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 8560262104693537964044) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 828744804740546580) (lf 155653)) (node (lf 126456052375714) (lf 981896878281670732) (lf 126456052375714) (lf 126456052375714)) (node (lf 12101532535098593321028) (lf 136354072559706) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892455) (lf 1103492969312894996) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3473755) (lf 7674728322658879438870) (lf 1269899)) (node (lf 11879702695) (lf 94561490010136) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301381) (lf 112156897542196) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 1130514568285077542) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 100064886702087) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 136352328261814) (lf 94561490010140) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728659) (lf 954865382295502906) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 1130522267282505802) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 900814492802809900) (lf 8781695132953935151192) (lf 2080595991)) (node (lf 12953559225) (lf 136350985551916) (lf 12953559225) (lf 12953559225)) (node (lf 121510733439131) (lf 1117015860944076896) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 8781532959386884407304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3440955) (lf 828755799856988180) (lf 1335435)) (node (lf 129205167055019) (lf 1117009263874179083) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502109321) (lf 819749696892747820) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 138001058545686) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7969786158045244817434) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 981884780365135896) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747535) (lf 7822257256844736544822) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 1130514568553513002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840614172431630340) (lf 1138716) (lf 8781623050071129653290) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 864791188308672540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003002017000365523092) (lf 8634031095177303195712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 1103512766159634536) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15101075601) (lf 112155286732811) (lf 15101075601) (lf 15101075601)) (node (lf 15235326147) (lf 116560447045686) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 1130488177992351752) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3457347) (lf 1071957876316946452) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 128652189450340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129206509478091) (lf 9150539918246993887276) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1130514567479771162) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 3441009) (lf 8560054952304818077732) (lf 1695889)) (node (lf 12550824083) (lf 109957874253848) (lf 12550824083) (lf 12550824083)) (node (lf 5436465229) (lf 8633995060882726027318) (lf 5436465229) (lf 5436465229)) (node (lf 1657384043480219696) (lf 1130522265537675312) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13745439023113) (lf 123151744991243) (lf 936856486981271620) (lf 13745439023113)) (node (lf 4228309039) (lf 1116998268757737500) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769429) (lf 9150539933640156676168) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 8559964864919107715080) (lf 2056429) (lf 2056429))) (node (node (lf 11476967587) (lf 1008906381418037302) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 1130525561388253192) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408153) (lf 7231862344203410636812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9739988966106397196292) (lf 3490125) (lf 828747003898052630) (lf 9739988966106397196292)) (node (lf 8707655931444491223180) (lf 128649974218776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 954865381221548084) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 1103496268921569316) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187981) (lf 3187075) (lf 7453277330577507614758) (lf 1187981)) (node (lf 105015777091735) (lf 136347495727128) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265082710607389065360) (lf 8634112154473037873206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 14227767307) (lf 7969930293024530235454) (lf 120407194820755)) (node (lf 1581121) (lf 1117015860944044060) (lf 1581121) (lf 1581121)) (node (lf 16711950553) (lf 9150621000632472748108) (lf 16711950553) (lf 16711950553)) (node (lf 7986733119) (lf 8560081958509419560968) (lf 7986733119) (lf 7986733119))) (node (node (lf 11544076450) (lf 1116994971498381370) (lf 11544076450) (lf 11544076450)) (node (lf 1892553) (lf 116561923440716) (lf 1892553) (lf 1892553)) (node (lf 6778806339) (lf 1130507969470382092) (lf 6778806339) (lf 6778806339)) (node (lf 3309861) (lf 7231979437793722482700) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 6125012668180596998164) (lf 286727)) (node (lf 58827831877675) (lf 1053954470104891403) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012101) (lf 136354475212896) (lf 15638012101) (lf 15638012101)) (node (lf 15638257891) (lf 1130517865612050452) (lf 15638257891) (lf 15638257891))) (node (node (lf 24740152582149) (lf 3211615) (lf 8191264178321450680342) (lf 24740152582149)) (node (lf 12819226795) (lf 1116987273641295896) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 116554944118836) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 1130525563401519142) (lf 909419) (lf 909419))) (node (node (lf 12013756563) (lf 102263909990424) (lf 1044936280029069354) (lf 12013756563)) (node (lf 34638576050203) (lf 981879282806915100) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972369477) (lf 9150566947541339553850) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 1130534361910591562) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596055) (lf 981879282806915083) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 13422362676) (lf 17248559289) (lf 17248559289)) (node (lf 9224371956933029675210) (lf 1117021358502264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 8781559980984648679432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3211583) (lf 828759098391920660) (lf 1597603)) (node (lf 8633913991695816810634) (lf 119853479051275) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107132035209) (lf 8043618180232095678508) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032807) (lf 1130525562327777302) (lf 8121032807) (lf 8121032807))) (node (node (lf 139271) (lf 3359079) (lf 1044936278955327514) (lf 139271)) (node (lf 1466419) (lf 954865381221548056) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 8633913996089433210934) (lf 14027448523) (lf 14027448523)) (node (lf 7449976937) (lf 1103509463463952426) (lf 7449976937) (lf 7449976937))) (node (node (lf 116558232961156) (lf 9328558108) (lf 7674728336952530599984) (lf 116558232961156)) (node (lf 12953559213) (lf 864793387331960860) (lf 12953559213) (lf 12953559213)) (node (lf 1827033) (lf 8634058116775067467840) (lf 1827033) (lf 1827033)) (node (lf 141303956054201) (lf 7453115184498247565320) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 123158188507280) (lf 119856096297012) (lf 123158188507280) (lf 123158188507280)) (node (lf 14161633475) (lf 126456051843126) (lf 14161633475) (lf 14161633475)) (node (lf 6376087583) (lf 1130496974085505032) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 130304007577771) (lf 1117019160754192486) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416439491) (lf 1008900881242652716) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164705535475786) (lf 1103509462390210586) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433759) (lf 3391859) (lf 8560081973902582349860) (lf 1433759)) (node (lf 11363716796102272647188) (lf 981901273039798296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510223437) (lf 9150539923744552026166) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 1261056275853262868) (lf 128649974218763) (lf 1044946176573243466) (lf 1261056275853262868)) (node (lf 106115691405487) (lf 112156897542172) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865689) (lf 9150593976835685220424) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105581) (lf 6493992579054663139336) (lf 2105581) (lf 2105581))) (node (node (lf 12013854883) (lf 864793392365174842) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 12885721152) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321433) (lf 1130534357481406472) (lf 15101321433) (lf 15101321433)) (node (lf 3195163) (lf 828753600296828940) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143287027277830) (lf 3342673) (lf 8560027923010472411158) (lf 9740205143287027277830)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1116994970222805044) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1103509463061299236) (lf 1941613) (lf 1941613))) (node (node (lf 11879456905) (lf 3416479) (lf 936849888703545382) (lf 11879456905)) (node (lf 135802102669463) (lf 12214255644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229187940496) (lf 8043645209526441345082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 1103509464806129726) (lf 2056403) (lf 2056403))) (node (node (lf 981871590588432522) (lf 1138788) (lf 7969930296323065118788) (lf 981871590588432522)) (node (lf 175926223028272) (lf 11543150636) (lf 175926223028272) (lf 175926223028272)) (node (lf 136903762026697) (lf 9150566961834990714964) (lf 136903762026697) (lf 136903762026697)) (node (lf 210014640521278) (lf 909828288926007304) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11544076420) (lf 1008911876090232843) (lf 11544076420) (lf 11544076420)) (node (lf 126457663258818) (lf 126457528238156) (lf 126457663258818) (lf 126457663258818)) (node (lf 15504007363) (lf 1103509461450686476) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 7674755338759085572108) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 6493992585651732906004) (lf 548883)) (node (lf 90068884478223274941366282) (lf 981901273039798283) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 128658296356966) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 1130531059751780372) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 828752501724708890) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 109955995041816) (lf 16040583343) (lf 16040583343)) (node (lf 8117504253868195217548) (lf 1117012562409111604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 1130534359494672422) (lf 909359) (lf 909359))) (node (node (lf 29139004465171) (lf 119852807421963) (lf 7453367404769078444074) (lf 29139004465171)) (node (lf 1414164371814563866) (lf 105557411659804) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12544308434414017740820) (lf 9150620990736868098106) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 1103512764549021776) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564831) (lf 94564711235595) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 15033172020) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956382669815962) (lf 137999716098084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8781695088973470040072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7969786154746709934100) (lf 1409359877)) (node (lf 26941055131685) (lf 1117012563684425818) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 9150449846254446313516) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 1130494776270176282) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 3391851) (lf 7969903251635556663322) (lf 253963)) (node (lf 3557187603) (lf 954868679756480536) (lf 3557187603) (lf 3557187603)) (node (lf 1695947) (lf 8633941017687197483062) (lf 1695947) (lf 1695947)) (node (lf 7449944113) (lf 138001058758704) (lf 7449944113) (lf 7449944113))) (node (node (lf 84022336846697872777953286) (lf 105557411463179) (lf 8191264192615101841456) (lf 84022336846697872777953286)) (node (lf 4362592315) (lf 1035930175722176540) (lf 4362592315) (lf 4362592315)) (node (lf 1827027) (lf 1053947873035321408) (lf 1827027) (lf 1827027)) (node (lf 9445854497302812229816) (lf 7010429355525432049672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2617548835) (lf 837769590141796359) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 109963645616186) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321423) (lf 138001058430984) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 7231799293808627335180) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 7969903248337021779988) (lf 11074183301)) (node (lf 103915728511141) (lf 94560953008152) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 9150620983040286703660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245347) (lf 1130496975964553252) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187857) (lf 3252619) (lf 7969849213937586257956) (lf 1187857)) (node (lf 34638307581975) (lf 1117009263874179096) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 8634058111277509328950) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 50029725442067) (lf 11543085067) (lf 1071984267011932264) (lf 50029725442067)) (node (lf 105015911309487) (lf 116554944118812) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426767385) (lf 954875277900152908) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007261) (lf 7453232278088559411208) (lf 2007261) (lf 2007261))) (node (node (lf 8338730055520019054755) (lf 981886979388424203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284611965122) (lf 112163608428616) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101305041) (lf 1130488178260787212) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 8560054939110678544396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13422952585) (lf 3473749) (lf 7453277321781414592534) (lf 13422952585)) (node (lf 7449485359) (lf 13690830872) (lf 7449485359) (lf 7449485359)) (node (lf 12249124496039062568972) (lf 981890277923356724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742765) (lf 1130496976098770982) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 3539325) (lf 1071957877524906022) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 13690830876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586627) (lf 9150449853951027707962) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1103496271069052996) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 16643981319) (lf 8781623064364780814404) (lf 15944730714125)) (node (lf 12953575613) (lf 109962706092076) (lf 12953575613) (lf 12953575613)) (node (lf 52232909905947) (lf 1053958868151599188) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 7231979435594699227144) (lf 17248821441) (lf 17248821441))) (node (node (lf 10846928735012479320070) (lf 918844284475113544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1053968771877191842) (lf 1130496974890811412) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244331) (lf 7969930265536739541004) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 828753600833699860) (lf 1204357)) (node (lf 129204361732267) (lf 116554944118795) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013061) (lf 981879282806980652) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1130493676490096662) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 3514795) (lf 7453232287984164061210) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 128649974415384) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898083468) (lf 136347495727156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411994831) (lf 1130507971483648042) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004465157) (lf 128649974185995) (lf 7969903260431649685546) (lf 29139004465157)) (node (lf 7010609527555859234970) (lf 119852807651356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510330671253) (lf 918839883811356736) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1130534362850115672) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 100064886702132) (lf 14966579355) (lf 14966579355)) (node (lf 11880144581317376901187) (lf 16643981364) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15101305045) (lf 1130484879457419272) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 909828289731313684) (lf 2483134469)) (node (lf 26941055082509) (lf 1053965467436007520) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 9150503889449974857772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16644907238) (lf 138001058578458) (lf 16644907238) (lf 16644907238))) (node (node (lf 81605370723245044590002182) (lf 3539307) (lf 8781623041275036631066) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1116998268757737496) (lf 12550856883) (lf 12550856883)) (node (lf 1958095) (lf 9150485880549023481910) (lf 1958095) (lf 1958095)) (node (lf 7047094321) (lf 909823889604427824) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632915856606773254) (lf 116553869918219) (lf 936853188446388286) (lf 10256632915856606773254)) (node (lf 4362592287) (lf 954868679756480540) (lf 4362592287) (lf 4362592287)) (node (lf 2023575) (lf 918844281857867848) (lf 2023575) (lf 2023575)) (node (lf 2056411) (lf 828744803935240200) (lf 2056411) (lf 2056411))) (node (node (lf 6644097059) (lf 954863185889493046) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 123157785346106) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 1130514566271811592) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3342667) (lf 8781587009179482718228) (lf 188423)) (node (lf 130304007577741) (lf 116553869918232) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 981884780365135924) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 138001058660388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 3449251) (lf 8781695104366632828964) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 123152013983768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912724066449) (lf 9150593966940080570422) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056437) (lf 138004682702958) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 7969903271426765963326) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 119853479051292) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101272277) (lf 9150593979034708475980) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 7231916385199915925512) (lf 1810621) (lf 1810621))) (node (node (lf 55528894275589) (lf 1053944574500093963) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 13422592072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445746397716005191888) (lf 1130496974353940492) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 8560081960708442816524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3277145) (lf 972878684648833046) (lf 221195)) (node (lf 4228243495) (lf 819224) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 954873077803057204) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 138001058676774) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 3441023) (lf 7674755353052736733222) (lf 1812127763)) (node (lf 12886417590) (lf 819228) (lf 12886417590) (lf 12886417590)) (node (lf 14295916739) (lf 8043699252721969889338) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 1130534361507938372) (lf 958565) (lf 958565))) (node (node (lf 156132597514252) (lf 819749699509993516) (lf 8781623067663315697738) (lf 156132597514252)) (node (lf 12953575601) (lf 123156845821996) (lf 12953575601) (lf 12953575601)) (node (lf 1558297154224275482) (lf 1035947767908565082) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360931) (lf 1053952271081603083) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333810761) (lf 136353669906516) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304280612) (lf 138001058529300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 8781623033578455236620) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 7010438369321756573716) (lf 286725)) (node (lf 126456052433063) (lf 1008918476045942860) (lf 126456052433063) (lf 126456052433063)) (node (lf 12101532535098593320968) (lf 15033204832) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 61029942616103) (lf 1130514567077117972) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 3490139) (lf 8560172038198548529174) (lf 1400971)) (node (lf 12819243183) (lf 954857684640038936) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 1117004865827602484) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1103496269055787046) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 9328361496) (lf 7453277332776530870314) (lf 10403111059)) (node (lf 16644571321) (lf 837764092583575580) (lf 16644571321) (lf 16644571321)) (node (lf 14698569923) (lf 9150539925943575281722) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 918828891312324652) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 12214255668) (lf 12953559217) (lf 12953559217)) (node (lf 121510733373595) (lf 9150639026026098540640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 7674755336560062316552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3473723) (lf 7453250299084138692628) (lf 1597579)) (node (lf 129205167022243) (lf 1117009265149542484) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595131529) (lf 9150404810258172526636) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274597) (lf 1130507970141470742) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828891648401546) (lf 3457381) (lf 909828290133966874) (lf 918828891648401546)) (node (lf 97318457409680) (lf 100062269456408) (lf 97318457409680) (lf 97318457409680)) (node (lf 6375989323) (lf 8043618185729653817398) (lf 6375989323) (lf 6375989323)) (node (lf 131407344681134) (lf 1130517867088445482) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10000416900) (lf 94560953008139) (lf 909828291610361904) (lf 10000416900)) (node (lf 9224227823600260169882) (lf 981884780365135900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003002018649834291348) (lf 9150539929242110165056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12886196368) (lf 116553870114827) (lf 12886196368) (lf 12886196368)) (node (lf 1663171) (lf 119858981978166) (lf 1663171) (lf 1663171)) (node (lf 53332690034719) (lf 1103472077786349576) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 7453340371076686266388) (lf 9463472261)) (node (lf 97318390292645) (lf 136347495727115) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 8265123224305089069100) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084331) (lf 1130517866014703642) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302667) (lf 3457393) (lf 828759099465662500) (lf 1302667)) (node (lf 837769598262853778) (lf 1117002666804314136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 8043735279319965663286) (lf 5436465225) (lf 5436465225)) (node (lf 974965) (lf 1130525564072607792) (lf 974965) (lf 974965))) (node (node (lf 48929945346069) (lf 123154631229468) (lf 1044942878038360132) (lf 48929945346069)) (node (lf 4228309023) (lf 954873077803057180) (lf 4228309023) (lf 4228309023)) (node (lf 53332287332377) (lf 981894676641169480) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 828747002958528520) (lf 2056413) (lf 2056413))) (node (node (lf 12013838499) (lf 100064887078966) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 112163071557696) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 193520556818512) (lf 1103509461182251016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 7453223273088327909388) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 7453178242589612261398) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 136347495137304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 981886979388424244) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1130517866685792292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456909) (lf 3219847) (lf 855785095410728998) (lf 11879456909)) (node (lf 135802505339063) (lf 1117019159478976536) (lf 135802505339063) (lf 135802505339063)) (node (lf 941365585509941392) (lf 7379562422871689527354) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 14630469643) (lf 8781695118660283990078) (lf 120409073901723)) (node (lf 175926223028272) (lf 128649974808604) (lf 175926223028272) (lf 175926223028272)) (node (lf 16711885001) (lf 9150639015030982262860) (lf 16711885001) (lf 16711885001)) (node (lf 7449862207) (lf 8781442887394336833544) (lf 7449862207) (lf 7449862207))) (node (node (lf 94569074278532) (lf 918839882200645643) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695939) (lf 119860458373196) (lf 1695939) (lf 1695939)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 7453340366678639755276) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 828747003763834900) (lf 155659)) (node (lf 58827831894059) (lf 1053954472319729740) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490495625) (lf 15435874404) (lf 13490495625) (lf 13490495625)) (node (lf 128108608643239) (lf 1103503964429336596) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 24740957921293) (lf 3277151) (lf 7969930271034297679894) (lf 24740957921293)) (node (lf 16040452267) (lf 100059182432280) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 1117009263874179124) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 1103509463195516966) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 105557411430411) (lf 7453340383171314171946) (lf 14161240211)) (node (lf 32439015923739) (lf 1116987273641295900) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972254741) (lf 1035930175722520634) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 1130522267685158992) (lf 974951) (lf 974951))) (node (node (lf 6375858207) (lf 981879286095626284) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 13690830900) (lf 17248559281) (lf 17248559281)) (node (lf 9224371956933029675162) (lf 9150639029324633423974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 7969930263337716285448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 873787397950750852) (lf 3244351) (lf 7010555462912068419604) (lf 873787397950750852)) (node (lf 8633913990596238000266) (lf 119856096378970) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 8633913990591875072044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274569) (lf 1103509462121775126) (lf 7047274569) (lf 7047274569))) (node (node (lf 253969) (lf 3424615) (lf 7453340374375221149722) (lf 253969)) (node (lf 3691421747) (lf 102261292744728) (lf 3691421747) (lf 3691421747)) (node (lf 1712335) (lf 9150422830154240180278) (lf 1712335) (lf 1712335)) (node (lf 7449976913) (lf 1130531061228175402) (lf 7449976913) (lf 7449976913))) (node (node (lf 14228299908) (lf 100059182235659) (lf 7969876242132420296752) (lf 14228299908)) (node (lf 105565801365676) (lf 954865381221548060) (lf 105565801365676) (lf 105565801365676)) (node (lf 14967054487) (lf 9150566950839874437184) (lf 14967054487) (lf 14967054487)) (node (lf 136904835801273) (lf 7674476113383164837896) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123158188507280) (lf 123154631229492) (lf 123158188507280) (lf 123158188507280)) (node (lf 15235375299) (lf 128655075131446) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 1103478674856214536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 103915460059301) (lf 1117021358502264843) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 9150593961442522431532) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355938164705535475754) (lf 1130531060154433562) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695903) (lf 3424627) (lf 909828290805055524) (lf 1695903)) (node (lf 1387172460461588500) (lf 1008922871206674456) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510223433) (lf 8265123229802647207990) (lf 6510223433) (lf 6510223433)) (node (lf 974931) (lf 138001461477438) (lf 974931) (lf 974931))) (node (node (lf 1261056275853246472) (lf 128652189450268) (lf 972891881070067792) (lf 1261056275853246472)) (node (lf 106115691405471) (lf 1117004865827602460) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769417) (lf 1117002666804543560) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 8560027915313891016712) (lf 2105565) (lf 2105565))) (node (node (lf 15235080355) (lf 918836583665713163) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342661) (lf 126456722931776) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 1103463281961631756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244315) (lf 7453232280287582666764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9664798852) (lf 3375445) (lf 828753600967917590) (lf 9664798852)) (node (lf 3288719403) (lf 12482723864) (lf 3288719403) (lf 3288719403)) (node (lf 12249124497688531386436) (lf 900825483422728244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893035) (lf 1103512761596231716) (lf 893035) (lf 893035))) (node (node (lf 14026940553) (lf 3441021) (lf 972878685722574886) (lf 14026940553)) (node (lf 105015642841239) (lf 12482723868) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 864793389747929146) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621706) (lf 15435874315) (lf 8560226106682844512324) (lf 981886983952621706)) (node (lf 21475369008) (lf 100067101294636) (lf 21475369008) (lf 21475369008)) (node (lf 136904298930377) (lf 1008922871475208276) (lf 136904298930377) (lf 136904298930377)) (node (lf 210014103650366) (lf 936849886690279432) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1368103) (lf 105559827677195) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 128656551526476) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 1103512759985618956) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 7969903243938975268876) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 7453223277486374420500) (lf 548899)) (node (lf 90068884532267570048622602) (lf 981901276328181844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638143177) (lf 136354877866086) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 1103512760522489876) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 7453223280784909303834) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 116553870114840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 123152013983796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960551) (lf 1103478677137915946) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004497941) (lf 119856096296984) (lf 7674728333653995716650) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 109955995041820) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12544308436063486509076) (lf 8043681241621995257920) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2040055) (lf 1130534362313244752) (lf 2040055) (lf 2040055))) (node (node (lf 1826975) (lf 1053936880133685292) (lf 1826975) (lf 1826975)) (node (lf 5570601027) (lf 819252) (lf 5570601027) (lf 5570601027)) (node (lf 15101305051) (lf 138001460928574) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 8781442893991406600212) (lf 2483101701)) (node (lf 26941055131661) (lf 123152013983755) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979639883) (lf 900814490185564204) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032777) (lf 765696606900404250) (lf 8121032777) (lf 8121032777))) (node (node (lf 385055) (lf 3441003) (lf 8191264180520473935898) (lf 385055)) (node (lf 3959873587) (lf 981890277923356696) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 9150449851752004452406) (lf 14966972619) (lf 14966972619)) (node (lf 7449747505) (lf 1130507971886301232) (lf 7449747505) (lf 7449747505))) (node (node (lf 10256524826167014998022) (lf 109955994845195) (lf 7969930285327948841008) (lf 10256524826167014998022)) (node (lf 35738356211743) (lf 1116994970222805020) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728663) (lf 1116998268758032448) (lf 1728663) (lf 1728663)) (node (lf 9187586568371679461560) (lf 7453151213295266594824) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885984291) (lf 837769595577647158) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 112162668904506) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321375) (lf 1130507969201946632) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8191264177221939052564) (lf 13221666949)) (node (lf 97318390243469) (lf 3489890328) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 9150638997438796218412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900334283) (lf 1103478676735262756) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1140957193) (lf 3375481) (lf 7453367401470543560740) (lf 1140957193)) (node (lf 65425170161703) (lf 119853479051288) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085573325) (lf 9150566945342316298294) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 138002669437008) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 11543863340) (lf 7453367415764194721854) (lf 50031738724379)) (node (lf 105015911309471) (lf 1053958868151468060) (lf 105015911309471) (lf 105015911309471)) (node (lf 12691792317210304249880) (lf 9150539935839179931724) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007229) (lf 7231889363602151653384) (lf 2007229) (lf 2007229))) (node (node (lf 1351717) (lf 981886982677020730) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101272273) (lf 1103472078054785036) (lf 15101272273) (lf 15101272273)) (node (lf 3391773) (lf 7453277316283856453644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 855785094336987158) (lf 109960827576452)) (node (lf 3154468903) (lf 14227767320) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 105559827677236) (lf 114912724082885) (lf 114912724082885)) (node (lf 893029) (lf 1103478676869480486) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 3359103) (lf 7453340380972290916390) (lf 1204243)) (node (lf 9076626847213796245654) (lf 14227767324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107586579) (lf 8043681238323460374586) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 1103500669115629636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279038238836817932) (lf 16643981323) (lf 7969930299621600002122) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 112161729380396) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909840411) (lf 1117009263874310228) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 7453340364479616499720) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10847144907794593103878) (lf 954873077803057163) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 14227898452) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139018789) (lf 1103478675661520916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 8560226075896518934540) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 7453232284685629177876) (lf 1335429)) (node (lf 102815948431523) (lf 116557561495636) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035269) (lf 1116987273641361452) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1130494776001740822) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3539297) (lf 828755800259641370) (lf 112711552835717)) (node (lf 106114751783085) (lf 136347495333912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 1117019159478976564) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 1130511270018580522) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801187861) (lf 128652189450264) (lf 8191264189316566958122) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 6711312412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003002018649834406084) (lf 8633995066380284166208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 1103509466953613406) (lf 2023607) (lf 2023607))) (node (node (lf 12819095703) (lf 102258474123275) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 102266795671606) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 1103464381204840456) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 936849887495585812) (lf 4630618117)) (node (lf 59926672416781) (lf 1117015860944044043) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385855918090) (lf 8043735273822407524396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638249672) (lf 1130507970409906202) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187979) (lf 3285391) (lf 828753601907441700) (lf 1187979)) (node (lf 12282388643) (lf 918844280247222296) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 8043699250522946633782) (lf 16040845519) (lf 16040845519)) (node (lf 1657385143260479568) (lf 1130514568956166192) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282159251) (lf 116557561364508) (lf 972881985465417790) (lf 12282159251)) (node (lf 34638576148511) (lf 981890277923356700) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108007568621060246) (lf 9150503904843137646664) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056379) (lf 7010438362724686807048) (lf 2056379) (lf 2056379))) (node (node (lf 3422904355) (lf 981884780365135883) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 12483067962) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1103496267042521096) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 828747003226963980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3375437) (lf 8191327227616722354196) (lf 319495)) (node (lf 103915460010125) (lf 119852807454744) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 100062269456436) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 1130507971080994852) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 3473785) (lf 828755801064947750) (lf 5435957257)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 1035927976699265078) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 13690830855) (lf 8191264200311683235902) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 1035947767908483100) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14564368585) (lf 1035940071327170636) (lf 14564368585) (lf 14564368585)) (node (lf 9445858999802391134396) (lf 7453277314084833198088) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10773132750418740527108) (lf 1053944576715079738) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284611965060) (lf 126457259802696) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 352267) (lf 3359067) (lf 7453340372176197894166) (lf 352267)) (node (lf 7449468967) (lf 15435874328) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 109957874253876) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 3473791) (lf 7969903258232626429990) (lf 10134659219)) (node (lf 136352328261814) (lf 15435874332) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295916691) (lf 918836585276473402) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 936859781019861066) (lf 958549) (lf 958549))) (node (node (lf 1279038238836817932) (lf 837764092583575559) (lf 8560262142076933308496) (lf 1279038238836817932)) (node (lf 141300197744817) (lf 11543543852) (lf 141300197744817) (lf 141300197744817)) (node (lf 1558297154224209946) (lf 1117012562409193562) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 7674728314962298044424) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 1117002668079775816) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 123159932829786) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678058756990325784612) (lf 1103486372243030036) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440941) (lf 5682272796012252938260) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 7453160227091591118868) (lf 548869)) (node (lf 1035927981531652258) (lf 112156897542155) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399365) (lf 126458870415456) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 936830094205911060) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 3539291) (lf 7674755344256643710998) (lf 1663115)) (node (lf 16040468655) (lf 1008900880973791256) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 981901273039798324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 94567328481304) (lf 8560081977201117233194) (lf 12013723795)) (node (lf 1531963) (lf 918828887084204060) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 981886980059775034) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 1103509465611436106) (lf 991351) (lf 991351))) (node (node (lf 6375596059) (lf 954857684640038923) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 12482723892) (lf 12953526449) (lf 12953526449)) (node (lf 122610245001371) (lf 1053968763756265572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7969903241739952013320) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3506491) (lf 7674611227969055965204) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1008926169741606923) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668971721) (lf 7379535393577343860780) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500755045) (lf 1130514567211335702) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891447050372) (lf 3506533) (lf 936849887898239002) (lf 918828891447050372)) (node (lf 105564995960976) (lf 1053942375476805656) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731147) (lf 8264979114614571089974) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 1130522265135022122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 116558232961156) (lf 94567328481308) (lf 7453340386469849055280) (lf 116558232961156)) (node (lf 12953559227) (lf 100062269456412) (lf 12953559227) (lf 12953559227)) (node (lf 1777875) (lf 981890278594658368) (lf 1777875) (lf 1777875)) (node (lf 1693419988130267224) (lf 5460866824533992112136) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15033680016) (lf 116557561364532) (lf 15033680016) (lf 15033680016)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 1130493675550572552) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7969849205141493235732) (lf 10000343173)) (node (lf 103915728511147) (lf 136348770959460) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206375243971) (lf 981879283478380588) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801067) (lf 1130522264061280282) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 3482023) (lf 7674638258362913259556) (lf 1433739)) (node (lf 1387172460461703204) (lf 1008918473160097816) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53331750395977) (lf 954863183272247350) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 1103509463866605616) (lf 958563) (lf 958563))) (node (node (lf 48929945346057) (lf 6711115787) (lf 936859785516154954) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 109957874253852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426865737) (lf 9150566955237920948296) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 7453178234893030866952) (lf 2056381) (lf 2056381))) (node (node (lf 15235063971) (lf 1053942377691824182) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853827) (lf 116561118134336) (lf 117111478853827) (lf 117111478853827)) (node (lf 193520556769360) (lf 1130531058946473992) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522841) (lf 7969732107153134878732) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205138888510980100) (lf 3211601) (lf 7969687076654419230742) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 11543085080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 102261292744756) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1103500666968145956) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14026940557) (lf 3375485) (lf 882806693175001126) (lf 14026940557)) (node (lf 101717107859607) (lf 11543085084) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322190992) (lf 7527136375461634375738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 1130522266477199422) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 15033171979) (lf 7674755369545411149892) (lf 120409073868947)) (node (lf 175926223028272) (lf 136347495727132) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622493385) (lf 981901273710936148) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014640652382) (lf 855785093397463048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11074289796) (lf 954868679756480523) (lf 11074289796) (lf 11074289796)) (node (lf 1892547) (lf 123158993305676) (lf 1892547) (lf 1892547)) (node (lf 6913024067) (lf 1130517865075179532) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 7969849200743446724620) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 7453178241490100633620) (lf 286731)) (node (lf 58827831861283) (lf 1117004865827602443) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564335817) (lf 15704342628) (lf 14564335817) (lf 14564335817)) (node (lf 16040927463) (lf 1130525562193559572) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 3293535) (lf 8560226081394077073430) (lf 24740957888517)) (node (lf 12819226791) (lf 102258474123288) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 119853479051316) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 1130531060959739942) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 116553869885451) (lf 7969849217236121141290) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 100059182432284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12544308436063486623812) (lf 1053944574500438074) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974903) (lf 1130525566220091472) (lf 974903) (lf 974903))) (node (node (lf 1302683) (lf 1008900880973791243) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 14227767348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224371956933029609626) (lf 137998105485324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 8560226073697495678984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3277119) (lf 7453277320681902964756) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1053962166686400523) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 9150422824656682041388) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 1130534358420930582) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 3457383) (lf 7969849208440028119066) (lf 385041)) (node (lf 3959857203) (lf 1053944574500093976) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 8043645207327418089526) (lf 14966989007) (lf 14966989007)) (node (lf 7449976881) (lf 1130534359763107882) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 100064886702108) (lf 7674755358550294872112) (lf 1237015)) (node (lf 1564735) (lf 981886979388424220) (lf 1564735) (lf 1564735)) (node (lf 2023641) (lf 8634085138372831739968) (lf 2023641) (lf 2023641)) (node (lf 9445854497302812360920) (lf 6051198663690790535176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15033958544) (lf 136347495333899) (lf 15033958544) (lf 15033958544)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 1130500272620437512) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 8560172037099036901396) (lf 11074117765)) (node (lf 95119232770189) (lf 1117021359777448042) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 1053936877919043628) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164705535279146) (lf 1130534358689366042) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695919) (lf 3473779) (lf 1044936279626416164) (lf 1695919)) (node (lf 1499191) (lf 116554944118808) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 981884781036519478) (lf 53331750363153) (lf 53331750363153)) (node (lf 974899) (lf 111063023394890) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 136348770959388) (lf 1044949475108126800) (lf 1269787)) (node (lf 106115691372719) (lf 981901273039798300) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287234073) (lf 8634112164368642523208) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105533) (lf 828753600028393480) (lf 2105533) (lf 2105533))) (node (node (lf 12013887651) (lf 918836587893719098) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 128655746220096) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321425) (lf 1130484879725854732) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 828755799320117260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109960827576452) (lf 3391829) (lf 7453232285785140805654) (lf 109960827576452)) (node (lf 3288719399) (lf 12885426200) (lf 3288719399) (lf 3288719399)) (node (lf 12248998395249496195084) (lf 918839882200645684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315742821) (lf 1130534359360454692) (lf 7315742821) (lf 7315742821))) (node (node (lf 1450129) (lf 3473789) (lf 999900283486847014) (lf 1450129)) (node (lf 105015642742935) (lf 12885426204) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 8486367067296275890234) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 15436177510) (lf 8781587035567761784900) (lf 981886983751221386)) (node (lf 106115691421881) (lf 102266124582956) (lf 106115691421881) (lf 106115691421881)) (node (lf 1117015867454554312) (lf 9150593983432754987092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 972878683709308936) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628540137507) (lf 1053947873035026443) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 136353133035596) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442819) (lf 1130534357749841932) (lf 15772442819) (lf 15772442819)) (node (lf 3162411) (lf 8191264172823892541452) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1008922871206674443) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270217) (lf 136355146301546) (lf 14564270217) (lf 14564270217)) (node (lf 16040911075) (lf 1130534358286712852) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 8560027925209495666714) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 119852807651352) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1117015860944044084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 1130500274902138922) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 123151744958475) (lf 7969876238833885413418) (lf 46731190542357)) (node (lf 105015911211163) (lf 112155286732828) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510599237781) (lf 8633977051981774651456) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 1130525566756962392) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 1116987273641295883) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 15435874356) (lf 5570650179) (lf 5570650179)) (node (lf 14832853205) (lf 138003608412254) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 855785094202769428) (lf 4630585349)) (node (lf 24741897609229) (lf 123154631262304) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979607107) (lf 8043699245025388494892) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 1130496975293464602) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 3457387) (lf 7969930273233320935450) (lf 647199)) (node (lf 3959840803) (lf 105559827677208) (lf 3959840803) (lf 3959840803)) (node (lf 16040714443) (lf 900819987743703094) (lf 16040714443) (lf 16040714443)) (node (lf 7315726385) (lf 1103489672657010736) (lf 7315726385) (lf 7315726385))) (node (node (lf 10256632912558071889926) (lf 112155286536203) (lf 8560226095687728234544) (lf 10256632912558071889926)) (node (lf 4362592311) (lf 900825483422728220) (lf 4362592311) (lf 4362592311)) (node (lf 2023647) (lf 8634112159970596012096) (lf 2023647) (lf 2023647)) (node (lf 9445854496202495295672) (lf 7674512142180183867400) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2886000675) (lf 918834388870463542) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 116560715481146) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1103489669972656136) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 7674521151578461880332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 7969930269934786052116) (lf 13221798021)) (node (lf 130304007577765) (lf 102258473926680) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 900819985864507444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900334251) (lf 1130500274499485732) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 3288473613) (lf 3408249) (lf 8560226089090658467876) (lf 3288473613)) (node (lf 65424633159703) (lf 1053962166686400536) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085573321) (lf 1008906378800791606) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 138003608961118) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437673615379) (lf 425995) (lf 7969876249829001691198) (lf 32437673615379)) (node (lf 7084410014100092207262) (lf 1117009263874179100) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12691900403601361141784) (lf 981896875664425036) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1941725) (lf 7453250292487068925960) (lf 1941725) (lf 1941725))) (node (node (lf 55528894275619) (lf 102261292744715) (lf 55528894275619) (lf 55528894275619)) (node (lf 918844288368394372) (lf 119860189937736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17248821465) (lf 1130493675819008012) (lf 17248821465) (lf 17248821465)) (node (lf 3440925) (lf 7674638245168773726220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3539285) (lf 909828289865531414) (lf 1138699)) (node (lf 4228243499) (lf 14630469656) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301387) (lf 1035933474257109044) (lf 121510062301387) (lf 121510062301387)) (node (lf 893005) (lf 1130500274633703462) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 3383707) (lf 7674728331454972461094) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 14630469660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 900822186766958650) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1103509465208782916) (lf 2007157) (lf 2007157))) (node (node (lf 1279038238836817932) (lf 16644137080) (lf 8560226109981379395658) (lf 1279038238836817932)) (node (lf 12953575609) (lf 116559775957036) (lf 12953575609) (lf 12953575609)) (node (lf 50033349713947) (lf 9150621005030519259220) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 7969849198544423469064) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912193109417990) (lf 109957874253835) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 126458065109076) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162274341) (lf 1130500273425743892) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309867) (lf 8191327223218675843084) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 7674593213570546450452) (lf 1597573)) (node (lf 129204227498147) (lf 1053958868151468043) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 7822239236948668891180) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1130496975025029142) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3375461) (lf 7453250302382673575962) (lf 774698310208405636)) (node (lf 106114751766673) (lf 837769590141796376) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 7084387493895012302902) (lf 5436465227) (lf 5436465227)) (node (lf 131407344877774) (lf 909820591069544490) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83417800140907063963435012) (lf 229383) (lf 8781559999676346351658) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 136347495333916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002018649834406036) (lf 9150503900445091135552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 1130531064717836382) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 105557411659787) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 109963377180726) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 972878684514615316) (lf 2483200005)) (node (lf 59926403915789) (lf 126453166162020) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291233317385788735498) (lf 8265096202707324796972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093896) (lf 1130511268944838682) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302673) (lf 3375473) (lf 7453232293481722200100) (lf 1302673)) (node (lf 12282388627) (lf 954873077803057176) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 918834386253217846) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479536) (lf 1103496269726875696) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12282224791) (lf 119852807454731) (lf 1044939579503476798) (lf 12282224791)) (node (lf 4228341815) (lf 105559827677212) (lf 4228341815) (lf 4228341815)) (node (lf 1777753) (lf 8265096218100487585864) (lf 1777753) (lf 1777753)) (node (lf 25502318700) (lf 7231799291609604079624) (lf 25502318700) (lf 25502318700))) (node (node (lf 6644129827) (lf 981884783653765174) (lf 6644129827) (lf 6644129827)) (node (lf 97926090784102505085681668) (lf 128655343566906) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 1130517864806744072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 7453178237092054122508) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3440973) (lf 8781623037976501747732) (lf 1122313)) (node (lf 6936768500368374268044) (lf 123151744991256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162635) (lf 1116992771199516724) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407411765419) (lf 1103489671851704356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 3506553) (lf 7453250308979743342630) (lf 5436219409)) (node (lf 101717107957911) (lf 126450683117592) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 1053942375477182518) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007251) (lf 909831586185822270) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 13690830859) (lf 8560199081786545356862) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1117012562409111580) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885013) (lf 1053954470105088076) (lf 16711885013) (lf 16711885013)) (node (lf 7986864223) (lf 7674638242969750470664) (lf 7986864223) (lf 7986864223))) (node (node (lf 10773348923200854310916) (lf 1116994970222804999) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646787) (lf 128656283091016) (lf 1646787) (lf 1646787)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 909828289194442764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 614411) (lf 3391835) (lf 7969849206241004863510) (lf 614411)) (node (lf 7449600047) (lf 15704342552) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 1117002666804314164) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 909818392046288934) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 3506559) (lf 8191264187117543702566) (lf 10403094675)) (node (lf 136352328261814) (lf 15704342556) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794259) (lf 9150503897146556252218) (lf 1794259) (lf 1794259)) (node (lf 958517) (lf 1103496271471706186) (lf 958517) (lf 958517))) (node (node (lf 156132597465100) (lf 837764092583575563) (lf 8781623070961850581072) (lf 156132597465100)) (node (lf 17248559295) (lf 126455380754476) (lf 17248559295) (lf 17248559295)) (node (lf 1558295504352788506) (lf 1035951066443448416) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 7969876220142187741192) (lf 3252619) (lf 3252619))) (node (node (lf 100067236438178) (lf 954875276826345483) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874249) (lf 14630551642) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076771388835266596) (lf 1130507970007253012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 6051207677487115059220) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p37269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc75952a3a4123af292ec08324b9002e03e823501ae002a6f0d2a32532499c9618de11d313b569048e429bc34b2c0f592a325864a64147873d03260d8416782ef1daa3782967c063000604ca76ace23259e060c07d805b01ae08d413c807d25a23b54068849d25793b5607886b51da94b4639c8087132a192476952cfa4c638ea966c8e5100d4b2e9618eb2a593011c03652c7810e4b1625580d0a5870a3c94652c191a61eea95fc7bb255f234c3d552a3a5464aba95ec0bb0f564aee3bf87bb0275202e35a8dbe8f0b1e1440547798ef239240c58e188ef3060c0c38e2a801709cc39d87390536496c402800b00b61de470f87ef2412084c3248e26a56f01ec03e8e36a55f0a3c04092af03d61cf40c9835d06c20d8c17082ef01c6034493192b71d32388c7598e3b04f2060c03d849d00b6496c06f84ad1da94ae671c81831c414ade75992b71cb549560409254a56f08cc74c52b591c61eda945c05b25154ace0319259817649643c852b1917a1f3a957c73d0e72072411752ad8e7a0dd41708358a5570b3c1b19202a55309bc02e873d0176496c3d583630efe0d643f492a7859e07ca0f5c19303d54a961678358a4f349e43f252578e76495c92d8f1524a64992937c183026507ae0f5926f03494a8e02792a18382079a94fc7790f6e04d2901c29b240607ca94ec8e30fc94a6e47287caa5331d1c3a1873d0e720994134808505164a520f5c1eb0e8e1d0c39e8739017a02fc060835d053e038c132929784d24a560e1822ea52702ec3e5929191ca1ea2947c1930e7a0a141bd835c83d73b6c0f5928d8e7a064c1bb835ca51703ec944c0bb0f564a1e3bf87bb02694a16070806ca50703f40a041eb8182031c9338eaf03d60a1476582331cde08d46f79281809e027a93fc7bd117a1faa93ec13300c649ee3db927991c61e4293ac8e50f6549a622d8438a4cf1cf439c91df810a499a4aac47b08a9083e04391de841b1e143f641eb8e761ce45bc81eb033e06647908e4f0aea49420f5c73917021cf45b7895524d23abc106820f16fa19bc2f0895112a61cec5bc81eb065e49bc1ac835d059e030414782851d263b2c0f987e90efe1eac93a80bb01ae036c6f78dcb24ef01140365275a4a610d43b6864b24e723e4938c8eb116549be1bb8edaa4db0b8c0a0526b8fda02ec3c287aea4bb1cf439d925ca4d31cf439c9267851608aa932d1ab1e4107ae9328e4f030638bc9338eda83c7078c00e81eaa4cf1cf4171837706b149960c092638e7a1cec930c08302d9497e0db81f2a4bb04140b8525b853602ec402925991c61e9a92bc73b0e72037c14d88050ef21e9c05d849f24a14956026809ea4a71cec39c84a524a34824785524f83820802462c6bf0f131e24462524d850a46f2925c04b234d23d63b4878f91ea1e3c473c8e70e7d49260418170a32b1c1c8ca52478dd61b8c1adc3eb097214f21acc35b01960d62908c54d099a18d4908481d8e060f2c2cf851c8f1b1e3440e52458e06157c39952438396073437a52418e0215ac31b872e8f17144443a87250f16237a91fc3af093548f60aa8178a47723543c788f524731c1c3b5523791ae48d6475880ea4670a5c1b352318e2e1c043b882f90e6548be41e8368a45b0cbc1b4522b838a00b2914c04f03c9489e387876a903320d447b8818902321bc47588948f0f20441b487871071489616491e58e7e479440852238df21c92466c8cd0dad48863eb887191b621c243ec87d11ee1f4a3e2c78b0f89487e02981e4a43b23dc43e521b8fae486646d8810a42f009c01485f2908b0a2411444f589de13d41df8017108a238c3bb52158d0216642248490a4271d9c35e88f511ee22fa908c72109d7170446c88db112d138627080c309d5483e29c8533021d4836075806ca417040409251b7874a46da904c08709660e9422c520781fa04926aecd5d1ac718943178d629abb35843158d5c8e6f1dbc39b5205824a009c0f352038fca4806471880486471cf41948322a3ff1cf419151fd8e2a1cd28fdc32b0eb947e606180cd034d47de38c83eaa3eb03a403751f3917a1ef28f8c4b323df0fac8f6c60b0c261bd28f5c0c9005947a633a86fb0c02479e39f88a323cb236c47641c5838a071c37a51e38e3212cc1f551e1810e1ce46e191df896a11628eec7150e5d476e078842900dd476607491d7832206928eac4bd01a1474e2ce8496a3a31b94377853ca39f03a40c881a6a39b03a403651cb81d2108c037488991c622228e4c0fd024d06be2ce849a835306bc05f81a8986730cc1948cf2a38f173c8e2c4af09d1470e15391c1819606aa8dfc42500e146f607791bb870e0a9a8dcc2870d4d46de04384b308a146d6371853c8b9b17642e9875c8b9317342e4875ca36736ec2ba8dc2a36314f438c91aea34b021c1cf91a4a35f12b420391ad873a0faa8d5c1950b9e12bc2dd51a9895a104c1f551a781da107c03751a588ea12ac22851a38e7e0d9c47488eb106d468638585510e49467e39f887d233b23dc473519b8df21c8c2fd88d7114323ac45047ff8e7e1ffc46388eea3331bac36f8685232f16743ae51878c3a461a26fc4d709be03428cac72323271da48c8c8d5231f23dc47a518d821a05aa8c5c6f90e161c9227ec4fb09fa00b28c4c67905321b0a8c3c1c90512081a390c6f90e41461626484cd1ab5) (ReplayFast.packedGroup 6 0x1e0c05d80db279a0d9400b8837072e0e64465c8eb11961b5a9f6d34301f6060402c93ed27df4f9c0f953ed819a032c39c93eb84fa1a9477753e9825e032c97753e78fda22443df813aa7cb4bbc77453e3a78204bc37686e3065e0b4c17b93e2a6d701ec13d80cb018a016439c873d06160554754822f04564e840d882311bd207cc06a803101264dac3f653e38e7a0ccc5ce53e1832a39229eec5d5081e13a2653c0fb00f6168409781810dc61cf437585a90b464af4653853d0ac22a7c0308ca0a7770cdc9dd53c18196033439c93dd27814f7e39d873d195e0cfc67553dd832a3a2c065812f25de1d9473e53db80a604929ecc059006a018a9ebc68d19a54f561858346a7a703340659324a7a34c2440453cfa4b201aa94fd29f0f214f3605f80c5005e00c401b8de3279a3b729a1c0cb018a1ce439e81b1036e4d0a9e6c48701414f2e757938d1cdd4f2613b826d1d694f1e06680cb0e72129c79093c58c3a1aa29e1c6491e094f063528e92a77f016401b83f900c94ef613f8eaea4fb016496788910fda07cc008800524f94b3e02c87990f7e4b3a929c4a924a54abe95781f6a7771cec39e833319494ee645e882ea76f02fc9dac0cb054d4ece75a82d31c414ec607d818300fa0c2c169815b270e4ebe96087cca75b480467853ab8f5e08449d4c8910fed4a5639c873d1cae3a5c0429294a74f4e9c727538d83864e329d3c30b1d5d21264698848a74b070c13253a381fa49b29d0c0810e721cf4124822aa73f0a1c352539d90624e6e44887d0a7334b5405d424f809e093c9cbc1c303c14e563d480baa7273a5c1858eb4a7230214568538f96aa0db29c6c7390e7a0214122822ca717016406a809300ca4e2698487a0a70f03ec0995385861608429c1c28506b94e0603e8210a6671be4999537f86660d9a9bec7470e861ce439e826904ce4dee140822ea6f31b3c3b54ad18e721cf4568482191d620829bbc8bd0fe94dd602981e6a543014c9505373870e0bc29b8c0ef054d4dbe109809326db1fdc9b5c8910f454da604080e504aa4a029b3d28f1c714d9602491cc96ab203c41c4ad183920a241174a6394c6045408c8b5494c72b4408e8a62a6c70a0c0ff53618e464d7e39f88d711d623a29aec04723994d6e3528e4ea6b303f49abc19102814d563528e2e8f171be4277854b0f154cce3838722a50f009c00d81e69c77084c94387f2979f23e443fc8eb10fd236620884e48e4b4b043f9416d8e7a1ce45df816d179e0ccc1b49333106d05b6392816d1c7a0ddc71d416d8e761ce44b8873d02d9207e0a381451b351c9640f812f0e721cf45df873b12e21bb4371832f067e2eb417982f9070e305c5cc872502db063c0b6480f91b62362392c7390e7a2efc15787070df21d1c3a18e3926aa1c9446b88eb101e2084163831503aa08cc104826117014d5639c8a7f103e1d1436d86eb0a7e152c2a9814717f22f7c6d1851d079e47329a9c7af0175207e39c8b990e721cf45df86ff055e207c1648a7f022a2bfa9a8c18f24c5207e9a887390e7a2efc157880d11ee207c1888333179e4cdc5d688171082238437f89710e8a1b6c39d86eb05f2305c53f87070e4a14fc2a585510aa62fe46048bdf0a3e14740d083cf02da481c70c53519c464d3e92e8e3a90df23ac437533391d62084999534d8dfe0abc164534581d64b22999c7390e7a4ccc5df5343845e3a6a900c3630e721cf49a293428fdf1fbc900829aa69706dc96ed2dd24bd4d263b28e48a68f0dd471d5345867e1ce41998cb2a6870cdc6555341842e1fcc46987e925964cfe301869ea67b0abc163533b9dc6129c777533983320d828cdc627233549760cb925ca66f0ad419f8310a66b038c92a533386220abc5cc53318e720a4c98cc4b10d491ece3d988e50f25254639c895126314cae37c82af0622207c47b88d50e454c6e71b86491c8546ce8d98da292a3499c0c986e30dda0a4c39e836126364cc417a925d256e4cac1ae83630e761ce45b78b7912a21a9424e84b7096212f42d5925b01be3c3c78085751c8916ae0ac85ab1c914cc614987390c3a1a82997c739097a1a92996c4b101a14cae136826f1ce54ca607092d2a64f0a4c992c7390d4949b60ce926ca6470334352531ba6360a4c94653218036473298fc377263b03a40d2531b8e724c665c0868b03d54c5e109929181764a443f84e5391c61fba6ebce531bae376a98ac6b51e014c4e39d873924123a8a3bfc05d04e602ec3d5877f0fd21a449654c138d16304a954c08505161cf439c822b045e08c40d892a8a6231924600530f91a61fa2986ce1f1be636ac985c1430265394e11d82351ca54c264698794a5e3017497853078d6a3a1a982c05b02694c0e3248e82a6031cec39c84a725ff482474152bd80b64af297ec8f7103d4bee07892f98baa06b297bc73b0e7248226ebc2331bad4bd602391f4a5e71ce43488ce2a5e300cc03152ef8e7a1bb43718193251a0bd41b052ed91ca1e7a975c2cf24bd467636b873f233a2322974c78f0ed54b9e37c878f24714b9629c8f0ea5c714e46f452e181ce4a0296fc07d00ba06dc96592dd84264b6e3f392d991ca1fc2957d2af0fd14b5e02e92caa5ab1e9c471879ca5a70204022809e92ab12ac4aa52d18f5602ea965c1b703e92556040873b0e722552961c027045d3ace39e82cf06b2)) (q (ReplayFast.packedGroup 6 0xb5c47186031cb550b602c925ea8531d94785542381924a342ba8f0b24a6061c03d800b00b21ce439e8ad1045e3a0c01381b104fa02ec3d588d30fd207cc167814106c2501c1698ee2a51b1cec39c920925194d0698487f2a51b50a4946807b00b21ce47829423096250b4135828705220a4c1468ec51d163ba475480db036e0614a188435268150c6258942f80b2509e39c9426a85b5074a11d4291e0a01ec02c87391e1e037424f9423019e09ac1488293051a3a2c7748ea9036e0614a1353c586ea3b5a734c0590e721cf4568822f1d16070c13d93c51cd150a6a118575030e01ec39d8739241250a2a15c0db01aa377aa14c28d05220a1c13580cf00b23a8c75e8e8301b606dc39c869f0c0616a416b51b5a36a02eaa13d33f05ad508e39c941b89761a92a0cd28f1d794fee3a387430e721cf4042822b045e03440e1941aa51b05649fd928d05265064774528da8323ba49468ed6a83b12c499253fba7f6507414993fca83b1ce4a0e9422a84b08cc4a85423a7f615d47718293251a3b4aa10d28f1d89506603d87390e7a0c2c754808515a20a34a0c822f1d163c140d8827b28424c64787542180b21ce406e849f05ae180ca0fc4bb0d51507625b86a4a82f038c06853fb8aea056403d87390e7a0c2c9fd808515a20a3411781b128324c64a0b541b81ce09a2a0cc73d010a1ce4146822f00561cec25b8458a82f016439c8f011d0612ec06e84a104f61aa4a0ac60305ad502613586a4a7f31ce49f9c28d0d494f1605d8035236b1eac984806680171ce406580cd031e4f1406a80dd0016374c72289550d4a4fca005c0cd01961cec39c873d0326065497b91b5264a50540058ee91e0a3c841858b22801750548da92f703261cec39c873d28123424005876527f1002ea048181031e002c9c892b7236a06440c99415019603349e280dd264a503c3e688d30f7638bc07d8f15032a016439d86e30e7a1bac29e8135081e018467a5409832a064437186eb0a7a064c06693c501ba505418594091dc9505606580cd00164c949c88eaf03263a6c0ca94138eca3aa28dac19503221b8c375853d019a4f1406e92f7236a502478051b5832a06443758575236a4f1406e81951e1e0334a04c0bf27b94f1e2ea84e8a78b002c06680cb0e761ce49e39209278a4fca9e3c18f00164e4495b8181019a032c02c94090322064c0ca9401278e02ec3d488e50f961fc442a93c50e721cec9049413281e503407d816106160c346ca8ee91dc619249f7843d002a0e5c1cc875f27d2084aa07ce2f281e3bbaa09ce9b28233aa43b28eaea81f03ec1858160a81b3894713940ba7ca4fba9e1c76527851ec63d880baa813063c0059391256e060406680cb00b21cec39c8193032a4ff4a0093fb278e02ec3d488e50f961fc442a93d3241250146cb93eb8eca3c126cbc30b0c9215d42bb93e5042a085c21d8d970ec24faaa03ce2b0aea389aa02cf210aea4942a01ce2f094e389a9ffd391278a4ffaa00d40104ee09e49e28eeea8034e4474d93c527794ffe98984a71d5d4fde9de93f6a78f0334065873b0e724c9492993c724ad494639d873924a14ff639d87391dd248242ba8ee2a7f74c4c2ba8ea8a7f3192477153f79d3609e477753f581960a92707ce2b1c1e37a407d817302b54fce0059391031e4fc60b6931b1c9d4fbe324843ea77b09dc9de52ada55a3b5a9f6d30910d14fae0df81bd27d319fc8ce53c58e724f129f2c2770616004c00a8161086e085a9e0c7a701754dae9e482711d354d6e39d8739094a3b529aac73b0e72129494ad2091dc549ae935827d04fe39f2935ce9304f63bba92bd2091e09396e3c88364994f1d9474d42d18c923424109843d087e0c343af82d096471924684400b8322002a16bd26b03e9002e00580cd01961ce49aa800b032a38ac065876525de3892168c67f072e0e648ce400b8dda1b8c09793c105a2002c19782f705ae0b4c65380fb04f6060402c81951cb62c8c74cc1b327dd396e39e8ed71d8a0e1c9ef936b193d0b5e9e082d100160b4c09786ed0dc60cbc17b8ca700b2036c9e982d7032a3c8403d827b0e7a396c754830b1739396e0c080cd0196031439d87390e7a08bc115802b0462116492d84a71e090b5e02c827b05a6036c9e98ca700f6063c0c080cb018a0b5c3b287390e7a495c9d382310455329e0c780cd01961ce49f0876526b52c8e06582d706164a54653838727be05545914ca79d324e3472d42d78e761cf46538ca48017063c9f48e3d278204bc065819527ca0b449f68ecd00160b5a9f1c0cb0d490b5e0c782d71c794d0e3248e9a85af1cec39c92091dc615d45e4400b831e38f403d8181017e032c06280590e721cf41c393b301b609bc9e98eef0952496c118822b1d36002c1198de325023972168c12f031e032c9f1819505a24bbc71e42d1819604bc9f193e52782033437686e30e724fa417b93eb268603ec03d8181019a016439d873905a23b9406e84a101761e9c3d487ab11c6239446987910ef621543f481f50c064824771857505ae0e44003836587d60fb403342d7817e031402c8017087200bc018845b0142378a168d3ed1d9a0b5c168934301f60d8c097805927e207d43f6889125ee3b8c2528364a7e3033406586e30e721bac30186a91dde1814776853d279b1cb417f43659b2a01ec0c080590f5e) (q (ReplayFast.packedGroup 6 0x36c06e9449251e5082710c1531c425134759828f265e3782710ce210e76054c2d09433289651348d5807b0e761ce47438ec11b1e48240c18f01094e1dfc9548ea4a89b38840a981b9286d512ea19868703721cec39c944d2677482499d5433a86606e477793271d654f3e9938eee9d67054c0dc94491c4350cc0dc8e21248e3bbc2518eb31bc23ad4139944a9d673884141928f037250cc71092471dde128ca00944a9c43054c0dc93cf1dde128ca26928f25ca14e435a807b029e4ae471080fb1d664af2a26d26b2897054c0dc807b00b2502629c852b1c4a3b9c07d8183028e4a229e7d4330e7250240dc94330e761ce499393cf2412127c77153cf82a606e403d80590a7214ac7128ee70306051c1fe93cea8931cec8d58ee4a88f03bca1f54378e7646aca1b54458e761ce4a21c08708b150ce25c8152a5cb09cc13e8e768373054c005873b0372034c06d80d501ba50849e2830b2866020425c943f25ee46ac972544185a6192465552e589720cbc2d086ed0dc61ce439e8f0125ca363c74382f705a62efc65586491e2950fe14180d0a8671cec8d58de6a8431cec8d58ec0a78b1cec8d58f0d9bce10c47524f039d5e10c46f741bd8f961fc442a81bc83731cec39c920903713a2639c84a3278a494270dc3f309a12abe043873b0e7211641cf84550e860a0ca1680d101ca06ba0dcc1b9030a054c39d8e89093a2abc29c852b1c4e3c0c0a38f0d248e3c2c2518e1a9e1b389c13b92ad1d052abe0a981b91d120c2c24f84350b421cec39c873d0a5646ac5578d8f028e3c32744c1b904ee06140a9807b00b202ec3d487ab11ca234c3e587f110aa1eec74481bd0a72389c07d852b026a051c7814e89837209dc03d818500b202ec3d588d30f76054c25c85ab1d12491e39c93c48b5701642d5852b01f604d40a38f1a9d4f0a0c9924e8982a612e40dc827700f6061402c80bb0f56234c3dd8739037606dc0df85ab1b271d8434f4d8fa5ca38a23b0c059282916ae29c8e2e837f061403d85aa837b0c2c13b818500f61ce439e857727ca192421d821713ba085422d867f002206d40df81bd04621d840ad8091233a363c6c9804f014d22ce45988eb11f21d9a70ec4af097a3c520dcc73b0e7248240a9873b284206e425184a71c3746ac78041b9a84209fc0c2815300f6016405d87ab11a61eec0dc93911b2314e470f80fb0a5604d40a38ea68373508413f807b030a016405d87ab11a61eec0a98e5b287e06ec0dc85390b56389a0dcc153030a09fc03d805901761eac46987bb037615dc0dc41bb80b214e470e80fb0a5604d40a38e888373021413f805901761eac46987e90f761e9c4718805065e1bb437187390e7a14e429582f72766386c11682310536480434482d703ee06e41698d910375386e3d588d30fd21e9c471879100b200ac0d881c303ea07cc30182d3248e386c1f69432a76701649d98ec31c42051c09c543f810a054c0058281287b12e4a1dc0ef01a1396e13f807b030a39cc29c8e5aa843054c9d0873b1e16508424f9439a3563c52a10ceaf010a2b44749832f24d6061403d85390b5638ba9e5c7ab11a61fa4757808515a23a4c197926b0016016439c873d27960a040d9822f03e6009c16782d3028238ba9d0c739097a4e849e2c2910d494e8625e81851b2e4a3429c852b27f239cc7538e1f273f051c956c2d324f94a36138827b1ced3c7e25e818500f614e49fc8e731cb716ac70f4d97897a2efe39c939e8b5703ec16992bc82a71cec39c9209251a396c790807b1e0a054c06d80d51d8a37a49478ee908623aa4324830b0b560a0c8de8ed68b57036c76280d51bd210c475480af1e423a2c0db82170fe6234c3f48691015e0164965443185024e820a9d28d1cb63c8478284a702a63ba42188ea90c9216ac74592ad1bc116ae9468e5b1e4210c4754807b029e1ce439e8d971d8a1dfc2d58bbe9b2f002c39e8285278a0d72218c00b00b21ce439e808515a20a2c9338e8b045e0d841ae823104fa06c4167836303e61f944718805053650820a9d28d1cb63c84253807b00b2061413f80bb0f5223943e587f110aa054c9c88d971d51054e9468e5b1e42129c03d818500b209fc05d87a911ca1fc474581531d52192418581b7042d054e72d8e8b251a3c84253807b030a016413f80bb02a63b1435a86b31e1e3c7c21880c1019e1044272845b094e02ec3d488e510aa1a2c348843b002a0b5a218c00b095a4fea0a9c0850f5223943bd87a711c61e7472d807b00b21ce439e8281274208ac1178de9046206c40189429012610c40a98016a86f4a3c7725433806a019aa16c087285950c61cf80e5093550b625580f301a1396e39c873b2412396a777c1eb1ddd50a601880969cb715d49469253030e01ec7858e5b285a3a8ca148ee3051e0a14a0c9432a85315d49469428a85b396c94685751e160a2c3b28ee2837702ec3d588d30fd20b5c0fb81bb05aa1abc8ce4e5ba51a15d47859253030e01ec02c8e5b1d4609e43b28ee3283202ec3d588d30fd250c4a16541981b65062a1ac3871da5508e06182a69cb74a342ba8f0b24a6061c03d94352846396aa1ac0db01aa3af49d08de4a8673a0c3bf8ebca8634a3c6f0542d84f2002c39e8e830eca3b8c1b082cf2859396e02c87390e7a0214568822f1d0600ac0d881c304fa398405d80350f4e) (ReplayFast.packedGroup 6 0x21540a9802f000e0014018843927fe37bc22d8231014d4ece97f926b27662aba9ffc07b00b202ec3d588d30fd2054c92d81f3059e4eea9d9c07b00b202ec3d488e510aa1fc43e587a711c61e4497f8153029e1ad46c8d2511d5e4e9c9f28d91099210e2557c15f25fe054c03d80591d6a3b2c557818504fe021456880bb1cee1eac46987bb25cb4b9429c852b27654bfe97f93d789764c9a97fd2ff278712ec92352ffa5fe38960c281831c494bfe9a184bb00f61ce497f8e7d27f209bc99f8e9aa5ff01ec02c934304e202ec3d488e510aa1f2c3d388e30f2212ec0a9873b0e721a7c9e1830b1b220584009801109921d8421c92fea78712ec39c869f0d4a0a34734860f07fe3ab29a1c15f00f61ce475a818509764fe49238e971cee4a3499fc1b71b254c9675a8ecb25cb1d947624e6980f61ce4739933f289d365635a8eee9b23054c03d805902c2000c0334aaf8e761ce439e939327863b2a34bd26b25ca07aa1cbc30b1771057e0a9800b0e761ce40af939105060e5c24e8d9527fe4c949298d911dde129c55780f301a21a5c5184d91a4a6054c005873b0e7a36443af4aaf8e763c3c7808aaf0b75365624e84a3093e491c9284397872e36540c2928f286e4cea6cad28f072e057c141939102a601ec005805927ae4c94a0080bb0f56234c3dd8e691b2a4d0c6534e699dca3bbc079942d1cd203429a1c73b0e7a4d0a653cca71d5d4f5e25c84bb27ae33d4a01c7650ebd4f5e25d84ad1e294f2e05d94510f514d0e18589d50eca03440798f149d4f12f42588f0e872f0e5c0c28183251e389699d83998a7238921cbd28f0732057c141815300f6002c02c873b0e72500405d87ab11a61eec1cb92471b2a3bbc7749209287a39a69808ee29b2b0a0c9c8815300161cec39e875f1646364618589d528792c8e02c8d908ebf1cec39c873d1d523c84904830b16463c121cbc07b00b20e640af8283280202ec3d488e510aa4e440a9873b0e721cf43af8e691b2a3a6c7779209072e3b8a734c39902be0a0c9c88153029e002c39d873d01de03444ea8765274d1d7e1cc8ea702bd117e2308a0287334a3c1cc84b926750e660af939109764fdc0a9807b00b21cec39c873d01761ea447288551cd2365474d8eef241212e47718ee9072f1924a268d09087a0e5c1cc830d0ebe117c8ce4e6982be4e4425d93f700f6016405d81530e761ce439e8e690eca4d0c18593c38d1634229a1c4b91d514cee0c281871dd14abe00280628b574abc05d415fa51e057a168c27524bd057e39d873902be0b4424e8bbf26750b462d5815f05a2363ea248ee885a316ac0af8ee501e6365473e815300f6002c02c873b0e721cf40c38d8f177e49ac77780bb0f5223943f8885524123b8c98080d105023a6c0db82d0a6031cec39c8085268628c26c7c5ab02be33d62568ee482bf16ac0a9873b0dda1b8c39c815f093a33d45df92090a720bdca018d8f26020b4c9eb4d8f8e7650e267ac73b0e7233d49298f21094e495a67ac49d177d057e0c2807b00b2057c25c8bbf24d602ec3d588d30f7606ec0af85ab09722efc935873b0b4206fc8d58d8e82bf33d45df944b0b5633d45df926b02a61cec39c873d2412057c9e5830b278634229e5c00b1c431d947878ea901e650520afc18500f6016405d87a911ca21543f887cb02a61cec39e8f1527964944079830b036e4f9421c89d502be084422d8091046202946f74cf58b5612ec2568f0f0eca3c522d5ce210b5633d403d805909722efc9359408a8a3239442a45ab8b56388624e84a3093e2efc92845ab830a33d40a9807b0016016439d87391c422efc93580bb0f521eac47288d30f961fc442a87bb0b5606ec9048539037e503472d80ef282b021414080d09e2f021c22a4e21897233d60a9807b00b21cec39c8cf528663c5c7748e7d030e48247718bbf24d63bbc05d87a70f52238c472879110aa51341c880151c420fb4a0a83eaa8671cec39c84a1093e495a78bccf5177e49aca2587390e76482403d818500b202ec3d488e510aa054ca1983fd28a23c5ca2a818500f6054c3d488e50f96503c2988f1aa8a30fb403d818500b202ec3d588d30fd21ea447287cb02a60e44009801507d60584301833f03f150ce39c873b24121ea4472885502a601eca19945328a251569f793eaa8a3002ca288edaa8a71ce439d92091e2f1ea4472885502a601ec78b93caa8a303bc759544f80b202ec3d388e30f22019c00282d6a7d303bc0d34cf582a601ec02c873b0e720324067849d19ea3ba46ca8187241212ec771926b1dde02ec3d387a911c623943ce87cb0fe22154a268007002600541cb839902c2513c74d830d0c92084c21e875f27d1513e39c873d086208ac6f1823108c2025aa26d3ef08723a6c23084311bc53c5e3b28f051d5210e421884611bd133d602c84bb093a01ec0c2926b017639a4a258cf507fa12740df87651c5614c478b4e698f5223943f887cb030a01ec92893cb27ca39a2a25ce8b0eca3a4a67ad43319e939a63d488e510aa127406180c902a601ec928843908b611742308efb1bde01440504cf58e721cec90487a911ca21540a9873d1cd24f2c18583e119e939a60c2849d019e03240a9807b0eca39a478293ef1d5150ce3d388e30f223882759c3870349388602c800700cd06e66f184311d35054e0a981b91c42)))) (q (q (ReplayFast.packedGroup 6 0x3fc1179209037712740a9816d00b206ec03e80bb0f56234c3dd8d8f0c923a0c7138b231c09363e02c8e2f1c2e2c8c74941bb893a033c064805900be06ec7398e1f00fe0b4c05d92bf261933d606e849d019e03240a9816d00b21cec39c873d1c9e482498d8e43271a10c4115807f1c62374c11880bb006a118496a8096977f192470f4b2385a64c2a568c739050e506a4aac7450e761d0c0418081010e374c24b845f1c851f2e13d8e728f5f020ca1d476182a6002c06e92631c891a5e2588bbe8373054c005873b0e721cf471e8e9b010606e20ddc15300161cec39c873d1c863a8c0dcd2c302e1057e0c4818d1c564974724415380161cec39c815302be034c06d80dd037206eca158ec101022554a0c8397254607aa1cbc293265906ee94781b98372054c0af80db01aa03740dd86970e761ce41cb8de31dde25549888ee2872f1cf439d8153072e06e60af80db01ba06ec0dc9421264906e60af80d50372057c06a80dd278a06ec781800b1c42054c0af80db01aa03740dd84ad0d2f1cec39c873d1d823b9478a8f0d0616342432487ca83771a5c2588bbf02be036c005873d0e76054c06e81bb072e3ad234bc15f01ba035406d81530e761cf47608ee5072e3c320afc1530d2e1d8434b815f093a4c9a34bc15f0d2e1ebc9aa8d8e8f5f1ebc185873d02a61cec5dc4aaf846a30aa42ad3bb27bd1ebe0af873b0f5e494c42a8aaf094e46ac39d873924ad2abe39d926490ab057c34b873b0e723c5425387cba4123c023d7c15f0f5e3a6c98984a527423aa23d7c49d27f106ee7608e97051a4fea0afc15302be06ec3b0c1eb0e761ce43458c0083771ce40af82930d2e002c39e8361155e06ec136876126320b3c03d8e8705de38a407d818325791d8655781bb04da002c0af873d05260d84167869700f6016439c925f0fda22443d780bb030e3a9c35241bb955e1a5c0af82932662002c39e8361059e0d741b180590e723a940428ad124ce08bc7438231036209bc901415f955e1a5c0af815300f6016439d8739254e06ec9c8936b01761ea447287cb0fe221543b08b2319ea3b9477792091dc64c0432493ef087a005422d8213046208d46f180e7014933d69b592a700f61cec39e830b13aa058467a801101f203ec1088231046a08cc97b8d95281a1d9429c875e9b2b385c6f78e6f00a6394267ac73d0e761ce4684868b1e292c8e3b08697254e01ec02c8aaf02be06ec9c8936b01761eac46987bb1d363abc0a98b2328051d8634b92a700f60164557815f03764e449b580bb0f5223943f887cb19ea36543b08ee49b2b0a4434b815300f61cec39e830b13aa058400880f9042208c411a8233283a382c6f38e65248e014c061809e99eb4e4475287618962491a0ddc697254e054c03d80590e761ce43b0926b01761ea43d588e511a61f2c42a87e9037633d47728e7d1dde482477192cb27de180c1c991af1db933d60a9926b0e761ce439e830b1a124bdc67a93031d2533d634b92a700f6054c185816101ea002c02c925f25960b3c3488141281d06ee34b92a700f601643b0926b01761eb445e888d0f52239442a87a711c61e440af815300161cec39c81bb1dca33d473e8e9b24124fec77180c11b2a46bc76e80370726019c21c83ed07ee116c77384e30a5616f42d68ee89b2b02ec3d488e510aa1ba437186030c420b5c208926883771a5c953807b00b21d8493580bb0f56234c3dd8e5b1d2606ec6ca4e5b8d2e4a9c03d80590ec249ac557815325c2396c04292b90c061a44557807b00b202ec3d388e30f224944a0091af00ce3bec1fb8f1a9cb71d840a98eaf1cb6500a970cea51e2a1a4495cc08501761e9c47188050e721cf42d582d7059e06c49dd822d1cd308c414d4e5181ce027a6cac7651d151d8634b92a702be01ec39c84bb0ec24f246ca8e51267e39f2728c07b00b202ec3d488e50fe21f2c25d8aaf02a61cec39e830b13aa05840088211046208d4119942f1ca1365634b92a700f6057c3b093c909761ce499f8e868ec312ec3b093f91d351d866ca8697254e12ec557827127f24c4c7398e6907da01ec02c80bb0f52239442a84bb02a61ce4352869f01821d84934c4e5002a49a2953c18528924cea728cdd925c23942744c45b09c9365655786970e721cf47438ea51dca09ec042828d045e08ac0c281b104624ffa557c69702be054c005873b0e723b046ca8e891d962abc951c4ad25464c4474b52a385164fea744cd95065e1a5c0af8ec10d0e12c49e74d9582be054c03d80591d6a06149a18ecb04fe02ec3d487ab11ca234c3e587f110aa1eec5578d952722502c74b4d959d6a3b2c0c292e51ced1a5e0a9873b0dda1b8c39c873d0d2e1274251849f286649447449327241214e47718e8327420bdc7138d9186160b4c6524aaf8e761ce49514697a5fe2abc0f586b502be4bfc5578de103d61a5c03d814f00b239dc6c880bb030e4ae429c8ec49b23002c02c87390e7a1eac46987e91b223a5c042828b045e0d840d892a69b231ce439d92091d7a054c9884aaf955e1ad497f93b327224fdc03d805902a62abc6ca818501761ea447288550fe21f2c3d388e30f22053c6c853b39c4a4bfc5578d95155e1ad49d9808525fe49ac03d805901761e9c4718791155e4944749940100ce0ff478dcf1b0a6206fc717540180f6016405d87a911ca) (ReplayFast.packedGroup 6 0x117a3afd41106161d7c39d87390e7a32ac652864928091ebe9e9808a8d2f0644045c08b00161ef46d1408b8116002c3de8db4811701ec34b873d01161ce40428281045608c4218938d030a1f2c3de895488bf1d0c3a2849708be26cc3d782d31d0e1ac474747af8f5e1a2497949b39d260b4c4d949f381d6007420c807093671cec78a8f03280a118465e4955801605c46dd47cb81e612b406847bd8116021439e8739050208bc00e80eb01a20f8403841718016372c2538da900ba05c23d7c73b0e723344671843319811eae25780d08ef3002c6e586a98eca370a34bc08b09761ce414086a488bf1d0c3a284970e761cf4a038e291ba2118467d833f197907ae00e806c82e3002c6d48dbf1b4e366413d803b08c203640b6d399012d022e045816d1c4a4fc20b6c16d1c7a365c0af416d9b2e4cea045d2b7001607ac0b693f108be022c6da8ecd01d63aca045c6ed0dc60bdc0b887390e7a0c2c0458e831c4e3c2c02e81b701f60b4c655869527ce07e2045c6ed0dc60bdc0b8830b0d2e03ac04587390e7a1de418587390e7a0b4c3d78e2324021aa23afc7ab0ebe21543b283871db51eae2ba940705a63a2a045c30b0e761ce439e89b3136a329465584350f5e192421b80fb1d2606dc0df813b0f7a22f43c087f5002e0844017808b0462027c6f747799d2619249008e7b0d530e1c678469780161ce439e8da91b3e51046e5445f82da4fc40f581710e763a6c7518e731c3e3abc2539413037e46ac0058dab01d61d143a18ea501b2376c022845f09221a36206807088bf011404080eb014105b637686e303d60bdc00587450e860a1c34b845f02da38f47218da31c66386472280eb05a612ec06880810d1a255222fc697050e1bb437181eb05ee1d143a187390ef212ec354860f08be50f4040852b07c6125c3d58ee328923bb46f18ee708c20fec4f947ab8e761ce439e830b136a27544ee89cf066e10cca1a89ca88bf1a5c14386ed0dc60bdc3a2873b0e861dfc07580d10102125c3d58ee327fa3b9422f8de28f571cec39c873d061626d44ea89dd139e501c21982d31d051dfe37686e305ee002c39d873d1b52367c6da91b31b211de634b82870dda1b8c17b800b0e8a1cec3a187391b563a6c7518e731c3e03ac16984bb01a202044e389bf0d1b125c21989b683d707ac56893f10ef2476437686e30d191de6005873b0e721cf46da8dbb1b960c2c3248d090a7246ca346c38705e20bbe990814083d72b440ddcca70a723aa203ac04b00e906e6022928482e305c413b82751cf905c63e58e9a82a73b4c2ba8ed6816b0a1c153400b83724a3c00580b5037606e2005c00b24c606e405a800b0e7a0a3c1b082ef272205c43bc8bbf164502d639c873b2412363c67a8171015a02d40dc81530016016439c873d1c6638e40f5808524ce0a2c117823106ba0d840d892aa83d706e439c8b230526506a0ddc1bb1bc105c697b81b902e207ac6f093d7037107ae94781b882e305c46c780db0372054c9b34171837205c413581eb24ba4bba0f5c73d0372002c135835d02a638cc13793471c7105c60b881b902a605b43bf868d03d51dfe0b8849d264e06e20b8c7ab0372364c145817100fa01fc751417182a605b467a81b90f56364c14582930ec207ac02c80bb0f4e238c3c881710c921dfc7414d93a4ba4bbc0dc47ab99ea06e419781531c72390c71987ab093a129c9e747ab82a6390c03f81b90016016439e80bb25521eac5918e3711a60a4c3f492eb06c133d60dc815300161bb4371873d050a0d741b08375269e0bd25dfc4bd248d06e60a981b91b1e38f20dcc73b0e7248240dc41bb896e491a0dcc1bb03724e446c78b22837306ec93581b91b1e054c7278e391c8638cc03f84a7177e06240af85391c312efe06d815302da01645df8e1905a61a242d54bbf82a614e49a447af977e38ba3b0cebd1d2e192476541bb8976491c25d81b90016498c0dd445996e20ccc5b741bba51a054c71c8e431c66036c0dd85390a5638647238189273d06ee0a993f91c6e06dc03f8e3901b61ce40af8e4926b6364a0b8c73b0e7a020c005817101fe49746f98e1f037639ca22ad3c926d63a5a0ddc14325e106e60a9816d0e761ce456881bb1dde06e43249294837306ec0dc82811d3506ee568800b0e8a1cec3a18739037633d49c882830f5e1d8459184bf010e115422c9431287d33d639d873924122b44935800b24c633d26c7c00b24c533d60a9816d001601647278e331c862c8c03f84a7010a4e342188281287a38c46e9815f0366035434482d69647054c9f841bb964606ec0678ad127221d8492e873b0e7a03240058171004e1bb4371936305e6033c8de476182a605b40058e451c9e50b498d41bb82a62c8c67a815f019e0324568800b0e761ce439e926b1b1e49740b8802701ea03fc1179209037612b43b04d8f895a391267ac0cf0192054c0b6800b0e761ce439e84af1c3a12d47228f0102e21924013822f1d492c8e06780c915a2054c005873b0e721cf425c815f16464e449de8cf524ba05c401380ff040248249c893bd02a6057c06e849d02da016430a8d8f00fa02ec3d388e30f22365432486b11e11365606e80591c5e385c792803302860ffc0324d8f9d5e1ac47564b2382a612e40af8ad124d6037406780c900161cec39c873d19ea49740b8802701ea)) (q (ReplayFast.packedGroup 6 0x3a743b0c49902e6118c583439980de4e443a3874301de0e640afd36502be1d823afc75f1da51d86077828305490e66077828307320a9a22cc19101a110c601583da8733002c1c38db28423127c2538f1483d702ec3d688bd111a16b20ddd291042d057e93b826681170124906406f811601bc0af81bb27e2002c2188da2837738e439d91ab037639120afc06f1c8601fc0458e3d1c664a340af8e390016368c3a387430e7a4d942188e311c6e0984119845882bf38f40af8e3900ba39249ad800b1b460d8c9b28e310f5e06e46e941bb897a1ce435d869f0c1e3932037c08b00de3b8c75a81eb1dde06ec35a944883d739f475a800b1b6a06eca2481eb26ca39720f5c4bd00f607ac0c1839883d706cc06f849f04de0174a1341bb9dd215d40058db526ca10c475a8e5d0e8e1cec3a18e9b04c208cc5bc4171809201c2037c08b0e7605c403791ab03763af498a8f0a8377022c0b8873b00de46ac10881bb03d510d68d5877883d7022c0b8806f03d610d43bf475f8e721cf4185875e886b1cec8d5819504224c743bc4211a51a061403d8ecb1d263c5402e849f01be02ec3d488e50fe2084400584311b9508460058dcb01d201ec75793a7036e0844118823525a637ba0f5c73b23564a340c2807b086a1d840ddc1bb0ef206e49b280e9010a1d1c3a187390e7a07aa3b0c07b030a4a3421a873b23561d84983873b23561de49b284a706c6061403d81b900ba1ad46f387af1cc91de6005880a8ec30a540ca800b0e721cf46d78761272603a44ee84b901a110d61b1873b2356002c6e58ecb1e2a03a49b2849f01be10d44d98def04624b4a037c17100de4fac785406f8ef205c4045800b111e01bc3b28dc3086303a404287390e7a4d94218806c911f4a340c2800b0dda1b8c6e58e931e4203a402e92530aea21549b282cf05ee39bc0c881b3035a07cc2de87ed1122223c2d6477982e2022c946818500f6002c1b187791b763a0c75e8f0526ca01749298e610f5e06e46f24779811605c4037877912fa06e4354497d810a1d1c3a187390e7a25f406086a926ca07ae13481eb04591ebe11d80d724b51aa600586a88ef306ec1b1928d030a01ec0058dcb1e424d949298435037237ba21ace6f01ae08ec4d941bb810a002c39c873d1b5e03a49b281bb08630074022937d045906ee005806d1b5d01be0b8806f03721de2037c08b00de05c42188435037501be0058daf1d2e01bc3d749b39d26017492d497d810a1d1c3a187390e7a4a5c11547bd861601ec3f881bd042208d46f7477f8dda1b8c39c873d0ec24e4c7658cf10eca4804762853905ed05c63bf873902e20a34991477f8e861d1c045873902e20214146873d045608bc0e1826901c61a5e25d80d082e31ce40b880cd27c510c60458431086a1dfc037869688631d1c3a182650dda1b8c17b800b0e7636ac74b8e731d52387c2ba82d3086230820b8c08b251a061403d800b02e236ec7418ea300ba06dc18581b90f79255606f84a101751ef67518ebd001636ec3a387450e761d0c39e82651bca08d406b8c2b04221fc447287a9017616a478291ab1e02125c61484c108ce309c2068ef082e3022c39d817123562554037843503721cec8d5800b23660c2c39d873d177110d6185808b251a061403d87470e761d0c39c873d04ca26cc3de823501ae30ac4be8c2d0aea10d474580bb036e4eaa4d9c00b0e761cf48d98aaf1b3101be18580f10e7646ac00587470e861cf43758daf1d8a15d44ea936504c2395c61582371bbe0114051933500de469c8ed881d1bee3ae4761850d1a01255639d91ab251a06140058dab1d2e39cc754805d094a15d40dc873b23563aa4078807b1bb6035c05d87ad117a22340d385bd0b591e9e3d680ba82e3022c0b887a71ce60c2c0dc8e771ce63a1c3a387450e861cf413284971bb2118411a8c288f4f022c0b887af037212f439d85bb0b7a168494687470e8a1d0c39c873d04ca125c4aa830b0f4e3b046f38235185a30ac2198c288f4f127c3d38ddf01be06fc9718dd08f4f127c18580e900ba061403d873d01b2118405d8c290f4e08d411b88e31cae219402484d107da01ba4aad28d1d2e376c75280d7093e3c7a3d7c1b90d2f1d1c3a2873b0e861cf413284970d2e0c2c3de87af1d823c3c11a857518551ef63a3874304ca1cec39e8ddf1bd215d42188c2a8f5f1cec39e8461185233ec11a85751d891a5e3a3874304ca1cec74b8ddb1d523a942ba8461186e10c69b28dd682e34a340c2807b001636a46df8dab1b5e017406f849f061606dc05d87a911ca1fc41088231046a08cc6cc8da70102013c071809e8117002c37187390e7a1bac04580c5019606040b88e3d1c86368c719807f00ba09ec9e993f11c9e4e34218822b045e129c7188dd30462007401d869702da036472293e10b4206448ed853c8d2f002c6d1846308c238fc8d38e4482e305c404586ed0dc6064417b8ecd070e0bea0b8c08b0196031400586ed0dd21b8c39c873d0f5e05c46dd8e831e161a5c17b8e2705a61ef4751822f005627cc3108f0923521ac478047bd9e161ce439e830b0d1632aa0b8c08b032a05c23afc6492759117e02e93b082e31bb4371869705ee1ebc04581810196031437487390e7a1d7c104938d086208ac1178231005605c43bc89f30c4246a20b8c07b0dd21b8c0b889f30c42) (q (ReplayFast.packedGroup 6 0x1f8406b803b25be024c0ef81730c4a41148af841925e9202e40590a121c64414839807b030a0c2c07d805d04f606dc1698ad0901709c40dc88551016427c838818501f60b4c4aac95513674d94860495580ba3a62405c27100fa06dc4aa90651f6a0c2c10b87f111ca201c83b823501ae202c14d495585a606dc03e805d04e225547df823525b925f68e68049212925561698189036e01f402e827106162c1242ac27121be426c8378fcd00fa061418580fb046a08543fb88910fa2056c0b9935d20391f3e34284908637061402e82d3270d04d618d813521ea449c856910d1eea41f402e826f00f606dc06d818310aa051c0a1915b208a038c3e7485581f6060c0db807b04de017442a904501c649541188e3a90ab03ec0c180db00ba4a7c97847cfa4aa0ec4118915d04261fc447287a9100e255414d915906c61eee2ea81a8898701ec42a41358636130c87190df1ea6426c837807d0616061407d87cf02c2016403e827101c6223c3f988d30f7625f487f89b3026925f63f888e50f5225f2447c07d0102085c10a81b504624a0485f47cf861601f413887cf117a1fd410b8215036206d41189229217d1ede07d818501b60c2c03e8271111e05842d490ff0f6e038c4d947b7830a036c02c830b04e24e1c3db88e30f22016403e92cf11221fdc95782169367051c1d890fc8b5316a495e488f80b201f43e687cf11a622f43dd87f5270e08540a18231266a4072261c31b00ba09ec26182d320ca41cc7a0907100f6061406d830b036e085c3f987f10fee234c47288910f2a1fa43d488070fa207d405d8603093a223c2b889b32116038c0ca89f3155f0d8c0d249f3832a036c13d829b046216ec99a85cb200e42240a492f09367036c05d849d12aa421c07391af210200dc03383ed07ee4f1c844488f80f6058407a80f9200e20be0268124898709ec02e84c31e8e428484f906501b601f40db818924be49f43f4814311a6403c3f993350462084a261c27b00ba01ec4f984c290170d8c17d44c3830a09ec88290711eae036c93e80e3028e050c88d83b11366223a1d8c1950b96069a18dc3b1063615c4417880b21c6437c7a9909b1f9a09c403e830b00b2036c0c28235042a1fc43fb88e511221ea43d180bb285225f487f84c3235643ea4bec0db00b209c42d480ba90170b4c4059064905f0ec441783b1063601ec0c2897d21c6437c7a9906f1f9a09c4185805901f608d4557821492fb061403d805d04f625f48829073061606dc582c0fb15a3085c557d2bb0fe525f613d805d00f625f44f9c30b036e085c3f988d30fd2497a4bec27b030a41c47ab80db24fa051c88d852b223a036c4be49b392fa14ac88e497d84f616a40df48318a2e04b21d8d0f5224e42b48868f7520fa3f9402e826f00f606dc06d818301f600c411a821325be1fcc3f887f70c06234c47288910efa1e543d487a3002e019c05d8097076213148aa91af22b10c6e418831b105f426c8508fbf213e017413d8079046a4d2a18dc83100f60614417818500f609ec18d910520e60c2c0db80fb10ab05843dec82d042d0c6e13d818506360d8c3de80db0f5a215493e81470286446c295888fa04a2e942c9850709f204a23dec18500f63d5c7a0830b27aa03ec9ce816086370c6c13d818510aa03ec3de8f5701b649f40a3911b111b172c0d4485b8b7613fc2c847bd84f601740c2807b06161ef242ac27b00ba01ec8388fb50616497c11a92db042920c6418909b05a64192418c07b030a202c417d0e321be41bc7e68271061603ec11a8161042a20b69bb87ce9017061403d805d04f60b4c8398f4120e23ed406d830b036e00c411a82170fe61fc43fb88d311ca22443ca87a90f46019c05d809707da1274262845b210e1fb607884e48f5b09ec02e818527aa1eb492f47bda4be05849cd87ec8f5f1d343ad838e8f5b1fa4469882c86370c6c3d6858f195e0ccc6528321064a1d6437886668f5b1d5c3ad866706421bbc2c98ca5066632ba3bcc76121d10c6e6698cb30b26163c19986f30eb60c6c655476185a641da3afc18924f91b8e947806e8d5320cc42d445591c61f2221ac07901ae08ec01d80928733234c3f087e903be18940fa421184ce039415341bd80520f6a0afc7390e7a4dea037d35100dd054e0058db280df01bc9c8815327864fc20a9c15300de057c75a800b1b6a03a49c88e9b1dc61d1c3a2874326ca01b472e8261008e011402582331bfe378c3b08edc82bf002c6da80e927221d1c3a1815e82a71de403786ed0dc610d40de821123b20bcc0a9875f1db5054e14886ed0dc60bcc42a932f02a5084607487450db61b8c3a0807303520694182856d032a1cbc21585da837b10d40748779061601bc9c8839908aa061495b87470e821d0c39e8363071e4d94039806d04c2007400d8047008a1aa43bf87af059e4f54418882f1056224445e88e50fa221643fa81bd1d7a38146f28dd702e62c120dec1850e761eb49f291ab042206f49f7940e837b06f47658e6f036a1ef23d7c6db0dc61d0418082030c6e105c39747ad8616061470785750eca503a3bfc19105ce0502354d3c300dd10d63bc830b073201bc39d873d086a2ee40058bbf236510d60058daf0e76372c21a86a88ef301bc9c88399001636ac0748ea31d2e1d1c3a2874326ca01b41308047008a012c6f98ddb1bae) (ReplayFast.packedGroup 6 0x1bc05d82cf03723d4c84d87b720de06440c2830b01c609dc0d2888f06c61fd49dc83468b5306342d4436584da0d92583c277160d05b603c816c85af017416b45ab80ba16aa47bc70b265513d627984f491e7478c29e48f1874a47c23dec2770f7923be03e938491db037470d41bf84f606fa475c0792715239638091fc91c7014c90248db81de470a469c0eb24ed234603c9428919b09d496f48c78e76478245ec0530259019e02c806680c70164031406980b201a2032c05900c901ae02c806a8bfb1bec2fe45ff8df617fa0adc07b02b507ce02e81f2812f01e404b421380fa084a0aec07b02b9058603d8160812701e4049443b80fe10ea0fcc05d03f107d602e81f483ef01740fb413b80b604ea09bc05b026d04e602d81388267016c099443980fe10e221ec07f0879025603c809485971bfc16542c98dfe0b22166c6ff0599145637e85148a271bf428945118dfa1442163c6ff058d085e03e8216887f01fc21f47238df21c8a393c6f90e4d143e37e850e842b01f410a46018df618022fcc6fb0bf117ee37d85fa916f1c0459148b191b62332456c8db1159214646d88509037236c40d48a391b6228a44dc8eb11a11fee47587fa8fab23ac3ea477d91a61df243cc8d310f11f8646987e08f6b234c3da485391c64f023bbc8e30eed21064718852907f210441f4829908220a240bc841102d200e42088028fbb21043ee47c790821f1a44cc89b1131221644d888490eb226c43a48639136218a3edc89b0fb50e6e463839a915f231c45b48ab918e22ba430c8c710c1229646388a48f0723dc3c1489391ee22c2448c8f7115520ce419889290d720cc435484d906621323f1c8910fc521ee45e887a8ef723943bd484791ca211a3efc8e50fbd1cfe479873e91d323c439f48d191d21cfa467c8ef0e7d2326476873e8daf234436b4843919e1b5a3c1c8c90dad0e6e421839a802f1e0c00b47818f02005a3bec77d002d1dee3bd80168eef1ddc00b4d938616061413b834685a301741684d9181f6016c9374d8f8dfe4cf2684c193263d33ee389924099e31c549224845810a211239bc7010e6d329e029920a985703c48e34451810e1142053c081014d028e04080a288a7021c2294457810e115a331c7390cc508be042822e844f02141134229810a08a2115c085045508b6042822c863f1cf418f472f8e021cba28fc7030a3d163639d858c8ccf1ce4333458f8e76163a2c8c73b0b21162e39d858a81430204050409f8102027a052c0810149149638185248a431c0c290451d8e061472291c7030a45199639c86648cd31ce433446618e721982398c7010e611cd638087348e671c0439943258e7a0c92190c73d06410c7639e831c9853020c8c6416b810605aa0b4c08302d105be041816e8b271cec2c94807885e1b8a0afc08502bd1fde02591ca8fe3002c6e047ef801636fa3f4c00b1b751f960058db88fa3002c6d747c9801636aa3d4c00b1b4d1e7e0058d9e8f2b002c6cd42ef8016366209ac00b1b8d02ee09a80bb05de43d21b2c7ef04250bbe88681b7215a01ec893826f26b241141778fe501ae08d401c817326dd0bbe0c88ee118550796298915a817704d417781e50176428487191051faa01ec0c2827b061606dc10b87f711221f4461442d5838a07a205dc0bb213e3f4486f8f5726b240940c88141004e006c16a81b321820c240b990df1eae036c03d803325e21e4c472879f01260cd611881e085ab0b54184c1490a62446a16ac17301b601740c2807b006603e413892f10f221e4c47188e50eee1f243f2879f002e056c0ae8095012613cc184867f05a902ee9ac819104e201f405d900f21363d1c7df803300ba06dc06d823504261fcc3f888d311ca1fa4403925f05360cd40a08029194d02ee9ac819104e206141858cf1028209c403e830b036e085c3f888e50f521fcc46987e90f2a01740c2802901ea1ef467a80db01764b2c24e860319f600cc1b24cfb8c0612747d3803106c933d679a81731e5533c603e8fcd203a08d407c8173042a20b40ad41e5826a07948509105197b06440a0801b020e03f41928c6883cb04d40f28cbc998317bc0164cbd83223a84615c1410036329216ac05d1d3e005c0f981f50bce0b548ce41e585de04d40f28c2a9967036c97841e583220504013801b0052041c07e832518d2403c0f28cab831a14e485a41e59e8e00cc06d81b700fa09c46538213046208cc0f29094994f017403e87f30fe2234c47287950fd21ea403392cb01760fb4301849d07d5329607180810142027c0d28c2d0d0a0cac1304c6981c6020418580a1013e069c0d286850ee61674195875d0e061b74701866714c631a2615c2ef026a3d4c84d819101c605046158191155d30de29890fc9857006c06d8e8101c630ac0da90bf185b038c04080a1013e069c0d2868504ba1dcc8cb4c2b80360c2c03e82710102085c3f888e5013e201c7344c29a6ae01ec07a80fd02b605cc81742ef85de04d2613c4a1082644625dfc68504c12c8e2b291dc873301741cc87f2960f01f418582170fee22443d187bd0006024a177c19105dd2c1610987f111ca201c557829a93e708d41198fc48f7b01f40c2830b0f7a056a405d2cd0fe104d609a880b21ea449c856910d03723f944f98ad1a6ca43424f9c26f00f606dc11a82130fee22443d187f311a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1224050437986f20c126e3c3790eb9370e97e88e69b470e741ea4c2d80560f5a582c3fd00d5078634081e0911b1434090482d85261a9a1b2cdc31059098e0c180fb164500fe01f8263186e02ec58280c101e2036c0db826d185a0d948a38fdf046a00c410987f327524c243d18067099223421b2cda30326036c0db826d00fa0cbc1bb93a319661e743c8888d046a00c4468836500ce19dc26483691dfa37a2446c193036e01747f58fb50306051c7f6888d060e0d72446c07d042e4b649ca84a1111a3fba6d1c1b704da371c7ef82351b46394c1094dc7832609b41bb8cb31b463e9c0a181491f6a14c47f64da38f221e7406d823500622344049806702e613248284c2d81b606dc1368da30326036c136837719661e44031806b185a00c49d18fb51fd6376c1fe83ff059e3fb49e68ff0996706dc94e8e5303e6085c167830706ad30b606d8cb300c600c47d34b05807e098c61b80bb185a2c126d1cfdf046a00c46e34c2d8326036c0db826d155e30b47ef8193036e017403e8377274606b47da8183028e3fb42ea85cb1fd63fbc2509353041a4ea46d14c2d836e064c5578fdf06ee4e8c7da83991bb52c1605d8193007e098c61b81b7155e3e9c58282cf05a208343cc8cb31fbe050c1718fb4960b30dc0db82630176064c557803f1bee3f7a557c0db04da01f411a8b04905b056c4168216807f098c06d8c37036e01f405d819301c632ac557819301b6002c197903b01f23b3c768803f185a43326f2c06724f20b426f0c183028e4e5482984a10b9641521cac4bb2359047e08f83950241368e0f98de1042d27ce38082fe872b363c27887831019098e61b80bb1bca098c06b8f2b1fbe06dc136837726ca27cc10987f3261e368a131c1b704da01f41318f2b046a0e52131c32f01d234241318db9809201b2131c1b704da098c4f98ecf1fbe36e48664da383e60e6616782fa872b084c1b287f306c64c3c0f982cf05f63daa01fc1b700ba09b403e82331b4600fc466821307321fcc3f0930f0efa077c0ee81f30bce19d4156871106d220dc45088cb072a17e26fbc37705f5122e24580a29be71a0c1304def830603ec9824db984261fcc3f0803b1b7137a641f873e84c701f46d18365046a3f1212fc2630eb2097a557d33504622abc1b241e183c2071c3334de78cea226a6f2c0bb037232ac7b54de38d021d726f0c3072549377e8f385fe9bb70b4493f8d909bb3102c8f74dd7860e0d8c1ab4dd38a3237461ce83d89b9706d401a8dc784264d040314dc3860e0d626e0c68304c936ee01d81b51b5f024c9b682129b570b8c17d4da380fa08cc0da8364986f02ec6d58fcd01ae08d41978dbb217e368c80e81730072024c3d0930926ca3d4c0318143029230dc8374da3a1d20cbc7e68dbb217e035c1bb93a326ca41bc7a9803105f60b3c6d781471b4643f26dfd34100cd36ee06b82351cfe09b403e803b036a084c1b287f30fc236e60ef86751b6b1cfc6d9c83f06d10e861d183a10de936be031927b1b2136ae6d390e89b530a4c1af4da7817632ae1bb80e31367064c0d247b780c607963c892b5260902ee03780bb0f6e079465548558f1e1d9a417c30b100b0b3c42a47bd80a6329c90382f6898305cc3de433591d222642e041e580de02ec3db882f213e07947e88335221a0b3c40284c11ead255607884e2898300c406b818500f63a7c137805d12aa1f9c10692ed0f324d4c033849d07da369c86089b3012a116c26087ed2231369e01880d7041a1e6403387e70fbe4bb40d9823b03be234433d83b9099211b46cfc86311d125560c2826f059e07cc00881b3218226cc4aa803101ae3a7c6cf87910f261154976927502b6024c11e88c92432363c184811e9b3f0c2403149b382e625566cb9024900b26cc06b826f036608ec0f9929d100a0a6c1b191d8866b443483882cf01ae09bc0c280fb12aa3d5c93e8143204a366c0d990c100a6051c88d81b1066a367c1b18da38352156c45e4d9f81ae0b3c14d8b231011366e0f98d998fd647cc09d495584de25526cbc0fd27b520be3db81b704de079403780bb059e20bc7df8235042636563f9930f05a120be0db826f105e085c109830b046a3f920f2c7b700de02ec0f28cab859e44140db912704ee42841858855842e20be3f9930f03e507960dc87b700de02ec0f2909f1eae09bc06d882f03223a84167806f10aa06cc8608c2d809e30b2652c5cb0baa4474250911890ab3a840c88ca5204a09bc0f9820d0f320c2442a4ca5809a329242ac0db1d42018c0178ca4905f44340c282cf20e249f40a19025105e0afc38e82f683cb1edc0dc806f03ca02ea415c21725b220aa262c71d05e107960db826f059e13147ba82d10fce083496c8799042608c499a90451966050c0a481e520f913161678855036e01f4137805d05a21f9c106930f25b21e6410b8213061608c47a3933501b6403c0198cb300ce052485984c519564b42262c0e3093a0fb426293c721612c8e960813a90ab06dc13782d10fce083496c821704260c2c1188f4720ca4cd406d8189259e050c80747bd81f21ef23dbc06f01760b3c84d90f521be438c1858277030a1edc7e6823501ae08543f987f527524c2496093b90f46364c1b188551ea600c4468888f20de06440d280f121f61324033488f81f604ea42ad1d910a91ede87a90df21c6) (ReplayFast.packedGroup 6 0x20160db830b100a32f236bc2cf1b29174e06980af01ba38ac05486d701f200cc3be838700163b842e9477d836e017418582170fe64c24987877d00d24b5c1c883ed0c0638be25683ea8daf411436b90069c5706dc8ac830b042e1fcc960831b210e0c248a3472582a200fc3928f4701a6234c7df80d92162389620980728e4b054401f8dcb0e49376e27b851c8917096c2454dcb83260dec06981a499eb4d747b54ca5a27206dc18647259c3a00fc0a880d3015e294467a87251fbe06e47b54725836e0c2465281b91fca1c947da4ca5836e3dd47a0872586160c6c39282168daf0b4c6ed4151807e054436b924d22112b4614280ef06f60a8236bc1512212054470e86d7007e427c886818504f64ab44bed071121703bc18447ad82e64d74812478d882e01c236bc151007e3d5c88480eb070e0d9615380eb1c4d054601f8e2302a10d0607982a6867b102c1f5415186ca387413a81b7007e0544856833d0dae1e343c88e530682085a3c6cfbf0062018a36bc36502a200fc70e833d0dad1dde01381248daf42b47df803104ea06dc5688063042e1e4494e82d1066242941c38a6e867b42b436b833d0f224f649b49094867b09d40db929d1ca60b4419e821687030e043ae46d7a14a03948568275255a0c2483245e7867e085a0a8c03f01de0542279c03107e6119c03284f1a71202521d9c173194a08c4154430d92fa3f7a184c1911d65055e7da84c1200d05461b28e1d04ea06dc03e805d007e1eb40978309030a0c347f2803100c61e443c9929d1ca64bb493a82d1042e084c167815102ae08dc9ac80950eee4344822845b0722048428483b322aa015c1ed430d830a3b7c13a81b700fa01744859335208a03e401980630f221e4c94e8e530eee49d416892d7042e179c388830d02a2048427886d70f1a0b6a184c03f1c3a0d943d68275036e01f402e84f315a2085c185830d1dbe3f9401880630f221e4c94e92ed24ea0b4496b82cf0e220c249ac9044861311541844ad184ea01f402e87f325b24c24987939500c601ac96b849d006e00c41f68603235a3fa2279c03f1c3a0d943d684f304ea242c5684b078d02199a568c08104ea01f402e8191266a411401980630f22214c24e80d1050e458429c84a922b913ce13a81b700fa017418582170fe64b649b49309261e4e549ec806300d64b5c24e803707da180c8d690d4861303e40b9877702ba025409085e709e60ecc184497d898240ea3d6c275036e1eb483e830b042e1fcc98493d900c641a40188ad08f5b09d4715927d05a644e416782fb06c625f483e87ad070e1d82568d3691f6925f613a927d05a60e1c89c490b846209546e590d086cb00fc711836488bf4e5415092d90462084a1b2c03f01de387401f8365215a3d1c0dc8fbf08be41948ec8699870e429222fc2d30312117c9ae900e88bf09d40db80f702661ee496c8213046e25f21b2ce1d007e242c13a81b700fa017467a83651eea0c2c0c284c1160e117c10b8f3504623d043f987f525b24d6498793b9272a0b3c0fc8d930d323e2c14382a086cb09d41b28ad1036e1304045935d202933d60448275036e05cc7128f7519ea0c2c10b87f30fea4b049dc831b1b26475c7a04e259c4a4d748224e2584ea06dc18582170fe61fd496093b9063638948ec83871b2640ea712d35d200d242e7128e1d04ea06dc03e805d12163dd4795830b030a020410b87f325b24b049ca831b093a11647a0490b9c3a09d40db807d00ba00fc0dc8fe50616061410b87f325b24b049ca831b093a3ed40c891d901a2242c1c283209c5706140c1907c9c4b00fc7128e269c53011403884d90141389e06581a49c4b0a741c38fdf26523daa711c37b1c430a149b84e1f84f24b4270ec03f01de43a470dc387034a032c8de4e198b9e06aa6c9c363070e364c16793590ef1374e87a8dbb850a0dec15345d381ca236c15485d90ba6096412d875c9b5f167c3ae4dab86be0aec8ff4da7850a0a9a684c34d01a1047e0cf811e90871a9c35287b78bd2199a05dc55d09ee207201fc0bb007e44921cbc19d072d00fe05d803f2211172e1d083d8873712f441643098736210a08fc29323a900fe05d803f214902ee05d8da70612047c8714365846e36ea08fd105214201ec7ea83771a123d7406a8031023e40bc9d19073030603ec3db81472262064c0db827500ba06a40d285d50b960304061912f226632cc250879125a20b5c033877d0c060fb41c883ea823f0ddc0db827501f205cc08f8149028644c483982e30a5a44cc0c38364823f3aec08f4ca5806203546d7411f82e603e401880d5036e01ec13a805d00c61e443c9929d1ca61ddc93a82d125ae084c10b87110bce08dc186811e986f0abc1874aaf88ce02523d1c3630731109621291f4861330dc1378da701760c2484f8fbf036e08d406b819304261fcc9d493090f4634247a3803100ce23442648aaf01e242c2184cc3704de01746d380bb007e3f4406b8d091eae36ac652907127460c248124ca586ee064c03d81830286051c812911b25f63f44018837722323294429879100ce0fb41f9911300aa374a70bc51907b1329665281a89b5734247ab837701ae385c6d590709c2f00c40318e0f8f224ad46f74c37a13630dc86f47b781f61eda702c1c503cd380e98291f30f0137fe07181a49bd312b4271448981ce)) (q (ReplayFast.packedGroup 6 0x36ee11086629b371f7439f4d9591ce0abc97e83149b27088418e4cf5855e0c52660c1c3045131a603f807918d132969af922298d3132c2384c2780f601e40bd49f3901e488a4d9c4ef0afd25f614583172671234e43087d8905f0204a0b482b8b321642402c05101411fd678b9443073e06ba3ddc0f11c311eb606e80d501b63f5a2e9c5d31eb209fc7b247ab832a03c43d54779a56a1e7236bc03701b60fe403345d78bd219822e9c27304e23de22e8c0450141122e0829356876716dc27f858a868f065c08281688613012c8df413383120b4c099425b89fe16542d7858a84af03fc0abc18f02d1054606c803d08ce025a057c16924c204342c5403f807e02bc0a890df221203bc0ab830920e1055e0ab8f57213e096c0c180fb028e446c12b8347249a44321a3c27b068d095e1c38ea31d4206c40d990c100a6487c182883104ae094c395875c868f0b4c6cd425b82ae3d5c812814312f9055e12d911902ae03644698fd084b703ac7124157a13e4464075807b00ba06e48e68fd11b760064017804b0f5a01cc886911304f6061423380950f3a214c24e8c270946447488f819506190546057803f02a2055c06985d301ba03542e8848b214a122c00583471fbe06ee0dd9335009a096c12c81a9025a1c0c2e643478916002c1d981910dae44e42eb834725f11b5e0c88d948baf40ec0a491488917002c1c385d71f7e1b5c80781430292419424590b28baf0e1c0058275036e175c36b87791f6a4e8c9ac882f1fc91de60a387bb1fd91b5e13a81b7266a08c412d825904261b5c4f945d78bae06440d685d50ef23e9c0a48fec8ef3002c13a8cab100a41140a4915a8baf1eec3fa45d19fd6451c77f800b070e1de48438143028e41448ba933504b609640d485d10bae1d723bcd0b104ea32ac40291588ba71de467a85d3007d1d8607982a48d3300d4033445f8be233021b2c6170c361bd2186c28701a1055e1b28151015e00fc0ab830d21621a643b080ef019a0644832814727ba42ca186c699061a3884856430d8d321d8407780cb032a42d4250830d03224192186c275036e017403e818908bd055e01f80af02a20d940ab830d0efb03bc9da8760861b09d40db837b0619130e2f986f4861b0e1c3be9138837703bc99a804d04b60284096859f0e0632f20abc0ef02ae0ecc0c88d9502ae0ecc0c880ef001606dc02e9139030a06ec24e83471056364c1864347836e0d1c186415782ae03bc1c389b309851fd63fa8143029242223fad007028e414a261c38701de06940c08191032a130c0a181490f764222261c275036e01f48229007098641520abc0ef1b76055a1d9c3b320ed055e0ab81b722720c340ab913901de1fd40658ca48feb002c0ab9139068e1d8607781a4868f06dc13a830b042e1fd49dc818506c60e141a38321059e1d840c88141003631a21d9c1432075055e077838713660e1c0778275036e01746e58157208a0ecc7f24157870e03bc185821725b2374c18481569ba701f40a190511bc206a26e5c38701de20ac652904502860c2483e4ca584ea06dc02e830b030a06ec10b849d0fe64c3c6528d930322065484384a12115364e04080d0994b0b4c168482b81de389a1b2c15104ea06dc057803f01de0d94652935d1e8e20ac0d28275036e01f40c08193032206547ba8f411f12130e18580fb05a616a42614ca5994a3cd47b580ef070e0c240d48f410baa05147c34ca5994a174c8524ca581de174c6c981a50352064c7148ca49b270dec0dc8ca486cb00fc077815104ea06dc02e877926ba3d1c7c28365034a20ae1bd8f750efb0c2c4158d928ef300fc2e98f6b007e174c852803f02a2174c07781b91b7632921b2c181032606547ba83651f11174e0778e1a89830ea41a0c3a70de905460a88f531d063a04057803f0682037406a90fb1f9a130480e9335009a096c3be44c181de050c0a490e920de43f41c3848b83224be21a0d0e9007e02bc0a88f53068243ec1c380ef03520c242ea906f028e43f21a0c1511ea600fc057909b00b20d0480e924d070e03bc87a848b217e0bec18287170f79122e0c281b5037612840d2819521fd0d9625081ba868303bc0a190e9061241ba0a8c03f268a05420ddc07d04ee0c2c0dd4151807e022c85f901d213606d407581b91f9a13046e940af807e38740a880d3015e122c1b28f5701ba035488c8fd1213e0d049b490c086830d042e94725a4f207d22e9c1b3221a0c6c838830922110c6e169831b24fe07ca1b2c48b02a2034c01f8365070e4422245c151015a034c70e803f0e4a002c06e80d50ba639048588fbf0ef2403c026933509161df624482590b9a32f40d4477981021de414281930f951de6856877920ca0c24852477985a603dc168927f0265174e0a8872501aa037405780d31c3a00fc2e98feb0ef21df46dd8fe49b2b0dec0d2477d836e0c2c10b87f325824c3c18d8fb526b20b3c16847798ef23f941a0c37b050a0d023bcc1b70616085c3f992c10636055c184830c8ba70544069803f1b76174c0a8872501ba002c70e80af007e06dc99a823104b6096410987f325824c3c16882cf26b21df44f98779227127ce1c381a913e617323bed1590636421a2e9c151007e372c0a8872501ba02a405780d31c3a00fc71585d3207603e4019877d227132f61c683850eb9174e06983090ba5) (q (ReplayFast.packedGroup 6 0x24f637c873f0fba2444040808301223ef40aa891502fd00fe04380850106199c3778591007d24e68c78768920f021c040802500321a048604577867e3aba120c911083e1ebc0438085128a16542ce8577041609044a089831271090615a86f9041619cc7b2873f062a0cbc401824120f915de20f87af122225142ce85950eae0ad438586f9007e021c0428927127a25044a684ef0cce17748ce403f856a0204041803f141a3fc4483403f8e161be406380870102021401180830cce17742f48207007e261433f8091119246747de88a30aee2854516862f077a17e24c2d02f140246742778a02928b1d5c15a870b0df2021c0428945143226142cc8a2909de05544c48a3b0cce28dc2ee867d2339262615a867320dd26164888945140a024450c8081004a006451b83db077a3f724c1c433221125e60ec8d8e924f19f44a447af8b7a4002120c7af01220a5c120490781223ef220fc97b12f224447e2899b131a021c0408083120e249c0aa8fbd214a418c27b90010ab63a8c8548553028e260c7a2881d083e261423090a692f325e448382b50df226242a581190592205440b887511c214448d084ef1321430624c849709b20f6285fc3cb09d142d616490b1902e238491150ad8102021480a825e8acf159c28e50a18bf628fe452881293f318bc3158635147e0f8c4fc509f855a0454164509b855a0b22732c59b1cc92456482899b122a04544d550958df20cfc8ca4e7d9cfa1cfa845d1e51b1d42264218664a0fb24e40aa8a0292232444180506f84160c527f8cff1129940be33e8a089ffb10cc3254dd982320b2483889b58a8a269e27785109223008c01082c50ee224440108019024a0324012855f0e0213dc72387151ca21d146ec872e9337021c041859720dd24464828ffd136a266c15782c9102a1f6c49780c5017a021c0d3817902aa242612d89be920b24144d38909023a24424d3c117022a269a482c9051256046449e4ffd92463ff44ad500ba016051c1699020a003031405e81a69ffb008400c8125017a031483e81a71f8a031c01181ff211202f400c806d0ac63f1406380c5010a020c1b090011ffa4012800c08320160b4c800902ea0173ccc0a39046a00305548054ffda0020c2c7fe5089856a020c4848915059205544068ffd20164bf41698310a0fb3f5c06280bd0b2a069a83bc51120e70b24838c81710ed41be27c8590a0d30a9c12f4e35919e1e2435e4315810a020c18a8e351b85231646288cea0cb233c82ac8a50bf14116457864ca05f0cfc4df502584ca407606380bd054d405600c802303cd403e6e5864ca00f233c3c486c09fe305545184991810e263412d8990932b19b433c89949fdf19d43368a429fdb411c0b98fe69ef3205c7bc4feb8cfa27127f4c2af24493f962d0833f25cd3f5e04380831fab13fc2c84fcd806201949c488d09f8b008406281409f171c543994f89852e1b02715ce2b11913e1e739850e9ef323843914f75851207241004f6b97ea2f8c1dc8bd4847f1bfc91a889b047e0b327b2c6730416239c97e830e839f073c0e886f49ebb01f413693529eb303cc273433d873a0cf27abc0ef070e0a827a9c4532886166470e4f4784f606349684f41828e04e279ac70d0ed13c860778f1f8326034278dc0ef1e2f06540684f1585020a92787c4ad09c93c3688b828122593c2e33a8ea69e13118422e8fa49dfb3bf41814f058f12237277ec71503263bf2781cfab028e3e52780c6690d02114277ec1ad0ac61dbc77e4eff8ede1c542b18efd85f61cca77dc0f101c63ea21ccc37707313bc6018846101293bbe2ba84389ddb014c0954ee98c3a081a0adc18301f6056a773d38901253b9644c88e89dc7037424f8ed0911b01044464ee1810a0a2c0684edfa41246dc34086629dbb0fdc2aac50d0aa91ece1fb850d0f66019276dc0f701f63e5a76bc28506bd1ece3d981209da720dc1b44ed180b64a22767c05703cd3b3602b802c9d9706d411b93809d8b17ac38d86f49d87030c06086a49d830a7c195868501360992405c26d0536202c9c04ebd84da06d411982129cff12cc73f4ebb83320c5c14583569d73193475ac32f04120c72154c88511fe220c457868b0c961b2c3b340a381ca028a151c2a901820a8a759d21910713abe105868b22213ab61a482bb06393aa65cd862f17293a9e2ef85fa9d4b1dc43ae4ea38b361472750c7070f1504b607f8168825304b400d81289d3f1a2c3b44e9d8faa225274dc67511cd3a6627c881c9d2f22bc3274e9385160d7a747c4f90a393a2e2af8e6e9d0f1bf44674e8381ce139a740c4cd0b8d39fe1d283ea9cfb1f740be43dd8dfe233a1e9c3d3003e0f72361c8cf0f121b0a73bc0e7014539ce43a88e88b87168c2e14e6f8b2e13e428f4e698da617e2732c4f70ab6147a327c66d0c9d398627c852286270ccc1894e5d80f201f46f04e5b8cee31a272bc71d05e5394627b85209c9f1dcc2ed4e4d855a0b6e19b82da9c93233c45786509c8f13dc28f4e458892096a721c8231c8348649a64e3f84420c8a71ec62f0e45193e345864e9c771664224858a9c73224c42e4e378b4615f2719c07b00fe26cc2778e31910238ae43885109c531c1c9114e25899619dc2384e2185921b3c9114e1d89fe163270dc3290eb938665aa83689bc30a641204dd3823a05f26e5c8af119d) (ReplayFast.packedGroup 6 0x218c23983af077a285c8ae852302220b328aec07b00fe13b427c857f144d456603f807d0c9e19ac37f8dca93eb15b42b489f7077a27d28aac86108e1257e4af86ff0cd6281c3408a411b9601fc03e864e92bf45544a9868512bd4556335807d00f2076412188030dfe1cfa8a9c2bb05e1452627c8ea2a273203c99941238a1a048a899c0fd003600a41ec8ead07ad44be16e8202a24f07041014f019e02198a77ec3771df9449607380a4a23f12dc146865f0d4544760cf85ba930b06dc4c24d0d8c5e18ac6864d5f8cda19dc33a8d5e9fdb3fb4857511b823a2a4c2a38a9ca22f18c488b4d898c6218b431a8d889a9f1a443458d4e97bb2f843158bdca2332f6c88bc63518212f4e1de83bb17a53b9e0188ee6a22749fc09c45d1836609ec0f940e181c21742888c4f90b1944360cd812ca2130364251816ca20b1bd41d090ff8bda00b221cc39308ba10e287ec36106be0c9c8ff50fb8c1e26fa422c1c910893b9e06a8ee700c537fe0c88dfea1eb041493650e38d0217bc2238660a1bf2b9c57d81d915d11a8600f81248d3f1a7c06786a0a1ab088413050d18dca1b7437486ef24860a0c10050cd80a2027a860c1a712460692858c67b0bf1250638485df12821c8a3f0c7a10fc2077a854c59f0a45143e277850ea14f1d9c8c89222a14b06cc501509d82223992772cee50b8d425e2c3816a9ebb4e049d48f5ca1270b3c75d508b81ee4c12841c29906d941f633a873ea0ef167c27b85229e0b3c1435e40978476025a1c4c5ad10661f021c0c389070141be0d981f2a0c71a4419b8f34a0c3205c166502f9cca13a2800c7231fe348dc164400381b609bc4298ed10f22000c0314feb836e0b5a300c67d03b20b3451f86009fcb09d496b4fe3a4764cca7e7c4f71d45201ea1287c88fd3201c3f44f859f0a118c7964fbda1624d327dbc59f1bb53ece46b923521353e2e2f0866f0bf53d962ef85f89e8b09ec9564eafa46a0b32756c59f1c8d39a638387669c7b11243304d9983064a2a58ed235058d292e0ec867d0c01291e3c3934c947700dc03283c1146f211c3c94a2d8e2e0be415c4a29823214520f8d3d90f2207c44294a25908e0efa50ec7711f1528666cc81f8942b1a443b34a0d907e2402504d219112d2816838934c940709bc16b4a01857627f6194831e938f06cc13e81f492f701144bd49c3a3d60faa4dfc4bb07d526ee06680c3035926de23e89b1873e11424d6c0f902e605724d5d24303fd26562ba8160911f060c447499180b6062c9a943ad8a020eb437a498d803a04924c4c587236d261613a81f89307062409d497b81c201c226fc56109be176a4bcc8cf115e192a4adc8af110525361938eac929325244a68a6102322d4a4a6c115023a2b3a4a4ca99163a045c64549458402008c068494191ae22842fc487d90fa05ea49ec73d064e1d72497c4f712571c7437a49278c5e4cca491c77323f524762b5881c922b1b4c16549098bc217e2481c6cd0d9e41da461c4ff1cfe162a392c1931dc10aa633685a305521b4436688b30c950aa62d1866d05521c923dbc44909311ebe90c88a31cd20b22392c5a30af11a9634485e50c9506f600d81bc8d1f0cdc1b44673810e02143db45778dfe422a01fc911007e15dc38a803e8aef1dc415c87330aca18f201fc63b007d107e86e90e90c9243ca01fc41f007e0cac4888087010202142bb86830cce25ac13282670cca177433a829703aa1a1c35f84370bf515de4b780c9018e25c4351868922a510de45188c2883f2444311841f086e0ae42bb8976886f107c21b85778c5625ba21bc71512ed107e20f871313f225da20fc9f91222188c15c8976862b1c4c15cc7710e6102363928066807f256c48890010ee6023c800808d007e244406480c7018a02144cc894f0572167418a8a331336241c1b086a50aee293a18ac9990cf2253c15a8155062a41bc52743159332021c0408019010a008c0418681148e474c33384d90bd227f452586390c5226c40f481d9212d0ae604080831422024418a82b914650c565238a11018e031404080250032266c51283db06c20ef419f8fe2857305547de42b7810e021433280c9018e021c04288428483132435e42398bbe1bec8ce41e18aca3e2a093c1271f6e11747d9412788c2118c841408da0022444046892f02aa049c4bd408f8ac63e2a046c087121100fe4888fc5010e107c3d7803f125e270c0f0890913763fac37c815509de1cfc47387dd243a224c4d9857b011a26dc048817a811b12940aa8feb1206020403b80850106167448389c7041610dc7dd9061062a0234047818b0da60ae415b864d0ef61a3c9ca41e1933626fc0aa8127810e020400c8085010642747de820b012208dc4e389b703c2424a01fcfc51222107c01f8127047219e44cd89ab0df21cfc40b8915269908e637c80c701020214011808302aa0ad484e8fbd20c608e439f882906220b4c0ff9098824f24ac49386f90e7e205c4bc8948807f107c4888923007e082c33982b50102008400c8085062a3f3c0b98127204500fe20f87af0df200fc51b867d0e7e205c4bc89ac807f107c48882411246021c0408083007e28844838a1d140219f40488fbd02aa28547f2858e807f00fc38586f9132a226c46b92230a96247201fc41f12220904491870b0df2241c01f866b1136235c49e8e3d1411)))) (q (q (ReplayFast.packedGroup 6 0x4c6638390b4a62b10cc1544f358a9e3b92785cf0b0af53c1678287269d73179434a8eb91e694bfe33692fea6271c748a952eb89ee4baa988c6910c561af2986c68b0c961b2c3b453038dfe4c0a985c11d02f14c1e3859264a607226c980c83706d94bfe33c8c54a5f308ec16652f7873e115a627c6790cea313a979c6ff1b354b5e39e92d6a5e308247744b7b83b22dea977c11523a94bae2af851c922b486448a52e799aa0cdc69652e583b22e0a971c3d10935383637c8e0c994b1be465252e18c662f0a96fc1d916f1376e29f8ddaa5bb1bc418e52d7857624ba3fcc2ad022a1fe40be52d580aa0f5a76ac6f91da9383693288c90d9e3832850d0a1059948be3ed922ea5a70aec1a9831ca59f1c6c88252cd8b2e13e4939c05700a6148a352c6950d4a49cc79a52cb85760c92961c67d11354afe0ec8b709213479c48452bb8232144295cc05707b14ade08c91dca4df038c04f4dab82d636ac1905073a0e61452453d26f114d4abe38b82f905e1466e2ef870923351e0e15687110f0548ce1979232a55728fc16652a98b121bd27c3c6fd1f0d4a9e75982cca54b158c2ed52a390ee1f1c0a546278e12189a94fc04f014d4a5e0ec9295855a0b1a830d0610e7d4a4646788af0d494a3e1938ea4a51b0764166528b864e0aec1a4831ea5131cfc04887dd02fd090e3ff8242a50b150c08e91dca503013c050527b866e36d2165ca3f059549de2a191dd920647728eac33723a90dae3ee883f06520c8c18e814f065e05ec1b58089052e0992937c8750a2949b628381670b1949ae04482688c4f189c39149418cf62502934cf0b0a25499637f8ca49ce739cc28a5263874a12cc2294db39b6624026d5c16b1b55497e15d83550639497618e819902d5495e2f0866f24ab479c2fd49798bc219bc4bc52538e321bd270dc73d1c35494625584e8a49b4d3416482ad19512d1e0aa8b469d5f3abc9115247a88612ac24d4d49a48e35242a98adaa48f15342a88ac2a48b03341af52418f5e23224f9c8230e0e27ca91dc32b1d4948de07f8124a4531be437d8c9aa2b30cdc8ac520d850208ba905c0ed00e1458633a916089b7136c06851fd8e0e47f2902c7010ede1d72901c501005948069c79222a3fb04643c551fb8e1e0cdc3b44fe98dfe3fa289cc51310ea229a724d34d246e4cca431c4b7051a44e2364c8630d8e1b24328895b0afd218e4738e49243a218a89cc22f0056510a47dd13911f547c617991e3832e4786082816aa3bb488c790c8d7246a21bc79051db8daa14428ebc0f109d147563c3909aa3970eb4a2151c78bbe189433a9064a38739cc28951bf829e0cbc45882ab13f946ce93888c10d7928563868a14a35b1ae4357905a9d5f3abc46b51a9805a0b0c8d3c5030de9468608e811914b1467609e8503021d465e00f81e69d4b1c04752519589b215b42ed518da31e45228b0c62f1b513ece7d9918a9fe30ab408e8ff12315457e327868b115e23f43b451599c32462a706d219059137f67068dfd0eca38528aac6f90dfa32328a4c6911e6944be0c780d0a1ab226c46b933294bf046408e8a5e9b97193c3368dcaa1a3145483882cc9dd31bec7745097a69a30ca7dfc18f03553d1e254816c9dd319bc7744f218a223c2e36a82c89dd317847244e7d8dfa047473e4ed58e0e329272ec6751b1536a69af87268247010409149418c4e250267ac0e900e531a602e8f46863709ec18d4aaf8d06435204bc03b012d0aa634582a8932b061c4ca47b78b321eda497c703125d28d606c8aae944703cc7874a17850a3c82279c0d909e523be13b88ee91d700c447549f78df246522b3c59b0acd27d60e5912e8873127c21c498f8336425a4c5c2872379241e2ce8906930f1894785495f85223ba24abc337244d23460cf8da88f7706543dd48c781aa2342005c00b118d249e03d87390e7601fc76a460d8c1a4342047c76f011d1226026848890c71b442bf485f8aba376a400c07b00fa33d23fcd21b059111c64ab847122b201ec37f866b00f2263c4a5447381c60292238c9570dfe19ac6cf866b12ae257c431847100f201fc239915918d21fe4400868308b604a40d180a510be25241de893b022a243a400c07f00f219ac4af8473075e456463487f90d061d5c03d807d0ab614947518195266a13e46148fbf0cb23eea3fec7dd02f511c68ac85a112be1bfc335807b00fe01e440086830ffa233c4738861243a31a4239857d0ff20ebc1de8a2f08e2452450f4801924e45642d0895f0dfe19ac03d807f00f227d472e8801119e239c430921d18d211cc2be87f9075e0ef44c589870ab645224fac6ff0cd61ffa493d1590dfe19ac4f786830ffe249a431c86312ad263e6cd817a924f01e403e8981123227b2238d15912be19ac2ad8471143d218e4af86ff0cd601fc03c898f119e455437f866b119e45643fc87570e9612fc2ed855b12be1324335807f00f2218423989f510c61bfc464880f124d218e1de8862924f286c4938a22931f257c3358c6910c20f7248cc1d90485217e03f807900fa3e7432c8fa688e311c42b089fa88e314fc03f807909920edc238885f10e2145408c891a90c714fc03f80790ac227dc26483b708e2217c438851502322462400c9930ffb1a0c52047f992be1d5c335807f00f201f451c8683131e28d40ec82430ffa1fe44009219243a) (q (ReplayFast.packedGroup 6 0x19b447e88af0c964c34363878e91fb23f446786c50ed114962cf8524a90b0ee48584a0d941a1a3aa41c0f10bb5520637e889aa8ff1dbc2b4872ea8f351e46088625182951f6608947ba5ca2e6aa3cc62f0c5630323f0c03b04761f8404b5477806a0192a3ac031012551ce0e78226815f066418b80aea8e315c40b553d1a7a20a6aa37d3c1024951b60188064986b19e433a8c34a8cf006ca33546b856a0c42a34c19b02d1519e01483d6a8cb06cc0fa5463909a1e92a30c1c9051207faa2fc287284646e2218c449105507a602b843103d14c063b79300a8bb045c28a545b896a114261fc6f30dce14f2543cc3f150e150c5425459988631342a28a8a987f15442a58c3e911716b40ae929b1115515e39c86811d49515626483b90d7a10dc8584343831a0d0ca2950d58df24352a29c0df0942496aa09c5e1114a22bca0985faa36746cc325544d80ae4faa741c47b1d05512e3b7856d0e5d411637d9044a58b063c04180f12589512634282a28f030e4c0218780a36b01648da54418c2a0cf2a1ec18b211508ae042828901a10746115822703a219823d9c105131d0dfe01987b286e70dfc1b9875ca873062c09d53f38cbe4fcaa1bc0e7095611ec050801f08a15096a128836a223165c888543581b6019a1e0c849078150ce2f48dbaa8630abc98c542fa43605e2a15c7db02f150a650693dea84f10bc330542590425072a10c11d213550761578310a8371544a015419a3ce42c2a0bc6f10dca0bd2a09d22903aa08241304d938652364aa07cdbb04424b726ddc6831b754dbe30e934aa32b16748ca53018e2a503a914c66f26dd218e32f8862955f0ca4557409781ae025a3dbc6810f6d288e2088a228f9316543e44e8f8b2e3a3a88dc6ff245107c602e81f0a017050c8054cb384ea32ca24ac1172235124e24a875709254be61f9803700c936663f5879700c600140fa423f80f6366211ed2f9047a08fc98052f99136232441b921925f20db2961c6fb258539ce37e8e72a8230a7c14e80d0a81f158c397540d808e01c2a05c11d26995026078932ca80f48f490d934c9c3338643915405855e500e08a90b4a44313bc08b907b8a22488491e503f850e3c6a26dc4db27bd359633686771ac93dbe81f8f6f028641eaa00c26904ce0a7411753ff8b46489a9fec04b23e94fee04080870931470604180870b210d6e09e835a8f9b04f417a426384c61f3254fc333153d1f4606091c086831c741a047c98b5e3872177c7d10f920bba9fcc2af100d30de1048c36a34f1c648d353f7810602148ff53eb810e4faa403c33306211ea63e8806f100e1ea29f8c30505e124ae27f892aa4cf216c2c7495185020a1c33147c9a4ce254411a87c8946b00f451a53efa5160c029f5c39f00594f9e145822e900f1ce48ef8806a7cb192410948cba88a01ba1d5c3ab08a11e1e3c382c68ae7208446585730621455637f9154a7c70a3c10053e189720faa726c70f1c994f7e1998368a7b70c2c53653d7a67a16427bbcf77208d4f5638d93cf0de94cbe656932ea7a7030405f835ca79f0af49e745298a521bd29e7c2bf0059138e25784e2a6970a441004d3fa6962afc2a88d3ea697152c2a18ac0a3271c1c8c950a78e0e429a001c05d00054cbe679833f19692b769978add269635ba9e4c71d0a060afc37a53c58b4223ea9e1c71d0de60bc26cac6ff1b293dde83f81431eed32b619b833319594f0608081030de94ef60c9835ca31b0ccc8c6880ca7771cb48a153b9866645229dac6770e7d4ece1998b86a33f1bf44d98677233d23ee47d8e689a130d2c68450a183b242829d8c7190c413b9e11d8ee6a75b030405f835e98a7314c0ec8c9ca7570cdc1b344dd877a13729d3c1d916ed4e8e5068768a7431c4c3b7856d273f18dc397539d8f1e452226ec3bb1a79135626e84d501a143fe38c86f50bd717ac87f539b8792148a9ccc6d50af54e4e37d9160a6ef19f437d81d91192228c90c82cd058e044436993770a454e462ae8e46a71f015c16a48b1855a1c3c458464d8d1619329c6c1931d25495e33e86fb1136239c92b88c111261afc119936e9ebb09b47ae5345a0e2144a49cd345101922fe49c88bea717228c4c353878abe391a45bc637116d4e162658ee4a6070a6498151db8a8a0464464922510e2476a9bec89b26f720dc8414c4f8cda313a9bbc3af0bfd4dbe2f0864ca6db1bfc97486cf2449462614c918910760d9a79ac4cd1e69411646785e120893ace1b484db9d660b22269c4d309b5256e4d9895b0c954dae1d792eaa6cf046499d535f85f607829adc6fb24ad4d5629e934f897216ea236c4c908d9434608c90d09bb30ab46ec5193a326488a9a5c54f1a8520ee3c4883aa6930a645e3534785322f229a2d21d0af52116422934385c20c72749d1ff1d260c7a9a0c2990d7d4cfe08c92248d832304360533d896a114a455c8dd1156181a2e0c4bf0b4217024dac11913694cee1569224a637070c98d53398a964ada439c86110e513ae2759222a6270d2498953318a86151c2a58ac0a65f2b742a285491a954cae9ac91b095bb2b74562854115a54c9e98e831c8ebf09ec169814301b61d7a992c635171536a637c8da8a6470c7c190808526394c86041808506414c7e05e80c503594c7616082c300593b8e03f8ee2a44b1bfc9125247a48e126298dc2810451) (ReplayFast.packedGroup 6 0x545ea8b8faf01d254647d880730d62104c7d45519aa2e3ebc07495191f3e01cc20986bb1f51546e20b8072aa330a1c074950b054d545e20c8cf4a9fb0fb41fc83eb073a3e9250cc18900b60b4c00692d1257a4c3c00881f8801b00340078a18a38b01f40db8a029e8306dc16981f924fe223a3f5cfb1019e030425184a9094e3ea47d68fa707ce0f8c3f585e91e0216bc27447eb87c648242d791c485ab3e540c58fad03063e5c30181b71f561fac7d182851f3e0a4c7d88719019e031c6e78dcd07ce0b54a7d8fa70c9253f47cc81c5005a042c8f794fe8fd709ac060818905a607e43f591f31e8251de0388f2685ab180c1048dcf1b9a190c34e94a329fa0b547cc54658c063eac135804b00ae3c9c7cc8f0301ba0ff4a3b8791253a545c7ce828928ca3e6aa8bcf990c0608249e88f9b05063e7c12f823316e54f460da827503e94e060a08f949baf09b411993d11bae4e028c3d503230d54562958faaaa27004c00a930524fe07d293cc07d04ee4b420fbd27903ed3b361d08eccaa231aec7d7550f8d6a3e7aa86c6b51f51542e1c38fa0aa13006c8fa55078d763e7aa82c0dd00cd473602591cc85cf0b9c7d0550385c23e82a80c40d00e93fae03e8feaa9ff1acc7d754fd84662332a7dc587241153b6302808d29d94cc67ca92ad8a723eb287ad0f51f410236000800f01193bf67ca8f03255923469ab810526623e5c7cf8187030a3eb47d183771dfa234477d93af8d6a3ec2998c48b1f2e06147d180ef1df9056e44793af02b534fe20590fa95bb2b7469f9331159b154c2a68acc9adb152c2a88d6ca9f30ccc5db54f7a9ee32c419f8ceca9ef0cdc1998ca88a5f14bc29386f4a9eb14cc29b92429bab398c72f84671ba90c8e1948322a8b334945a1811d18f130665439458961314ec37a4b03827e2a0e38e853c94a7294c5418b0902322c0a541c115022e3062529ca8514a6047454154f39e12412aa78d4f120a2118c7d454f188ce11747d34fcd81aa3f32a77c86728a210eaa76c27d289d37e638083051bf153ae5348a75023a2942a74c9051e31539e1828e56a97311ec931542b8e020bf476c4aa180a252e2191c32303320c7254fca9f154138c62778e310af125e62dd897901a14afe0858168a4cf2e2495f8bcaa4a71c542af872e9fa313dc9294fbb8996171a506c11d244927e6a1588e88417082c0438081010a020c0488fd11f7610cc0aa89dc807f27e401f49d593aa273c21989dc92af28344ab50fd810202146e049798e76032406280870106499a4bbc32727ed19ce341867292231bec4bc44db83aa097a15cc2af09b500fe4bb803f0c46031405e9301035900fe3118a2d0572244418a803e857303140638623145a021404194df21fa1b9c1bb82b8a9cb0aec9fb54e3810a020c15d8322a9bf021404194dea9c3021404183290641537e1938320a9bb13fc2c954db9cfe38bc24b54698052141441594690b154b8e04d83290d0a099c134821d01e64b8c01652478652092414291ff0332034248ec91d079613ec92354d98652536410e9326a9b300b40b39322a9a708841948aaf29a3099c07280a0a8ab18c4a2a53a386664e8c9ef54cf8566044c1645425866650949ef54b181d205c2a53c3f3299d4fbe317862b19312c760c98e568bfb228458e86d30bf94a561bb88d0a3c3037406d8ebe9ef303dc09b4db18e163de494a4da196f630126cec6d3058d3226380863a98f710443204b518e021902482c53f29b2529ca58854b0aa224143aa875116a206e49b280e900e631ec64494b329a606940678d9d282209a26cec70321be04545c74c898e062fca63dc0e929a201ca5a8d4a729b205246e281451b3a36c429f94b10a96154c2a887530e921c0c6d08b51022a32248f08c7a96a31d4c3a4870316a22d148f0c4110bb536860c88701060a1c0ca6d8b19191216bc64391e127de36840aa8c62a9b71c0c08a8af4a9a34d9420c8e6aa9635344a5854d9a9b21c0454054d9a94e536c37b94d8a9b71c0c4a454d98e0e19d49b054d788f6039c25584e4a9ab08844a654d38ea61d2426fc4df01a15346380854b0232045c58f54cf9dee015ca5c54cd84fa09bc76454cb8366532613781f4a98f121c40254c5880e104477b54c3a5da0252a60c189211552fe33a94bd8bbe4192a5dc0dd25f151360e1944c921319bc4844e198e163862a5cc7031ba152de2a5862f158552d63178d40a9671b6436f8195032214f226fc5b309bd52c63808703191a2b4c08a8b56a95f2d5c08c8b1e920b1c0c48254ad8c4a35daa53d4a7295a152c3178a7aa95b1c04a538b9b02322a02a55c3e329531c04a3c54a78e021c0c5fa862f17f5529638d82f6a9471a0ca50c5e90cc5515e2cf9456a93f0a5ca09549da21a162a9ddc63122da4eec8b5549b843a0c8a616c01d1859526602680a6952b2a54723549781d2069a81fc4bd207d525625e84b50bad524e27f83aaa7b30ac4164472b8e8e1d0c13087a886f31cac1bc53d1a7a24f62a48c7030e76165c3ae548f8b4639a2a46c59502d5522e27b8e470a3a015490352a99cca166c2ad8a9580aa1472187c33f056a0c3a2f1c73d255247fa1dac6fd0dfe2a52003c23b002a001c3f392ed0fbe025c0ef86750bc60ed48324e7788f6013473b5409810a0a34a04548984f607daa43c387016923f606a80668f1f))) (q (ReplayFast.packedGroup 6 0x19a7abd435164700140f9413b82123e5409d818b1f5a545c793888982123e5407a852b1e0604da09dc1091f2a03d409d408d811a16aa099c1091f2a016c13f80f5005222241438283050a0a047d88f9b1f463e740c4807d16464b440ce8fa91eae103c2088faf0c0a261410684130f7e3c9c78181329eaf0fac301898324fe2612444c021000250ea173d3db21ea3ec2103c2910c3a081a171c6d71f5d081e10382cf111d05c616981f2821309fc07a80291b9e3734082810702123e5c03d82e305ce05c47d8828705260a341488f9f1f463e747cd95350616017429c8fad11123e9c4ca84a5252505c617181711f3e04141428fa3020e483c30f41718212041c0138dcf1b9a05c47cd8619027a080a0b8d53505ce0b8c06781051f2e01ec01485391f5a12a47ab8f2702e2180c302952107d505c6a9a80c1214a3e64359952102e13d5e17381051f2e01ec13f82e3019e042408380291b9e373421f83ed23de3ebc2988c0188023eaa21fd44f236a550430180371f5e0cf47d242e7820a3e5c0c392ac85c7008400082e301a23bec1738fb12a4a543a173c2e30d4e37346e7810702120d92171c2e71f36444c1718f9d1eae3e8c0828f97021212e425984bb1f5a164c7d38fb1030e15d4324843f1801444e0ce88d1895a3ea2171cf571f46444c7d082e311a1444e25981051f2e01ec13f849d05ce3e6c02e87a725623d5c7d180f5004e3e9c21f822f060e2654889443f9f4e127403d827f00ba1ec435492d12612190c21f8575222712e47d6443f893a00a400d843f087a0e4c22d8fa507ae0fb420684091e4e20cc0354f579eae12ec7ab8109020e373c6e683650d4e3d5a584d44308a616642c6488991122c227abcfb11dbf14e430fc7651f590b9e1738ede8c33186430f86f49dbf009c0ff427f9dbe09ac01381ff1dbe444c7d8827f1ead444e76f826b004e43d630e82009dbf3e6c13d8fa304de3e7c0108a171f3609f425d8fb0911312dc32d8f5290673c0c7d082e31bed1d860c688d105c63e8a2d6c3ed0b7e12840ce886b1066134422d91b70ae2353c2d6453b9cfe3c9c2df84a1033a14ec7cf87611f5e102c7d292f91a9e1e443cd888910d616b4476857108b646da3b0c4b30d621d8229dc4b30a763e9419e95108a773c9c02c84a1033a4be429d93091f46353c35a92792a3e3ec26a7c18b030e06347ca8f9721ea3e8a29dc4b30d6a20b47d8452f80b216fc250819d10a62194476911308b646dc2b881ea8397373c6e694f51f5a072c0e6852f1f5616fc7d881c91f3a09e403e84a3033a00ac00e8d4f07d651041f684191f4a3c9c02c93e51dbe13fc921853b1f2a3c0c0c5925925f14f9625184bf1f4e53c48898649072653ba6a7cfb1018612cc1f0866928ee0ff46a753db8946129c7d4942d1f4d4cb6251827f25a146ee02e8f9d00fa1e444298fa112173e8c0c4890b1f29444e0ce84bf1f4e53c424f84d09e8b0a1c996477f8efe3e822e8c27927c90c967cf8faf0d663ec218dc0ed00e508fe16991132911000611f8f2700020fb47a2423f80020fb418d8fa9033a0c947cd80cd07fa0fcc1ff8fab1f4a3ebc19e852b0c06183c2988fad1f623e542e891bb04fa286411f8fa303323e5a000c31b1f520004250953080030c6c7d4819d00020c947cd81812a2e063c0c98f271f2e3e8c03d827b289d067606e95028003540c3018181019a067400083eb1cfe0e747d38fa500fe00dc8da419d864a550c7cd40018c0603349ed8fab2a5e521c7d2833d1f5e0674000953aa90f00dca9d53db864a3e6c0c0841508123ebc7d29541006e3ec48da807d00fe3e7488f8fa686370c6ca814f45817e01ca18dc31b2a6d174625484a51f6217447d3431b863654ca2e8c3a521f50c6e18d8faf019a02fc2e884272a5d17461928f9b05a6060409c87bf041a17423b0d1b91f6117461928f9b05a606040658f450ba20b4406d8f991f3a3e7c122876086370c947cd8191031e064c7ca8f971f460b4caa293db06361efc8f98005041a1e5ca4386032911551606680bf27ba54baaa1c27b2a6d06761928f9b032a3eb4200806b0f224c2495a8c69033a3e8aa9dd52f064a3e6c02e8181256601ec7cb8197033254eaaa0c27d29d954fe0e7822eaa7b11d4272553b9dfa3e8aa9bc1931f4554d606d9503aa2e3c9a0cec181033a0664a9a8f94a90f018c03480dd07f23ea4a1cd1af1f494f6e0c8818f1f2a36447cb43258322545c1924f57aa063e8a76dc61504010c961928fb11e4e46ec9ed43259f2a032c19281ff059e3e840c7819503263e5c76d8fad1f463d5ca1c4325838207247ce81cb017e063c0c98f97064a3e8c7d0830b290e54daa9cc3ff01ba12848da55379f3a3e647cf825f04662dba7abc7b925b24dbc0d881c103923e647ce88ef046208cc7ab8f9ea7b7064c7d181951f5a4f6c9b787651f614f6e0c98fa3031e3e5c0e581c927b63e72a9acedb260954ce0c88f94aa6306547d653db864a4f6aa97c1911e0546ee0c891bb1f2954b6254952b8a563eb28ddcfa1025e3c0c8dd8faf019a02fc06591bd1f3e1ad47d48427884e4f1a8ddc0bf01961acc8dd8f9ea8c3518403e8f9caa5309141525519807e03441429518aa4f03bc7cf552581de1162a91c49f072610eaa0fc291283d548620c8faeaa3f447c7ce551d8d623ea2a8cc6b31f3d) (q (ReplayFast.packedGroup 6 0x1854101419d85a64e0205ac1331f5206747cf80b500023e841299415035a127425c84b309763e647d68fa71f6206cc03f89c704fa083429782d684a73e840998fa9033a3e7c05a808d1f5e545c793805900023e7403e82751fca4c3c106827904a6034424e84b926a63eb4297c76113223e52129cf9d010e25bc1298fa684f33e7403e819d2a2e3c9c02c8287050a3ec47d1890b2659094e305860f0cd23ec43248970835b172c7cf41339f3e00040468faf095a09e47cd81ad282a3e740db841109d204cc13f8fb1144602d415382a328920a141188fa304a61f9c96c85d111de3e9c7cb8e7f1f62528ca7d861e84a70a8c6e793d1130a3e6416782531f42481417e4279850618544a241ad811a3ebc25684111b9a373c297827f1f620004a0a8f9d04f204cc511845b016a06dc1528285035a3e8c23c84851f4e3e942538649072610ec42b8859261e4ea42f389848a5f139409984e90d0a248a0f2c41d2a7906b66e78dcd07023e8205ac08d1f5e180c31e83ed03ca3e6c0468faf2a1602d47d8827d0002104420a840b1f523e943099415035a3e747d6807d0a5d06b600094151f3a545c79380371f5206740f28f9b094606b404380d10a720a1478191bb00c906b67d4800127ca16f40d64613897212cc7d68fa700fe14be2058fa5082a3eac1f695171e4e353c29745ad836600d4a8281df0fc61e620f2c60300020a0c3098944811b00fc046860303ca3e6c2d686138506080c46841e5811a00fc00086051f6202b61438696811b07947d8803f2a2e3c9c000861b1f3609f4309941501a23e74056828500fa3f947d1930f253a1e443e5806b1dbe3e54781818905a654b404647cbaa2e3c9c2008fab0a5654b46348fac8c37186c01f800107d250fa30dc03f0002186c7cd82830f96080c7d447bfa486080230dc1e51f6200fca8b80010c2650540688f9d015a0a147f28fa3253a1e44a8b8f2729fa545c793806b00ce00dc76f8fa51e060e7420483ea8c2700fc00080cf0f9654722e5c2812a51109602584248407080c25d8fb103961ac47d741cb83963b6a101c0ef0002251209cc001097204e414180ef128904e62958fab07fa373c6e68f9f0a7253d47ca8f0321ea1e4495a820304020b3c147813903123e8a2d6c001288d109e29f883286c309bca9a800500024c24987806b1eae3c0c167814086af0e7435d8faf0d6a34fc7d843259f5e183c7d842eb8f3614fc13795351cfe16b47d6853905ce04ec7d142e79f2a062477e42e387ee3e94256833c84ff07947cf8faf1f420c947d580f12a6a12c417182eb1f3a1e4472982e71f360a4413f432581e212c421342ebaa2e3c9c07884b1000a373c6e6853f064a01ac0338f03005e00dc9ab8fa505d60b7c20e902f0b950c961fb8fa50c1e0cf2173c00500024a747f282d10c060b3c9ab8f9505a63e8c14983770d46190c65942e38002502213fc0010c2208ac92786a31f3a3e643218ebc847f0e7469f41e593163e82099c4e50b3a13a2056cf272a6a3e7c1438fb1050a3e8c76f95351f3e06747d480011f2a3e841c380ad25f63c0a056d5351f3e0a0c7cd82851f460a1c7d88605015a08fa084d2491f2d02c60798f44804700140118019004a00fc7d7860f0822270a002c2e31e4e04cc3018005059e04247ca827f0052373c6e682e71f360b4c7d18fa1016202b40c5818302623eb47cb84b906ee042c0868ebb1f3a06dc0fa929d0f2201ac1f691ef0a5630047d740b182123e5400282e71f363e841698fa3016204cc30182cf04fe000419281e51f3e0dd41af41e582123e540028fa105a63e8c1bb813306ae185c30d827f0162180c0848f95000a0b4c7d18325059e00a400d8021004e00046e78dcd03c90d5e13f80b10266180c0848f95000a0b4c7d183251f621acc7d781330c26182c00282cf0052006c01080270002373c6e691a906c10c96142828b1f3e3e74a9a8fea85cf04cc00282cf004e187430a936306490b8e09983e32a1102c6a818133000a0b3c0848f950052006c01080270002373c6e680b11e0654b47d08fb112be186c30b8f9b05a63e8c149837703cb46a41ab40b183ca02c405b81330c0604247ca827f01ea01ac98291f31b323e6c30e86151f623ebca968c0083cb02dc0848f9501ea07920fccfa31dc23e7209dc6b507363ec2099c005059e04247ca8fa102663e6c16983991f4504ce0138202800b04247ca827f01ea001424e84b9096612b47d68fa71f52062c03f819d2579001600d813b000a3ea4099920b1e4d04ce0028fa9027604cc77d93c6826704cc7cf9535005204ec1f586030a0647dc084827f1f5614f4781888923e61e5c6cc8f9b0c2a3ebc200806a826700147d4802902760fac0108001026603cc3e58f45282a1faa002c02902760fac301810904fe06741718fad0a563eaca8b8f271646222478183fd1f3e1efc8f982e7041a1e5c7cd8065000a07e2591c2e31f5a14ac7d58109111247cc78183fd0f2e43d2171c19d005204ec1f586030a0604247ca827f01ea373c6e6818b09424af403d800d1f2e3e6c0858618827704241f6813b23e61e5ca8b8f2716463e6c1738f9f21ea3c0c204841505c63e9287ad53500d54296a208fae85cf009c000813305060b9a591d5171e4e04ec8f987970f7e08341f6827f1eae2c8c7cf80b102652c8e1f6827f1646) (ReplayFast.packedGroup 6 0x545c7938023011a3e5478180d3132254aa0acc023011a545c79380031df604ec3c881331f4a015c0ac80ef1f3e00447d083771e0607cc16793cd2a210566a8b8f2702663e9401180bd000a06c41ce802c82770044a8b8f27011a3e540018fa106ee008c0698059253a003c429813103060b447cb8f9d062e4f4a007c07d00f6003c7ce8f97212607ca001c01100060ddc7d0400382123e7c00880b30006008c0468f951df6062c7d680110d761ad4192813a816b008c0468f951df6062c7d695171e4e0ff4a8a400382123e7c0468f952a2e000c79340b3811a3e5401180d32a2e3c9c03e807b01663e747cb909324f9004601180d32a2e3c9c02c808d1f2a3e8c0c4815925a24c3c96080b51f360b4c0b88011130502d605a95171e4e067401a8f990382008c06081fe833b02347ca8fa30312545c79380590046034c0ac88530f2206fc7d2819d1df506fe01195171e4e04cc77d4159816a02347ca8fa302b23e6c169895882b3518405acfa3016a05647cd419daa2e3c9c01180d30186067403341598046549c0ac807d1f3a008c77d95110392008c0608eda82b302347ca81890046034ca8b8f2700b2214c3c881ad02b204cc7d241ad9df6008a0acc08d1f2a0624a8b8f270046034c06180bd000a373c6e68fa105ba0ba40ac8f99006a46d40cec3ff214905660e08ecc821303bc01140b5804602347ca81ed1f46034c00280010e3a06fc17b8f97057605a2046c02301de14c47d595171e4e008c04683fd1df5023629c8fad0a623eaca8b8f271f3e02347cd802301a60d8443480b51f5212842df84d106ae1aec78486b51f4a3ebc7d38fb10266183c17540b581e2008a046c0050efd008e0ac80230972353c7d6402382123ea4a8b8f27011a02d47cd9535000206747d18ee11f3a008c3018fe5253a1e440d685311f56109c58241adaa2e3c9c05a8f9b02123ea4000819d1f463b847ce80230c063f9494e879102663e941f181591f2a060c0c58f971f5a020c299852b01a2519416a4023833a3e8c0ac81091f5202340118f95031604ec7d64023833a3e8c0848fa9004602d47cd808d2a6a545c79385310a723eac7d6842707fa16fc29d83611f4e21a426883571e1106760f2815982b23e7404281091f520234000819d01a20a349d7419d811a04247d484bb275d05660848fa90046023405a8f9b04de545c793953500b201f47f592d10c064c240998fa5073a05644df93ae82b3545c793808d016a3e6c0848fa9261204cc7d283ed08120d82099c03707e65412084c023011a02d47cd826f2a2e3c9ca9a8059000212b4084827f007e03441468f9d00fa04cc9688feb2612180c36b943882670424256800104fe00fc06882930405042625695171e4e023405a8f9b2a6a000409982031dc23e740848603235e3e9401b815910ae4c24987806302620b420acc1cb095a042430183eb072206b47d38fb1000204cc1018ee11f3a19240118e89087504260d68fa71f6212b400081cb0266080c7708f9d0c9202d47cd81b70046023413780051fca1f9c96c9451042e0c1c272845b087a15c40ac8108826706b47d3807f095a008c04680b51f3609bca9a800102663fac0ce81f88267023405a8f9b04de54d40d68fa700fe545c793805900461ec43548fb1095a10fc1298faf0396180c1f582e3072204cc7d5419d8046023405a8f9b04de54d400280010b560b3c0ce42539f621acc04642039f4607960c4818d2661072e7d881cb011906b67d88023011a02d47cd826f2a2e3c9ca9a81ad1f46079473f83ed0822103c7d782e729da14e40c68fac83cb180c1f180b5011a3ec40d68fa300463e6c13795171e4e54d450c8f950a6214e47d58fad031a07947d7840129d907960d68fa300460234a9a80b51f3609bc50c8f950a6a0e942568dcf1b9a47bc002800102820b7c7d041ad895a008ca8b8f27011a02d47cd953500023b84a8c8f9d1f5e104473f860303ca3f948e28fa5253a00dc3c8943507ee3eac298852b1f2a062c7d64023811a02d47cd826f2a2e3c9ca9a8001093a06b410182e71e063e8c7708f9d04a63ea401182791f6246bc2538fa51f4e00dc73f806308221e447d7929d0c0a3f92129c2531f5a023405a8f9b04de54d4a8b8f27035a080c1738fa30946127c7d88fa7010e047a13cc00100463ec42538fa7258e127404680b51f3609bca9a95171e4e06b410182e71f463b843f5402384a63eb404680b51f3609bca9a95171e4e06b410182e71f46008c08f4253811a02d47cd826f2a6a545c79381ad04060b9c7d18001094212a42528fa91f623e9c14992c6840712742958fad09424f747d441adaa2e3c9c04680b51f3600140008dcf1b9a050416785350a6214e47d58fad094212a42528fa91f623e9c13f8023074a4b1c200828d1f3a0b4494e8791286a1b5c0178fa5279e4b3c8d74131859e00140008131270102d604680b505223ec4a8680b5011a06b41488fb103971acc2088fae835b02d41488fb1011a53fc05a82891f3a0a447d8808d1b9e373430a8e2f1cfe0ea47d386690c9206b4893834113ea3e820d6cf9d052e3e6412f8233170102d605a8fa9000212b40688025007e3ebc30a84111c5d04ce2ea868909c2116c21d40b5811a0a5c05a95071f5d02d630a81cb0c2a000425d8944811b3e7c0468faf02663ea405a8f9b0506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af468986251a213c0e9d18d0d21a9366e6cd8e649dfb3b7c6194efb8666239c97492fd0d9e201a777d379100d3b7ea2c934d18f1386e3aa87471c35370e6e193369c3b0ca46fb871509fe1f242d785631c393b6e08a82790daa4892766c2af267d3aee378828e9d331bf437f8b8e9d1319d45f44df7865606a267ec32b19fa16bc0d4415987760562398c63d0e6127ce4f993f899fb0ca43ad8df70cee0cac67e4d0f8eaa1d1c30c82f699fb13fc2c58cfd0cea25243368d0e99fb112433a8cfd1a36252415c8c829d07260c7144e3d823a2aca715d1dd1c4f389c596811914ad389e08e8115155523ce69f825b0b5e176c26c88f29c3b0d1c29e4e1b8c320bd270bc32b060937de19583291bd2366c0d44de99cca06a26ebc6750cda2b826e7c6751591373613d827721b923ce27f8e1d068e23ca687cd0f1a660ae45cc4d9b84ae1f226ccc6e70dc21bb4379953e8a7714ec2c84d8d867e489a6c4c67926810b5615f82d49a9f1c0c7e84d3f888a51a2326c66d0c991cae39e872a9217103c4854ce788ba548a1c8c7390721330630e941e9967167c9cd42efa5320bba643c0d528d923f601888fc98d312ac7414c19896e4fca600c14528792f763b7919497a713dc9544b8181ce531a591c32b28012c16336930c953f1bf48f2405f80be402a458c6ff1161246633e89188f531cf43d4492b8e7624aa1d3c39d074e148a485c4ad12150e261c4908a95371be437f8c92950b101c6f44a6381c6028251bc053245528b611a9474944712aca9e437186e20df43ae420f8b0e083a32fc28d0cbe330250cc6f91191280e37c88cf1136229446b87230d961b3c2fc9225075e0444290478d8abe1e324fac6911c69271e20a90fa93871ad41b649b78c6e0c522b5c56b1d3109e637e8278932319e486a43678d5e0d9a4c6c6851c35262e4598ea28c531bec31485df0cf6479ca42498396aa4f7a4b8c1d91d4d10d634586911b19077615d810b02ad001e0d9805d047600ec03c87e7000e4bb43ef877b086a025c0ee82b30cee044c912496f898a05024afc675167d25662f485ed045d25563338661117f0a3435346bd917e1af20d6c691035925162cf851c927b01f498b490b8baa2552477c0551c2d234627c899b0e761c0c732855b0b5e1f2412d92a901fe0e7c4799359068e0aec9678e7e91674cac2ed42f3a556261a147c2f305ea0a3c3df48898b42444239bc5690e6d21662af92309067045499d48198cee4e123f5c6fd1c551e3627b8e470a3a1dfe02a839d07ad15062a0877f0f1a2dda3f1c81905b11e363c68b730c6e2dfa3e5c70b0f631be49b0478d8c461e345be479d89fe38ea3c6c6750dfa1a446f388c111f21af42df8a148eff16f460c45418a82153c542476b807a0efca3180948daf1bfc467873f114a205c36b47618cfa076445092350daf36742fd46a9907e4f7a350c89b0d2f20dc9ef46698176339a30fc9010ed5186e37f91da8c271534714460d8d1622ca2f3c11502322cea2e8c2530be6485c4c645cba47223e4410887f27320c4229dc16902de066c2c5452f9efa11847bd449d824e420221fc43f093a2fa2294c0c11c4d12767b5843f076e2f6a21fcbd31ed510f63b9893c88771a2c91443c38bea01a451b83c2886f12ac228437f81f20dfa213c4a51ddd0e66081920287231a0c91d438fa93a3f521b0cd9b24790d5e07f816a868303fc192c18f02d50c1e07182eb809a0282174c66704ce12dc4db42e79b122f72116c6811c79089e0158227045a0a3487142e38d060884194826685c319bc82242d78dfe468a16ad28b129a0d240828f7505ed0a461de90b085130f44854427fa27e442c18590aa84f3045c715425380521a82121c243169e04546434243822e046458d421794c62a6a106c087096a3c5a008c0111fb63f241198fd284071d2c3ac838e83ff13640d741f9a0f240f40a18f6c83e7063ca4b41f19ede07c480181491e7507c60a381451e6107969a58662839717a431c41bf8e021c5c3b88a2d24624abc179838f0c1a14a20d6c6750c4a177c35e84370bf106763ce8791118e132447e4171855a500a0acc11d140a145209dc67f0122090a09cc6830442199a098c02d0be20894084c449160d02de37886e505e102d6250818d10a502ce1498f1e811b2a7c19b833f1551008e023878c8023004488382372195004611d82352185003e02893ea801b1a7c35384b70ccd001622180038d02175a000c02301de3e7c00082711f4609b47ce82731f6209bc8c38f9a8003023401180d32a2e3c9c00080051df6128425180031f5a3ec47cd852b05ce3e8494a8fa2800b000416780051f3606b42508fad016e02347ca802301a6545c793927d0a563c0a002c0231df6000ea8b8f270942128c7d68fb10c3a04e2000c0011f3600447d082e11bed00060088fa106ee545c793800100063e640d9802301a6030400880050f224a740f982cf001a394c0848f9f1bae3e740fa808d1f2a02cc75d81f103063e5a006c0031f3206cc0028791253a07cc7d080110046034ca8b8f2700b204c44298377001d00160018f990366545c7938035002202347ca802301a6030c0338fa11df603bc09983ff1f3e3e947d780b5067a180c50183990019000e01195171e4e00140018efb02761e440998fa502b208340b8807d00fe3e74a268fa682e3) (ReplayFast.packedGroup 6 0x2347328bd3024a040407e80611f9e07743ad87470e9e056c2ed85b301720cf43058d4e81730cac11881dd00c2023473285290e9e1d6c5e9812501fa056c2ed85b30b6a20bc194835d04a600840d280e91e3604047e784f70b7a1d6405c8243040e1fd44d880bb07d60ca43a38d4f12b2528a05cc0d30e8e1d6421780b91d86210c353865d1a9d02e605c8ff31ff21aec7ec40b9839202e42e9825d08c2231c3d2886b09a20ffc349918284bb458c1389134840f44c48bd86b522e9072612e8207093e072212ec185030641fa0e4d08d1f1a45fc0c184a70391090e3aa874706ca1a9a103c1c91f1a3d8435d8f90839301ec02c803125a205b4960908d22c644d4447833724b5056e8d585a8811b023429c815a833b090c565811d152d056e194808d0b6a0cac2bc832903ba02342da92610b6604a40ad806106561d6c3aa87470eb208c40e490c101a603a407180ef1fda0974808900920ae3ce4000820700624084169888f256a067212ec2170666097408a8e3c84bb31cc548922118e1085e4288e27151d081e3aa87472022402481990571e7200040c2805b04e200c40b69053042e4424463905f0f424b04a7a8206842f116c23389b1209905b6230816c839307748d5408d8252056c03081dd06520cac3ad874f0d7a176c3e38529019a06440c981c910da01ec046907f1fda016c07d8def286e094412e8b8123e6456c88790d322ae06d43c0408d86560ca403086bd0e9e1d6c2ed85290f8e03340c8819303ba056c0e4886d23a230fc0948759011a0b3c38e82f704ee23cc8c0905d02e63fdca1b825122f219848908649042d23ce0ee876520be42440b980f71ef23fec3dc943704a24a6c8bd912306162652436cc3f217242bc3b2808d21761c7417b82778c3a1a9a0e4c75b0e9e1f1c0c98129039242e485790110ec61d9408a811710a24e8c63841c98eb61d3c3e38191187e064c0c085db02521d6413b81550486411c82e8333067e0c2c3b28caf2052417c38e82f703924dba13bc851208e402413b80fb19d6058419b826290a3045408b8c6284ef417480487650aea417c8298863236e4824223943720521364a6d82770c0618747a0902082db127c0b6470587da019a287c1790fae1f4c90c921d1e1510160aa81150e09056e03081dd06520cac0ad874f16222c4c3ad87550e8e1d647418b1f0e2a4c04202812909ee3a8c5e98469a91621b2202cb1116260ccc58d8e6516321bf420285db0b6a16cc294882f06ba4f7c6da8fe722c620dc234886f162e48fc2874405880a023c17d813f23561f1ea4181a4880b2c445898333080a0d6417d913c880b2c4c38e85cf01e23a0c61f81a5163e12b4260819326020bdc208861507d5056e194832b080a16d40ad8579a7a606920adc32903ba10142da92610b421d1c3aa875b065601842bc87590b9e430407788510252056c3e393df066620d48b19129231e1ad43b6415b965e2cb4713815b09de144409792a290a316cc27b8ea317a639940888125240e040427b85a10eaa1d1c3a785370dea230c929885116562cd48ac90a70d222c846878b3290a30abc15c9319168510163a787470eaa1d6c195832903ba01842bc87590d7a176ca4190c10322064c2d4812902b610143e3cb3d1676179c5024405897e3a0c9ef833305721f1c41c907f02324c0442881430c4610442028b4482b72cac7139009208e404419b815a9187182c19e45a989ee46c4751457994ba295c52c85790e2a4c042d4948b09ee4bac9c38bd310db14f4129840b024a12e408091ee8b530ccc15786ff14b64f7c6da8787106e21bc28785f714c115e652c8e8314c901860ee83290ac6156c47980610af216a43e3cb5f068e2d5c5028b348b533a0c7158b2c8af3230c58f406191e6158c2ad856103ba0ca40308579151e3a0c54e45798af216a46358cad18c916a69108e83192515e66468e8318c501864f9811505722aac97783390676018468289d11a021c1c91193192402235c46a88df0daa0acc3ea887f231e1f140bf814b01ae16a495e8e69094e15e2030c33b06724bbc08a82b923ba240c4f08cf91a16269c4368877231e1f1c40b814d0296533c03085a9257a1d9c2538e30955704546898cfd06d2342c41b886f134d27ce5558347023a389c4f9815515952aae5588ad328622aaa558d1dd15b22ac44d382af02aa21b497e88069a27045467e8d05280e35aa67ec369106e20e491a880f1c4131be31a8da8940b28144d348f38ab6158c0ee88f2957710cc63748f3865623cc1948231157631cc6388c79152232b608b8ea0957723cc6568d2d1a4a30cc9108aba995b23cc3838cad156a2acc55484ef023a41ea656c1151f7a477467448f3967a2cec5a18b1323fa29620eec329065608c467e8e1d1bee1f242d781dd0d7a14fc6cd91551192486476a8efc8d7b1d6c3aa87470e9e1d64a41818f218107760ee86bd0a7e33f476a48c39d062c42382d42f2699077670e875b065237dc6cd86bd0ac21f242d7832b09fe1c1438e88c3060a07721a3c8f3295e045c08a8c8c83bb0d1c0ee8e1a8e0b04a41ac82ff265e40dc38288f395a6299408e8a9c8e0b40dc1a390750286055ca848f668d7b1d3c3ad83291bee1f241a385af04b6387467e84ff0eb223cc29e8a830bb6474493187050e3212fc962821b0cc61a1c7818cad2746)) (q (ReplayFast.packedGroup 6 0x77402d81c902da081c12880b9068e08542d08333048d085602d853f06561d6c3a78214817305b40e4832b03ba016c10382510a7e1d6c3a780b90b4208563e3813f032630fca7340b9866609dc10a80b90a96093458c42159926085458f427786664d344069235231e20dc3b6937f0d5e4db2128c71d0a7e13dc5e98e650222049407e853d0b420ae41998251153a02e652a80b9152d0946199824d163e154c7f18b150c5e18ac1f18c98849b0ccc10a8c93048f50a491c42158666055491e87d3231e4bf4777420780b614fc3ad87550e8e081c5e98e6505fe00840924207865207743a787470eaa1d6c195805b0a7e11a42d0816d039208541238207171e15245c5420783e2081a123ca6914a20ed453b82af02aa3bec4038675104625247204215842a29d453482af14a229ec33a8a0c842b1d3c45b81290e8e1d543ad853f08d216d42d985a1042a2e3c103cbf1040e2bd210ac3330dfa07c45748db5022e1eec294937106ba1a9c8d6902c83e3046415c416d86522bb41948b8706521d3c0b687470eaa1d6c02d853f2602093417f8217065611a42d981290eb209dc123825103e20d9424b8529092a1bfc10a88e9244a2edc5da88750daa53c428944958c1e1a9a1b2c74f0e8e1d543ad853f06c911a61b285da83e307741948863048e05b43a387550eb6016c29f824d05fe04a43ac85b508d20aac378922524120e940f8821488d307740b683290b6a016c29f91b710c6094412387470eaa1d6c980824d05fe04a4311871d0eb2472c10d84d509360ebc37f821511921ebc5de427782da09dc98081dd06561d6490484b3236e11a45ee840b03fe16d4294882e88d30e9473f90fb29450bfe980871d09ee2f4c7328fcf291614f4129840b0b664f3c8f7427782da1d3c02d853f06561d6c3aa87470eb209dc1b282fe874704a45e9812486cb1eec0f58c3f0f8e064c1b242ff8dfe1d3c0b6930100b614fc194832b0eb6176c2da85b3034a4f4c07180ef04be0754166881705fe085439f42ff8e3a04a43de94411f9d09de29f82ff0bb616cc13b42ff896209de2948842849b1d6c3aa87470eb202f406290c082db0ca40b689e3049a19d44ec424d807e43520f8c66103e213548db42438c5e446210ad1ad20621ab481a41f184363c020b6ce1700b614fc0b685b5027e30fc58e416d8e3a1d543a3816d09ee2f4c7328253024a4f3c07e8e1b051d05b63a7875b0656016c29f87c70b660ca40ee92610eaa1d1c3ac8231025209dc10b900d04863cc402c85cf207a430406e83fd27a6038c0779037000240ac0c28271006205b481d87f50c860bfc1269023042a1fcc98480650a7207c217fd02b04be218c35a904284ef295c596854b1669090e3ad87550e8e1d6407490c083931d1c1958329039209dc17f84690eaa1d6c0ee805b0a7e090c732811117a608c41d182c9101a205c97e88e10af2143c24a8b428af34ccc619446985560ab4157857887470bfc13b81c906520cac3a383a308d20aac1568579925e327a234c32b0e8e1d543ad832900b614fc0e4824304620e8c6198e65022209dc9128ced0c6619ec3348ce487470cac19481dd00b614fc0e48e6502221d1c3aa875b048609dc17f8bd3055e4d3440692fd074611a424acd2d02aa507499793c9024911a60e48e6502220cac13b82af244a11a405d84950cf62f1224ac6771a3511a69708bca87470cac5a19225167e18cc33d8b3701762ce217fc2770e8e1d543ad832b0652016c29f81c90486399417f8111007e272c72489f085ff11a42f882ff0392016c29f86e51f9e0e8c13b87470eaa1d6c195832903ba090c1d78e6502222f4c27b8231005a03f429e93e1017612546ae85791a1a30ca2bcc2af0cee489224ac6ff092a0abc9a69225102a15e43ed923d12bd15e6696850f8e0e400224acced297e33ba234c2ff0392174473242ff8392016c29f8fcf0bba09dc3a387550eb60cac1948243075e399411885e902220bfc6768d33055e19b491242ff8dfe044433a88cf0e7e229440b85f90c5e425a13bc32b0e8e1d543ad805b0a7e0724121825d98f209743178c7484bb435433a8c7484873f3c7328bd309ee1c54234930083930cac0e48bc683d706443e341c980b614fc0f5875b0e9e176c0ee832906561d543a3823104ba04a435e87c7019a06440c98c3f23a2090c1b281c909b209da0e4c1c902aa1254a7382ff20190d9638a9301011e13042088e2f0c2a529417d42439552152c2a48c330486339219ec69d0bad09de1f191b70dfa1d6c3a785db097e1d644aa8d5f11d2233c3ed88850f120cf413b8b4326222d0213bc15504ed0cf6619931119dd09de98589b315762e6212ec75b0e9e14fc2ed8ab50a9615246968d150487104498041eb80b60774194832b0b422f240f58ce918e22cec559820782aa045428741eb95de1d3c5d884ef02aa15ec4408885243223fc0f58edf0a96502c54841eba8162a442a48c6d116e285463b415b82aa056a0e4cb430a8e2cda0adc939269902e60aa85ca811b0474682406180f615d425281ea80b70774194832b0eb61d543a3874f046201840468bd31cca0494129802101fa040407f80b920ce056c02d8fcf09ee176c85b85b50b6614a40d2882f06ba3c6c06980e91f8242bc8518f4904e20624018816d216626c422d80bb221242ec1b283ea8173) (q (ReplayFast.packedGroup 6 0x343e9a48b768b5f1dcc2d74d0d9ae636049428b6499ef0cdc5c24cdd8e161c2466e4cef881214f2595c327165516be2d7898a98f331e41304ced823a41ca675c2ad141933a6071826499cb1a1ca474b479cca094c5a345e78d0a179a587d09d1f6520ae3818b0e8ed313dc2cb858b0b221fa42dc92be893b1c1c3b44163893a058c4154cbb8e160ab408c854b216932de2a98547159d32b67ba8cac995f026c24b435b8a060d6a656c20105060982650c0c1019e139a1b7c36f1b8d327e1ad812485df0bbc0374c7d90be15742cb8c7d0a7907967ba81e4993304f417b4c7d833e4d521adc71d06b531e6940826498ef1c7427b851e98e319c4219929098db16543ae4c679ada29ea0e8c1d10cc9297e52f8bf298c74b7c5c84c6189ee1574290451f8e061bd43a2851e8fd31c0c39d84f90de90bbe3f482ee98670f3c619842c98af2a5401644fd8e0613f49ea4c33808e14825dbc58b0ea61bd25d8c04d04d12e761a9835501a12d5e02d82668eb309843ac8264968f2f4c5a344eb8e0e168c2754b5597a6156c5a3c3d71f9d12f60d180d0861b12f41864b4585760d248f8928a96831c7ca3c871f167f0f8c1214b3b8e0e506c53d4b398652503a280c50121fd2cbe1ba8aae965734249934b178ab63f3a4c5c59b09ee39942ad898a91ef16bc2bd48898cde504a123c24717c11aae19f918f25fa489c2d0946b029e4442123c2430d562c5c4448b39162e091c444ccb718fa0cfc47b8fe3029e22245974b17962e33da555c1551b851aae3558c7f197635346a1867526ce2b12355c6ab1a8252d459b46ab8d5618bc59b86ab955632dc63e833f16762cac3554b3b98fa392408c8ac28d574c1c3559192955733dc6508aab167319d43e54b378cea4352599c68b15512cbe5a38d44965752dca5a4b218d361a740684b1da3c60bda58cc6fb20c921f643e857e848f18bc1238c56962f091c6304b15913e224c914424789ee091a587c4f721fd069606180cd03492c0e33b86751a752b4e5698b0308c211747ee4b03a282119c7ef452f8a5e3e1422e84671e552b4e7f0914708c6450a108c21104c12aee0e28ece95572aac67c4ab38cfa2aca55ac1d9254e420a559c1d90cd1291e08a8a4695631a1491d4aab8c5e33da554c7890cea527c35f4a9f84424b7409c439b87360c5c218439b8d02112408486650bd20e6a057ce3b0dde02ba54ec8c11b1102be2cc8449021202bc2c744dd9a8613746a6413187ae10c40b38130952f117c37a4a918b32378a41dd08310763622547c6830eb90f261e48944903b0c1c092812902062072297c52f1e512a363b881e094071c1c5014a658ce23ff2530c6830cc5296e1bb82f694b3165c7304a57a53a1e44a1a4a558ae21142501c6750c5e1ec216cc2ad05b127ce3428268939719d431289ca93e3383c64349d98cf6177ca0c49cb8bbe4152455c5df1155257e2ef86250bf1256611291fe92731bec8e349098c62352a480c43522c923ce3308667051a51ca453d0c50e5a4322447ca9f05921b548e142418cee0902436c461118d218e6d08b9290a3020c89745db8e921d4c2ed42438486445c5f0478f8d161e3a421c3290639208e3248ce68a0f13f429145059b06362c1548d7c893b141c282802c824f049c24e8fb508ce421a0ffc68503fd1fd65c1829917a11f8e2ca876f09fe1c542d781eb0a791f1e3b792a48f7b0cf44aa47bb827212dc6dd4759809e079a35ec519025109d60db827504251ab63568f630d6a3e3a356c6b10d663d7a33fc32904423702334c6ff023a4182322c0bf019a13a2302c46508ba192a2e0d2150b8238ea2f3c7031b5d174e8c5919123f5172e9f091d08af713fc29e457985ce18e48a844db86b24c7474940f381e613a224ac3bd114e0a42234cdb322910ed624b90cd09210da61b48d610cfe31421b4c67d0cf630ea1b2c7e306d10d7683889a686631bec6f343118df6242217fc19b24c10bf633a88c885b31c2c80042b58112136a123c6f922c219d429f8a0283bb150c4d341c98aba04a202dc32b00b606a20b6c5e7156502e629f8e4715b902363368da880b7072417f824700b602340888e6522aa02e41988ed311361c2c1988311274502e60888e65068d023612381c900b60bfc0ee808d0572324c58f8155266e209c3ed816c811b091c0e4805b06620ad4385808d05fa02e49ef93a31072206c16c83e30c0a18bc64c42fd8662386205cc1c9048e016c992808d86620ad4759405b848e0ca43a7875b00b614fc05c82ff039202341ae82fd1cca13dc7e788b30b420cdc91c8fe311f248d4317924d18cd0bf60e48247066e04a417e435da3aa31aa17ec2ff0652023419580b906b20bf481b408d8652072417f8247022239948aa83370e1e02341ae876913ee23e4480889b107e1adc9d5435d866e0c446da408d98d6023459a43118d563862123c1c90172077402d82ff048e0ca45ce424786661d6418881111cca45541ae83651652091c38393a30d5636d21b2c11d198a0554a12435d8222399462f8c590a962a32188c3330572316c5878c5f02aa48f437c87070fa60d848c7921d25fa1da418883130d0e191436a8209173215fc217866485ff02e41958efe84ef16d458142519e66051c802424d8102097a123c369042b2d54999420784023dd4141825e82db324c91e8b1e8173) (ReplayFast.packedGroup 6 0x662228c01f08a10cb602d832c845f08bc48e4f4d877a144a7a4cd9324662aba2fbc11d059a17dc9344f458bd24f52734cc9515b62d8484f8cd69b0319d46c04d9b83b202447e14d818cee320a57fc59715fd1c2e2cb870a82c7006c0b1435b80520d6a27dc5ef1cd10f2627d83c88dc71cec39c92090dc531f627b8c7c91e71ce44794061830e01825dbc59f1b35058e0628162903b1cec5db439b809a2072057c39b015d0f0e1fc83c281cb03946c04a5394a619f44a44f2799ba1ec26efcb411e89354e99c8d529ae74ce46b94d438442350c7938ac70036007c52c84510de2377c71f445182721eec2284f459aee4352393c5510e4e237c44c8fba9c1f1c0c7074f438d0608846dd832316420032707c7390d06383a7a0cb4121a93c6e5a08f1a9e673ccc9994a3f947e292a79dc94914a63cce96188d69e631c7409e850326a911b609e828e848309042368687284d08be026822e9d771bbc3748eba9e430f9c0164c9f89ee391c54a8253193d240e1a493e683f707ec00644eb899a13aa390c11d12063c843904f2b823a4d14a1040eb81d609a2794c75b04d13c9e6a1805105c50ed625883b4845f3b7c17580c1045d2c7658e89fc9e3f3dd49a14c6d8ee631b278dc70718721ec278bc5950b190e260c58388952f1ce454b42e9843e0ba26e1c66d1b853c2e0428081017a031c83444d5905e1352045c1b901160992168c2d11e134b6c13a49bf9cfe26fc3324f0396022fbc0488b829d13132c5394e5d9ac235f42198d8a962b2c547c54ddf864605aa261c1c50985028e02780a29adb1a242198d6c9aef19dc7444d758cf219d45be49d9877a27626b7d06b028e3d3221bc4d9086d28ce6b783bd1ab5135626a91d2942319b472e49e3a71623221c7c29724d504b61c78453267a0334096858c93331a1c47a44dd9aea13724a7c6fb1bbd17fe47488cf10ea22942ff86d10bbe144c6bb420b949e253c4f189991422082c5194c5198aa0c446284f01985a0e842f946638cc619942f78450873300b41cc80fd0a792b1e6a1804d05c510b621683e109cd2af65638abc8c0f177c3034eff8cf61cfa77ec6fb297934f66a88d3d0866351a1afc3bd22720a420ccc31d03320d7a71ece3d0a5e050c0934199863a06648ff4efb813a00b26f3c6790cea3142329c5f10ca52a2633c86751511126624d92510931194e22f8653010a379a1f2c3e512a92b963488ae49ddf033c9224aa98c4a2aa2113c5ef044e39a2749c0c101861a9a329c69f08be197432980c71d253b7ea688260920318e417389009aeb3b7c6ba83b70776358276fc3b90776355270ed1851c393b4e26c8681035d3b0e33b86751ac11cce3b787329b9f19dc6e74de38e72378a636c73b18d93ace37d92549d430fac4df8e7f019e0742749c5ef1bce47ac3534e69888e2c1a730c4b50cc90ece22683b2987319e433b86751871390612f82690d0654fa5a3c55b168d38ae3208e2a9c4f389c29e4e2b848604d266cc4af09c926ae14189aa87f7336460b43f5873a47da1f8ce2b07e210041fa83fb1ef9386e70d8f428a031ce42f491a70a0200b271ed4f129e64122718c7390bd2353a395d3e70e5538ae1f88e2b07ee0fbc7c74e2b9f020ff48b64e27819a4a0a710c02907b1386670c8a7e9b8f12b427443f19b8e38841f883f31f2138867c683f922f9387669e84cb1a952f8686a8be0957b2af42658ac09c37423c1f99084958f13342648ac69c3329e4539931514ed385e2cf84989c1f166c4914df7a1da051c836400d801a198a6f3c6630cca021c22f4dc7a2e245ac1ff8f7e9a6f01541ec4237a17a3f2c11b90dc9a5f030406581a69a47091498d4d1d895a03ca68ad3f5034d00c601980310001338e7aa8f830c923dea356c6ad1f2532e665c8ce307fe0fc47b44ce39ee20fcc8a24cd997de10cc60142f5a7c60bd2661d1f923ad32e68a78f6d07f2450a5d6c59b2602102c9754aff89f21c2c1cf85908bd73b142f593d495732d0437c9333101e34544644aa7810a020481245f9914221bc2fc86d10a252506042808104cd234605d88d1162d1c8e19482c1043a47fc19183568e1713e49eb9110811b023457f870b154e154c2a585511972332466c80bb162e0f8c66183af19c6250466f470b95fe2d043858bad0e462ae25d6caff011a2d042a58d23011a15442a9870b16822eb4391c72311c2345e41f868e975b2bfc68b8d2f01760f8c58b8d1d1a6e0ebc5d64d239a4634ce19b8e18975b25046994aff968219b486a408d811a2eb40468a7f011a2d04385872111ae48d45cc909f15fd370e33a8c0e9b6719b444d4daf8ab6454248ec267241a09a2046cb4101191f2e62787ca82db46840b6456b8ad62472548c73b15211f8e2b187e28b53156c2d44a2d81aa28b26a2c3ed1a89257e33a895e953f0ca454f4d3f8b3234fa659c4fb196536a628b812882bf1d1c3a1826902be099a11ec6ff04790ba61748662837f0be40df4da180b24aca6cdc0bd25c5362639e91a8878700d41e14d818102491a48ec59f123935b633691b29117061c44541718e1605c21bfc14906fd353627f838e9a8b0ffca534d438d06534a69dc67b28a91e0e37f87828f0301fc3c04d25a9c2536268dd321264d345633a866d19bd344e5528115164d1d3e8b5912d0d6a45ca12ac74b0e9e0982051c2550145)))) (q (q (ReplayFast.packedGroup 6 0x537c84c90dd09260c2c4e74019802a3d3c8708fcb1552119c3d08857118e025c35a8231046a42f487990dd0386197c146822921d2190ca9140159f96119c01e806d0032012402390bd2036353c87885f5188a07cc87080970fc21e8400a83c083e7119c01e8c9d03e6212420b83c50a1a43b20f9c46701b21e844348a3509a205cc2de81f32131353e529841900e5327625184a121e640fc877406d94a601b23b5c4670ed5311652980729837050c0a48ad920d92d4e9c4815084af43b46fb81490916406c15d8256968b127c8744aa9a61223f2529caa914a52b6629890ec955303c487586b50d7643cc878860f1d252a7635a86bb21e608fc8784a918d764382529c0ef21c126461188235272e43724bbcfcd012e08c411a90bd0cbe4372495c6fb1d3522ae7098e110eb9223e3128a9c91172bd45c7811514e9043e0d2852910a21164087487f8d1619b4807481d86662aa2262d3cf09890e3e41f87dd06da0e3c0bf47e9829e2802357c3c90b3e0ca44fe8f7926451a6e219878e8cb31bf44474657822a358c84f46278dfe403c36992248c23280c5a98cc702e2322a2ebcb29023a332a2e9c5d30d5e4eaa2c1c58728b513f664e8c9a876b1c244558626871700743bb434180fa387a116c5751115001638e83b50682377c002822d064e378c4a6822505763e6c1c58f6a845b0d046ef8327129a089415d80051f360d2436c82f716821b7436f928b045a478a1a0c00529aa06fc1a094790c76078ca3e8e6a86830c9c4a68225057600147cd928b06921c7417b91e3064e253411282bb000a3e6c98983b50e7224ac32b838b0eb900161da894d0446535494581bf000a0d043a887030bae063c34d858286830d043f483b5064e377c6f1871b07162d121a0c1bf167e0d24945818f000a1fa42f4871b129a089415d8977037e1ce48f1816b06ae30a417b801b00521bd427e8751068e175c3088e10800b1fa41da894d04460aec4bb928b06920c9c0df87390cb23064548887f0eba063c0688341041a00146ef881c90ff10bc3f485e90e364a2c0a782bb29aa06fc39c87490ee61bd42768ad916824ccc46b887f0afe294c4c88c4494a715fc86a8d4f0cf2294c60d927718792b662f487391a9e0d1c56c8dfd0afd2b666248c9316be2b6433c811525e605e26fec8870fba05e45804a91929a19643f485e90e360ed415d94d525161ce405f8a910e9230a437a4a91818602fc4a68c1925160d2419381bf0eba2a440d185ba952302fc1ab881d1682207438193331e7637f240ec703068e37f23f4c5e90e36253415d928b069206fc39c87e902ce20742248c19131e162437a8ddf068e04a46fe481d89fe4a2c0b2871b057617a43f483b5129a088ca6a81bf0e72162c37a87510bae52542c1c1290ea2502441784971bbe0d1c7818000876b4a2c15d8fb50b02160c2c283b50e3617a440e43b58ea653547da85970b2a0c9c3a68a91037e377c1a383b518213ed6945818f0ea60aec4bb816b1852006c0148f450e3a0b527d8ca0328f50fee6ef83fa902315144084fafa46a21bc7d745f790de48d42fb94809f5f0b2436a92ba953b1d8454e4fad865e3e3a72ece5d17953eae19482211b553ea6137906e800f06cc00394c89f4f015c028891c9f4b020404384969c5f38bc1f849e38cea278a554c6ff0cda1a2c3c7889b11ce23e497e876d0aea4fe2344c68915513e8e1ac806e83f71bfc83040f380b603cc13441e59eea07ec0f24f77893e11744764f3d819e508a128cf7704a205240a28f3c9f434e344fe4e21803638827cfc69110751cce4dd91d68d4f1c5c39944b189621a9a4fbcb4113ed1cc631d9479026907860f087309cbb0a645be45059cba14127ceca67053229ba7cdcf7527c60c72236c71d279e11b40164ce999d231e27ccc97b09253e5e39d85991561204640885c29f2b1a4438685a12425204640889a68bff1c742ff4f938d1238d27c3c4b112a93e1615f919c8a771664224853a9f031bfc5ca4d63a43605fa69dce2b0bcd314e2f0868b1a752a2e7c386d1163106fe39e81be946729cc1de8a74922b3e0453348a3961a045454547cd89c245aa1dac6fb0cea232445183b518a618944af8a331f0a27d22ffc2bf0f990ed633a86fb122a17fca5683bd1ac507460618443076a0742165c2cb130d06fe15d8349064e06fa22bc25319650eb61d684569f23099413481c3120528a62a48a2893b31bec4ec4c9d8c4a32727c7c2bb1b253e2e2f785ca9f0b132c5f74ea7839e3b7a48ac6fb119e2294753891519393e060ec8a68922b1bec48a4f7b8d162e627a2c7391e892a3e042808104c903b6076849a879b1ce454741ff813a0f340ff4f798de62a52012c019004a0f649fd4f6fa6b62e627b5c34922a50936042824c800b2c840024f69888e00b2759d38911f9245646489151d653d8e69f8a369ec3110c6844f5f86023b6269fc02b232d04c665984f914b20a240984caf8652088455782e309f6020404e931d1a363bbc07244d3855607547a442fd8df60bf20ccc2210331058e2f486810b3202bc7b084491a7e0cf40018109043e00b40b18b2109a632ba483c7390d0a167448389230dc21b747af456786561dcc8cc85669ec302741e687b6815f112409c8a9f0dde02ba7afc2211b261eec7608d08845b08b471d868727893d5e11094330d3a) (q (ReplayFast.packedGroup 6 0x1d40a283a280eb0fb452990ef030a01d40a0418587da0e7c2598a53030a46dc2b88585030e288c87541878046406c00a8a53097e12840c3906d0712133c0ae88051f95061e1f680230a62092c723804b07a906161f684b314a611d423e90eb1f960364250815d20da01d4125415d80f2008c80d801514a603dc0c58ed104d621420a0cf4f028a0fb4011901b0066005484c815d08b611d423e90eb04963f2c06c906d02e6050404a415da36e44441e9414587da294c29590ed07fa43ac8d284750b0e1f2427141038046406c0b980f90f221e4c22a92ed02ba008c80d817314a6061c0c290ef21ca12d43928a1704ad02d6a1e906c815b15d44d6406b807e294c35d86b121c202b4879403da9764fb47bb4023807a008c58b8128807b015452980b5004601ac8758407011e00f2035c06b1f96040c02a8023028a116c23090e9010e12cc9f5828721e61ac4878840b18590a1e529823f21e21aec870828701a206849db4145802a051487683fd190e1e6c435879325da035401185bd09a2128c24f90f321d2021c4bb8c9d21c101ae0a290ed002a2e0487582eb1e9e03741fe806b06110bae02a8a530d19040e01185bd002a294c07a80fd01fe41b484c818302063f2c1758b8121d60e1498287c110d60c241d1c0751e9d0c265c090eb14a60bac0a290ed004616f406e83fd06110e1600a83ed081a3d3c06e830900d721a4984806a820703f483680ff21320e7400a810307da10344f88f4e820703f483680ff2132060c081810101ea051487680151cf239ec98291f30f2e4bd47a78c8707fa100487590f1095a47ba0a2c14500450c2622d847d168a134212bd0dd145a4382125d0eb1e9e0ff456c41f3895a23620ddcc8701aa13c20c0c40b21e105063bc8dee8047008c094403d8c82090c8784023802a00f4875802321da05040c08ac1007a43ac01190ed14a616fc87781a7832a069a0c0ca5307de0ff48738f4f00aa01c20a0c181004600f405d83ed21d6142400a8a530832102c7a790e71d1e00dca5d91b705d61e4c8748ad3108e05020c0c02307c62394a3c90f08047157401141698c4a18ac5714023807a43ac011855f02d1008e01e90eb0a32439c0118509002a294c560940d1e9e00dca5d87910f264ad442383bf002614ac29890ef0b4e4c14836402394a60fcc0118f4e82d31464873853f0222005423384651f9625ec7a783f3152638345624061a97611741c98a250f2500f603084e102d2060487483ed21ce0e4c284801510be12247e5803d08c60efc426879b190e104c7a7418180c2294c25584e682d301845298a8480c3294c03084ad217e3eda0a0c393077d01862078cc2802b00548758061198607cc0dd8f4f1bee43b40a4901b01fa0e8a030c1bb1e9e07cc6fb90ed0292406c9ac80fd032200548758a530282135c125806101062e740b4406184ae43840dd8f4f03e637dc0c8801521d6050426b8a5304963b8486e826d0b9e43bc2de90ed0292406c0c08fcb01aa016484c87c900c243a412984368497005487581410b9e43bc26c85bd04ae43840dd8f4f03e637dc876814920364d6407e819103023f2c06a805921ca25bc9e182710495095e0dd8f4f03e637dc0c8801521d6294c0a084d909ae5054711801521d6173c87785bd03763d3c0f98df721da052480d935901fa06440c08fcb01aa0164872896f27863734125c2571e2e46dc84c806121d105060dd8f4f03e637dc0c8814083e7005487585d514a6371c00a840f21d506ee00a90eb0327104c6224181802a43ac52981b91e9e06040d385d521da37dc0a4830b203506060dc8f4f00b200548758b8121ce39ec0c0818f032a064c0c8909921de4394836807b0286406c0dd830721c2116c23d80db04e243a41c984a52796109a0a2c55b0251005600a81b9002a12fc5298e791cf63d3c0a281f320360c1c02693350d0a0c241858df70762092c1d28e7f08fe12cc38c90c1031e3d4c2f4946e861701349034309802a07cc80d9335009a0c1c7a7814514a60c240c88dff2392159c0d34309802a07cc80d8307266a1a147a7814521ce00dc25f8a531cf239ec8368df70762105487790f10316092c23f90c1031e064c84c90e500f62a4412482a59b9a54e2125d335009a0c1c41887ce83e7306c7a74145802a294c73c8e7b028a306c80d4145860e4cd4246848f2182064435e8df68033294ca804015803241b400a90e703e643b46fb81451e9e406c20692f4846b1ac487941f3802a439c00c906d0fee3d3c0a186bd2035050652981a68033064400a90e714a600640a092830036406c29890ed029202d63468f4e8033006471181f321e200fc00a90e7016a406c1ce8531098a43b402581491e9d08a614384b708b107ce00a90e7016a406c52983091e9e052456c40b58bfe00548738055024901b680a8f62803300548738a9d21c10056529801507da0fcc0398f4e802b3f2c23383af097e005400c80b5018e388c0369370816b32747a7805908ce036403c8e791cf6388c87280b5046205443d292ed10d623b42de88db071a0e149f4818103224e548368df71b9a050c125901b1b521d7205ace2321ca32747a7805908ce036403c8a5303e6219c4329451054a09ac140828710a602d486e90f303120614877882320da42643d990e883e723b42de8d1480db43940418085010e) (ReplayFast.packedGroup 6 0xfc00c8f4f002600545298c870f224ad498281371bde53040c582cf21324394877811f19b2028c0018bde80eb121c787406ba35e12b4878803f0046406c00c8f4f0066004c874807f002a294c0c8853900ea1164877826b094a01ac872818d012a02c487080db1b410256872812121dd01ae25690f1007e004c52983970e4a4ec420f85e917bd0106878804120da06440354041802a00647a790f107fe008c80d803301ba01943c892b5261212fc01f8a53211637bc0c5909921de12e404a88508033006405490ed032643ac00990e90046406c00a90e700820e4c1f7845d0a1a0efc425887b01b210648788b410aad0366011901b21ce004c874819321d6117405490ed0a1a0fbc06c8f991a71036605480231ca102a6529951a814b0c5c9f340a394a6020c08f801312fa107a03ac40115b1011601f8a530d761ac4870830d21e5004e0098a5300ea3f2c02284ab08f617542734045808a43aa04ac0cb21d63d3c06e805914a60254872818901463274a0a927921b9028e8788a9121d5025687890eb052608d2022c04521ce00540518791297602547a740a380264ad4175407580ea0256529951b002501d603c804521ce004c011901b002a294c7a780d500ea05cc84c84b3074a14ac298885121de41b413580b501ee062c8f98ed10f2e12a49df90f3138e43c203acf4f01aa0024011901b008a439c0208013121614ac22d90ef030e0252022c013028a05047e5401380ea3f2c0dc804521de01d47e5842f0026040c051404580ea3f2c5298e791cf6029423f8481008a06548604045804601d47e580a508fa14948738a53203602a484c80f908b611ec875809f0046406c876850d00820fbc00a8045009e3d3c85e94bb0f26211c93a83c5274e048a052c0751f96294c052802320360364873804100ea3f2c876801514a608c4070801f008a013c99e8f4f217a190c1fb820d04d6086c86e81b504261fcc98494bb00ca028e05190ea81c301d47e58a530141036603a81451f9502ae00d82c31c7e027a054c0751f96021c52980a921de12d42c3819b01a2263c9308027003600a408580a1013e083c6c9848104320ca41428758815302a403a8fcb085e0364875810321da008c80d80e108fa439c292850d15e902a603a8fcb085e0364875810321da16fc250802320360054070845b08fa439c020850d07de02a42688869109221e41e28a030ab102a606c90eb21da01d47e5842f0206038423e90e707de008c80d804108b64ca42df84a1029e005405580a901be43840c2824926d241b486e90bd036a0e2427a887c82073d3c06e801281b301d47e5842f14a639e473d84ab08f6036487781030b0a038405091251e9e004c00f80db08a643843418cbd04b217347df410380ea50dc7e540d98b0e50da03ac42f01b20604877819514a6083425a8f4f21da021c01183a500ea42642c394fb185205ac930801b0216088c595810e80eb0e9406a8023203605cc1bf810300ea439a06cc193003212cc0448023203639e4875800902e642640c7818520da06ec06c90ef131253ec2c38ed30b75036606c84a102b906ee1d284b323ee06ec4c7857b02d506ee1d284b323ee39fc043802700360434085853d0a0253ea0c2c18f0f6647648e78105291a393a0c0cf4f01aa004a051d0ed0046406c23d91b71cde535c20384110826439c8788f4f0a1a036c87080a3217a17d45fa4013a1da43a4011901b1e9e00cc00a801321d60ff42df80650f2e21ec0c281810aaa439a0c2c4b321d10606876801321d616fc7a783fd09420054011901b006601943cd886b09a2116c4d88e6f07a63d3c87690eb07fa008c80d8015006601943c892b5180241b40c8806b0301004e8768f4f14a612ac00984e70046406c019801514a639e473d845b08f611dc23a84791f96439c1fb806503761e4c0b992ed21323efc65e837321c243944bb81218eca43ca031c3f70073143455f40138b7a43b4011901b1e9e00cc00a80630f2e21ec0098edd21cd004e52984071445002600490e1050e3d3c009818500ae008c80d812101ee41b400a824b132223aa004c2870046406c09080f720da092c14381e904623d3c009818500ae008c80d812101f2426404180f720da002407a90eb01b200e400a8a530376321c22d8461261243a41cf93eb0b06070c87790dd094208a456890f321ca06341a04185802647340c281e99e9e008c80d812101ee41b400a824b11d50486011901b00720054009825700ea0a1c7a78c870f2649d4090850911d608c40dd845b03d20616118808914a6061478a8236850f0064009425784ae004c00a8023203600e487590ed21d2118414380191e9d0a1e1fe81ba84af43ac06c82571e9e0a1c8748ef10f424b04175c52b016a43ba143c1410025095e3fb8013a1d6005487384f31e9e004c1f78256802743ac873801509e63d3c011901b0026095e12b90ec802728d43d087b501b2143444680130ed5040e0438023203600e400a8c870376116c8db85830ae2040c84c425781b2008c80d8039002a105c295853121de41b405a80f70f724bb493a8a35012a0484873845b0a12012c6d141878f424b0405ac0232036005429880b4830b3d3c85e80151dce43820a2c47d14a620120a0c0232036005403a852b0a6243bc836818b211647cc3cb8c870fee3d3a03ac3ed14a6))) (q (ReplayFast.packedGroup 6 0x29445398a6914f6299c06c949901223f1c2ae851904520ee46cd430d94f6056c539867b1da9056e0ad8a6f14d229ec1868317834e299a186c15b05eb29bc53d86fb0cea36d493d832f066629ac53682bb1f1e210c53f820905d3178443f415b86122a045348a7b0df6056c53380d90cfa1cfc40b82e9252e29aa174ca69037e0bd20adc30915021dc45288a6914f61bec1958f9714ee056c53f866f0bc21cfc464881705d229ac0df923114da4d342af94ea85d329a453d86fb155622c453684ef0e7a179c53a415b86122a047cb8a7706561a145288a7b0e72515c0228a7529d629e427785a302b629ac33a82e882b729a40df815b14d90c265018a7a85eb15dc53642eb8c4618c4a25822885d333ac53442dd8c4a19ec37d855f09ee27d477e84cb075e3a8c53c42b586ba426a152c5e91f15095e372825685431cf49474287874a12cca2288f0850b1a7c480426b8d060ba212dc0f11e1d096658b8c7c84af1b7475d425585ba3c7a125c6791bc109266ed8adc848317a4329423d877a1962116c71728fe166c4978b17045a230a11bc11502f108d633c8c6e845b16cc25687c6845308a41168b9f171608545e18af114e2045415c8bb305761bfc4fc814f042a2f0c578811505722ecc37f8db525e60cbc0bf823d13fa2dca10ac215046a158c5788b8b046e2f5408e82350a7e08545ec8a7110222f5c76d8c351f2e2c0a11bc2350abe085211ac21524622e7c116cb8b15e229c408a82ad244a08a633a8bda84474e1c3a69252842b2f6c121867517c1084e01a8a571f51083e33c8576841b2d0499942038bca29920ffc6770f12218445294850772177412041e9973a3e3a0ccc329033106ee640867b1e82325a0dac9111c6a117458c41ad8dfe19e447441a78cfa4c0a0cac34901f103b670d814320b20fcc827407392f601cc9fe80ec832740f439690568323257c45088c1113e463c33a8691229206b450a906306861afa0c3c30505e906161a38a03129105b60b68b1283030cac1e64173822a2d8a0aec45b1bbd05166d88a688283166c3c641378f6e13e452c80650861048e92b8b98824316744c6410f856a05ea081c11d0cb103e615d8b1c81ef1a542f2870d0ce231c447a900f065e0ccc97382092596342a070cb8516da07645d440d9922a29ea05ad47d219d02ce3ae86e1063902c61e48c56815b0ca41348255013a087401640a9964250ca051c589185102563318eef167101d60a7832f140101a6336868b1e0901960269236808301046c080410cda19d454c8b991916152c3838e2911ae237c437889912921e2c2888515191e13b41d78e450b823252020c675015201a402089492861010633a80a900d2028c39c809500ea19ac633859d00820194491890516823922020c675015201a419980408153028c04a867500ea02a465b8c67120e019405681ff1a824ce456140ad844213ec1948d1b065e0102054c0a3012a19d405487071c52238441f8acf129218447578005057607547a48064815325248ee40a38cda19d46b98dd6812b19d433c8a892672310203ac6770cea354c6e74069955a4ce4681404196820102032cc751a424ce455b4063a7de13f2030c0db1d7a00d46df40458b3a4812020c9f72666238441f8366807301040118039166d01060118039054639740f18305218a499c10a836c807b16746ef40399682008e15181e30fea51f418290c480331b5c7b740158602080a009c6911825002655393ce8007002422d803921ce000c20390eb002643a42308fcb00a2298a004c01500323d3c00183ed0046406c019803921ce101c87580dd00ca1e6c435801321d2127c20590f1001243b426885bf21de0654022403980060fb4011901b00323d3c019801500721e4c03440398046406c00490ed0a1a005400c8f4f002643a41c9800300660fb403090eb082243c41e190bd14a6211c1df845b08c64a047e5400980060fb4011901b00323d3c019801321d201fc00a8a53081e105420490eb21e2439c06e94bb007a117401f839314761e442fa8841217a339c21c86bb0d62190c87090f31a4614ac25d80b321de43942d282a4800700647a78a530006439c00483f707e601048764009801243bc00190e700323d3c00a8a53007202d48f987972976010687584ad278d00e600190e70046406c00a90ed1ca200e2004c00321ce00647a7802320360054295853321da148403140038046406c00c8f4f00b2004c874807f002a294c001823f21e6129c02090eb01ba0024295853121de41b405a80f703161ee49608ee3265a0d04976826b04e6439486e90e106f60a84118824910da3f2a004c009008243ac00c8f4f002a43b41fe807521de16fc56040758012294c0d340098082004c011901b04b6399403a8fcb001205cc7108325213101d60118e6500d701446e8404194a612b42728a5300ea3f2c256801321d2000c11f90f3094e008c80d845b0906010483685390a6a43bc2c584e90b7a01ac8f1909880d703e40b9822c8083294c03a8fcb095a004c8748003047e43cc2538041185643ba020c0191e9e0354011901b006600540c5815d211642643dc81732985000e00c8f4f002643a4011901b14a643c402090eb095a46bc035906d00ea3f2c06a8003080243b429590ef094a062c05a815d0f72426494d80ac8007008c80d80f721e2) (q (ReplayFast.packedGroup 6 0x56c04492310ee21c5439781231d5a0b743118127028206445fb8ba317ea426c409880d114a06bc5bb867d12e106be756923117460ab45fa8bf70bbe258c4b0845b0ee21c5439786231f2e2fc43c183a303de18f41f684f503b60b2a0c8c141024e056c04492310ee21c5439781231d5a0b740c8805b1f2e1a141028ba917fe0ad46ec8549180a06bc114420581121a147cb805b02b648c43b887150e5e048c75682dd077608a433a81af26ce2e942778ba70a8a09e20d7c4d9008a06bc3ca4191a46235d40c8820507222eaa102cd7526ce056a0c8c15b26ce2ea20a0c12702b6022491887710e2a1cbc0918ead05ba22dc11481410a920eec5d482b517fe3e5c6ba936682831dc40ad808924621c5439781231d5a0b7437f8ba317ea426c33a91e4824f049c0ad808924621dc438a872f02463ab416e8623209a38040a088b7045215241758bf50b3a18045588b76828348c43b887150e5e0224091815b1d5a0b740938e01209a188c0c88545028235d432c414180b63e5c3428141008a13bc7958ba683233ab45fb8ba317ea426c4e5881282832ffc5d28601055a2de4676805b0d0a15140228bfc824f049c3b887150e5e102c31e4127811248c450e87710e2a1cbc0918ead116e0f9c95c815b05ba109431187010c160f0495c83af070e0e0c1e28d7521be038484d82ad102628344528bf514962dda091c7150e02094c094838b09ee02ec4a283d106e64dd41e1860b07fd02263b887150e5e056c91881410322153c11488b71aee048c0888129040a10642058e8f236e096c044933b15d5022608892f302fe02249ac8126824705040c88d770ee21c54397923106be0a4438a87710e5e05040c8815b0a9e08a445b8d770a8a1bfc311812302b6153c11e822886bf056c2a7822905ba08f62058e5083230504918823d03210a46265825ba6762e8211ec15b1aee132c5798833174106460c88140840b10441e141918dfe35dc77241418322056c918814115f22e9c5f38c05022a08120a0c15b246205045d6823c8283056c9188141047b0b745d18be317ea081633d933a8323096c284812902b604643b887150e5e188c9188d7703220814114419182b604643b888b7032208f45d4419199d6247c4908afb15fa0ef40c8425b8ee21c54397862302b648c45798ba117d25084409880d102a229443a825b116e2fac6bb85df1eca3b6c285878284b71424114843f145108162a484c904b6415a0ffc2910da23d32091c9f517ed017e50e9231170a1dc438a872f0c46056c20a81ff116e2e5c5ca85df0cea0d840948b8f05ba1e541af8b8d02462e4c2a28f3906ee34bc102805f029652043e141238ee222dc5cb87010b3a0e0c5588de30d22048c5b5435f82b612541af854509de2e4c5c888f709161f221b0c1ff0ee21c543978b95116e2e5c5d680bb17262e3426583611ca20ebc49c436181762e345ca86750bbe0e1457486230222238c2058e8f172235b41b08b99170e2b1c9448b6a83ff10543b887150e5e056c9188701045207fc12983c3070a2e54471867508123cd45c941ff845210543b887150e5e056c9188417080607fc5c782dd0a92064c11f905f143a1ad41c3903283ff08a47568e65171a2e4c263854f07aa07fa201c15b0806107c16e4403882e1dc438a872f02b612fc1d782290c462e5433a8403171e107e7568e6509c1100e2a485f9109e100a20bc22902b639445c782dd0a9241341dd8b94882b33d43b8871508321cba1e0c7951e5e406408383c087ab3ab41ea44098c1604a45e983ff87160fa427b8125004204049e08d891c620a1c371872b11950f56728946726ad0f161e983d900a227ca162d3c1263a0b1204fc09f0142016c5df43c384a604a41f593e109ee389a1e0c14702923ffa083d357020e469a1d8c5e90c1e46dc33043a38e222244304439f897622fa1cbc1b91b7209a21c8c0e105e50e2649c8c14870b1bec7c0437fa69a2eea0b4c16915be18bc60a41af837203a4a8081ae824f049c0a3852e86e7109497a8e5086bb0eec86843438e7e253c40b8d9c8683046432c431d9846280c61243178f5a037c06b8f2c861b1c4c9cf42f58cda3e4a16bc6ff05ae15dc39f829703aa20a461b826085d7153c2a48bf285bb222c08b811915d107fe7c6908d0286064a0c8c6010321056e53d815b03fe28cc53a8a730cf629a4a75865883ff0bac29f815b14e629a453d830905ba29f438981ff0c461cbc3b882f5062e29ba0ffca7b02b629cc18482dd14fa19ec37d88cf061a1d5c3a6859b0b2e33ec70c81ff04510c3653d815b14e619ec37d83090e7e0c3406c81d5063a0c4453f83911a8629bc3548a6c863b4dac184430d94f6056c539867b0dae29a2184c30915010bae53d82eb0c62189418e822885d729ec0ad8a730df60bac088830d1cca206453c430d94f6056c539867b14ea28cc54542eb861a0bac53d815b14e619ec53486fb1c1a2a049c387150abe1d34728872f075e188c9204325a70e1d34678431d87c629f2186ca7b02b629cc33d8a6914ea28cc32c42eb82520c34540815b14e629ec17585690aba14641148abd09c20ee49dd42eb861a2a0453d812902b629cc16e8a7d063a094c53482eb14f23a2417a8cfb04520ee419242f58ee20bd2192d2d50f990bae389867b0df64e8417582290772490218ec12911c6) (ReplayFast.packedGroup 6 0x14402b804717a6157c88d853f1abe0afc376871d09ee1c0c0ab8d2f1bbe2bfc7208e1d0a0a0a5c77289090d8501960048bd3001e0aec15e80470abe446c29f8d5f003e0aac02d84f700ca148c088812d1bbe38742828ee5244a06ea032c4e105761d5c2cb80eb035234bc6cc8ce9070e190465c404780b613dc54a87571f4e3944653822e80130afc15e8047005a00241ce8b1680131bb402d80090bce0af415d800f00ca34bc6cc81e71dbd019602382bd057e00b43ab8125074d011e376805b0012179c023931f10b2266c15e82bb001e03b40328641215a0dec1c3808281db1d5c0f3894080cb15744cd80c9018a0aec27b885f0b762a0c17682df0816020a023c2bf024a3992004c05b0e96011c58b8773073a0022023c74b00b6011c9e78a8f071a4c7a023c74d0e960aec376800f00b61c0c0d48cbd08ae34bc6cc8ce8801f003c0324011810e3da2007c00f0d060154029804d17a6004405d859f1c2e126c22180f28023003c008805500a61a0c378804d01da016c134871d008e4bac2af874d19e21cbc16f8c3f236e0ec425c91b90cc1011e00780530d06013402d826917a613dc023855d07c60f847ac863b1865011e00882bb001e015402986f1009a03b46ef8bd3008e007c02d81c9236e138434182690e721c0c33081370eba145c87d83f0826f13843a6818681db1a0c02d826917a61c0c2cb9491026e0ecc42f92eb01e6377c0c3400f80220afc15e82bb0de21a0c38e805b09ee1c0c7328065051203b42cb87691d162964a4883b3259a4e440078ddf04d203cc0c3c6830e721dd470e8243070219048a740ed8022019437884f705123994341805b236e198434380ed00ae0f3c028823f1bbe09a41118ec31c3a0a5c88d900681db1a0c00886f109ee019414491b70cc21a1c7328e5118c2157c88d8ddf01d903ae0e4939317b501c64bd80eb00e103b67618e1d048638d2032c011057a0afc02d868300ca250401686f101d905ae1e38c6081db3c841d283e480cb004415e81e68043006c966816a802300440328de88023019439c892f0be200847288ecf00ca008472884f70d061c7402d8703128203b400883cf152d03b60108e3106b6061a010c739125e17bc2f88e310d061c7402d84f70e0603b4010801b027a4a1c6568a5b08d903b62ae885900ca399439c892f0bde17c4718868309ee061c0f394b100ae0a240768245137d03b6173863f0be21a0c02d87590cba13840ad82290d5a14c4076418790b2019471886830e3a016c27b870312822a5c1448ddf182a08545f78629182101b66ef8e1d09c20e1c8a740658e7224bc2f88e310d061c7402d84f70e06061c0c880650ab6145c0d4838106e201b465682f080cb019438e8739030e1a0c02d84f70e0601b44a08a9717a606a2032c71d0e7224bc0c3885900ca0d440cd419180b613dc3818190833717bc71886830e72016c27b870300da250454b81bd00aa011c31f8e2f0429019642c81870e3a1ce449785f10bde0194718868300b613dc381819b027e06f403692f50c7e250454b8055128a3a3c7178ddf0393351c0ad8c7f19f210145a441bd8d061ce402d84f70e0601b44a0819107c250420cdc71d00b606f20c3c739125e17c471886830e3a016c09e8127030e0a940de871d04b1061e718855f0e0613dc39c892f0a2e061c09e85f10d061c7402d819b037b0bdc9508cac83371ce41b7828e80cb1a0c39c805b09ee1c0c9fb8e3f044203fc0328a3716ad064634190fd0e72094c51b8bb10249058e58b81a8813f00441f1809f0e02061a04fc12708160044010801b1f0a4d44281802907c6009c23681a926020c12008c71d0a0604f467781c903b6108420d9287024e0ebc0de81ef1f0a161c2db85810ac2159429f819b004e00444bc819102c608042ff4011827a0afc00d80270e3a03041a782f7045607f4141809f092e081ca3c866b0d023b540088c5083233e142c385b70b0215942b0853f033604f415f80270e3a25e40b1820114b5058e7c281670036058c93784970cd63b541a3947d1ce606420b1c021004e016c342809b02c624720f7c71d0a0604f467781db0ac2049c7c2819b269d076e1f181db069e009c10083770bfd076e0938f850e3a140c09e8cef07c60b5417f88f7057e009c17b8d2f040107260938f850e3a140c09e8cef033639942ae8e6f1e61049e281813d057e0084013871d03b607241f183e1081a102c0938277260207bc09483cb060e4a1c25e8ddf069e0bdc9b7820728fa51e486d90d91ade2b920f7c1db0816049c98083e3030f04f415f80270e3a061ca73412783b604f438e840d07c2140c1f18cef01fe04a4381851b035200a409393c9027a1c7428181ee824f049c0a941ef857e1ba490b825703de0bdc69787be83df1ba40cf836f0caa216a0e4c1c903b74a1c281802900360084013871d23ea34dca3388ef0e06167c1cc8c9f1e8a12e40ed873d0e861d1c37188cb288a4f9c3ac87a883b7006c8fa8703027a1c742cf8c9f03b6140c15f861905ee0ddc182822d0351076e28182bf0bfe054c30c41af8d0a09a43ac809b1dc1020e01f8087010a020c13f89d5229506466468d05041e310a0a0cd09063d049e1bb91f91195048e51f92968113153c740405f80be48c40938aeb055a2bec04487710e2a1cbc0918ead02b60b7433a9224824f))))) (q (q (q (ReplayFast.packedGroup 6 0x265a05bc6ff016e217443092fd119e20044f080eb141e19ec52240eb815e19b452640b78dfe28f403f807900fa389450780b71b96293205bc07b00fa02bc4f08d950cea2912058c07900fa2464522409f926e3e5c49240838c5e3cca040c71f007101be7048df50d6a3852031c6ff1dc9014e1bf8b9280170194468800b2412002c043855b00ca0f244688bd31cca2c5c003805b09ee1c0c39c80630e3217a471880530589018e00580091cfd002e03286851cca156c00480070016020404d80630b6616d4068806f0f7a0cf437283c280df001c004806511a2399400580630b6a0d5c2ad805b17a60f2404084db0d5e091c04d8b17090e02349978303281a44f47b383fd2275018e58b855b1cca002427b830b034a018a005c007010601943428bd3162e156c004805b09ee166c38184970b9216a4005913300de0232041c73d1f45002e2cd80650d0a125c4688bd31cca2c5c2ad8009000e13dc2d488b32266478c3a0806f1f8a01941e486850012001c27b87030162002c1ac932f050a1c640e2813680df1a141208fc50cce087c05840659bd200243bf816280c70fd429e4053838a17c4135404b80b6179c004878c801f0c048a7400987c6003c1d7804b0012280c1c4400980c6002470780528013012c2ae80bb000e357c00480651cde14145a08f2680db4e941344065801e012c00480bb079e0f1c09280ff0e16377c2824009801e018c1e780090aba001c27b87031cca166c3b988b3024a174429b93c080c701940258a0300c501960328e65001e0f3c09280ff0f920404003804b223602ec0368e3f29ee377c64d8d3515c62d9c5238d1080db02346c58c151a6a03dc6b0406580a6280c029804b00c7003c1d7838880a7012c05d800700a6326c7618ae319c20ab4912811516cd014e029806500c6337456d8cd71afe0ab43159001022a2d82031ccdd00c501966ae8cbf15920b6408a8b4a80c719dc932855102d21ec2029ca691726018c3938c828097003c2ae800700be011e38a840b05f61cd2007cc6111c62c5c0d4800f01760f8c6308b170aba017c14f863b259210b2007c05b10be1d5c05d8c61060e09a2005c02d263a526a004c55d000e1cf439c80bb0e761d1442f92f700de0d6402f83e3081a1cc2003c4f70e3a0024003800b0aba003c37488e30a3d003e0038703001e002400580470e3a13dc55d404790be31843a2892f07c61742005c70309ee1c740078009000e002c023804b05ce18fca588134809734fc261400b800e011c004800f0e3a016c27b804b00162f4c02b8053259a0124939804f1ca20a243ab853f03520654270864101d632e429882f706ea3e42005c4f70e06002c38e8e05000d012e27b871d001e002c0048703010624ba005c73b000e003c1f383e92412232ca58815319560bba003c0070016157427b804b0a3a2a54096404b800e002c05d8009001e1c7402d84f70e061d5c3a28597125e019439183e3075217ca005c55d01760024007871d00b613dc381939102d6318463b87570e8a0f3c04f8941105603b2003c0470012003c27b870300163994079800720ee148c52c87450e3a0eb46ef84e1048638741fd9176800f012c023800909ee1c0c9fe80071c561862003c04b01e602dc9fe8603008e016c004800b2236399438e84f70e060f9c003859f0d0a0a244a0806d02a617fc882406d80b61a144a0871d1c560dbc64c9104800f377c1eb805109c2090c70e806d2206435c89b80071fe902de0058de8814b1c7409e8f85014a0bda025c0470c7e002c7328009001e1c7402d84f70e06049c2cf86851966012c49785e70be6073c0e6826103520e041be80b68097002c02382e70095049e005804705ce012c09340719bbe3872025c05b09ee1d0c3a281350a46012c038412780160024007871d00b613dc381892f1e02148c3ab84c101d9020e260819080171c740078009008e002c33587430d0a2d1c3ab870309824b54124911b1bbe387477280828017011c004800f0e3a016c27b8703027e002c00e801f009a2d5c48e815f25ae17cc30c941705ee240c182400b8012003c38e84f70e06049c49781870016064692186190be5002e0c38009024e24bc09f805b00e2002c38e941705ee0644004892f001e17cc1f484f70e0647b402d8941005a03fc58b8047033e066c5ed81af1bbe3b7c3858d511a7a4bc20d7c4f70b3e2514248852b1611067e27086451a3a06ba0cdcb17008e016c38183f10a2e1d741b78774832304fc38e800905ee049c4979417030e016c38185ed0b96145c1bc875c830f0024093871d0e061302093c05b00e2011c715400b80b6250400484f70a322a0c1ce85a109724f841eb81270e761b8c465800b04c20a2c88e819f09a9049e27b8703024e17aa09fc13f02af0154096406580ca08ba09fcb17027e04f402d8125009a4fa41344137839e2d5a079c641008f03cc9c3855f09ee2a54023812d824e0492079c0470abe0024007871d00b613dc38187570e9a1d142cf872f125e0e848f680ed8be6130c032c01d1d4d011e2af8009001e1c749758e510e9a1d14397892f0c161742004c00f05760af4004804700b613dc342809d0512014c48e4047808e157400782bb057a002402d84f700ca012402592f512f624743ab8522810736146ad8d4b18a6360a032c05b001e0aec15e800900ca) (ReplayFast.packedGroup 6 0x83e1c18ea483231a4438688c911ea0cc471a8855115a23040c686070d7e09ec0c84207a8524ee20dac5e10369081637f927a80f7168c03d420189de08e206bc0d704760a6a0fed09f141202220f7cd0d1731076e1608958839b0cc433c8c408393151c56640258b3a009426c8fa482e705cc5c940b583c602d20decc4f113506ee654909f166106ae19487d1137621440d58fa106aa0c7a0d7cf09130906b691286d50fd5067e3458d6883371c0c0e2938f243e1482025c04b1c05065602591b48323012ca29418780961dea0bec04b0f4d005e025801682ef012c2d5416b8096496a0b4cbd3025904fea508c14827b19f436b413799e2157c02f82fa826b359c5ad811d0a1d042e5f283bd17e103ce6bd93a11af103b69a38b7881d704647d740b78cf24df204fcbaf17362c046758bfa812b1a2c5b4407f941a134c334407d8dfa1cfa03dcd9304420cbc1b5861e80f3321458f80911839012e0258a0312d101de094870328dd012e04f807700fa24340258115133d012e03b807b00f205f404f807d133e1f6c04f804b00fa06b44c0407d827a012c4a940779252027c49986ff009603cc492404b816e01dc4ba809f00f601fc025807d13d6289c04a8bf301d61f5c3e9881b243a15f42bf915d0b421b3436a87150abe001c29e89c1025e0b6a075cc2700950256513807b00fe01e44d988870fba374c5c9407d80ee259403e89750ede012c380807b00fe0254075805b079a166c8cf8a1a81d701ec03c87fd02d5025607588870fba016c341897501da01ec03c8045012a374c4d140eb80f601fc4d9805b012b1a0c4ba876f0e0203b41e680450b3627fa03ec9750ede01dc03d807f00fa025445c888501d6042c33686c8821701dc03f807d1dd228aa04ac9750ede01dc03f807d012a193c075c07b00fe28bc4d9857d143e1684003898a812b01fc03e921d0c9e24ac520404b816e01fc03e89430096220c45780950c9e252a04ac0b71286012c44280eb0129012e4ba876f00ee24fc076807b00fe26cc49d859b009502564968683016e250c04f893300ee25d4076882711fe04dc8fd832904421a1c022809481d701dc49f810b110a03aa085c07b00fe26cc003893a81d7027c4998827107a04dc9168f8e816f01dc04f807b00fe03ac499893f1c6e04fc443892d107e20a409b82bb016e252c9168d92816f01dc05b893e81d701ec03f8c270fa6487471b87dd00ee057c51540b780fe0aa203bc9750e02027c03b80b7026a03ac2cc80af089213fc6a68fd51c7614ec745810b0b42009c00d89e70a021bf44b689ed0d221c3433a885481d704d404f80eb13ca396c33b886102d105ae37d8efe826b01ec03e80eb026a309c3e992fd06261f6443087dd016e01fc03c8e2502be281c05789d682bf1bec83e413581d602dc03f8079026a02bc49b89470df619ec6cf8e24826b24c409b88210d2d03ae4ba809f0fc6259a05bc0b700fe01f409a894b01d604da09ac07b00fe01f409a8c270fb21f4c45792fd0c9e0c4c4ed4135813e01ec03e89c913de19b409a4137813e01ec03e8931062624ca05bc97501da0ca40af80b7026e28e42ca8471240904de03f807d0c9e22ec3ee8c27124102de0b5866d016e04dc49b416b9296282c61388d31cb504de03f807d184e1f643ee88af026d057e04f807f00fa057c4f7866d0c9e22bc0b4c3dd133d057e27f816902be16844ba859901da0ca4342920500fe01f40bb860d0c9d057e4ba859901da0ca4342920524da162c0b5816902be05de4a58a39184e1f4c3ee87db231e227441e8767138617120b4c07d0d8a1b2c43f894b184e1f740b4416b80fe05ac3b1878f129648bc613416b8b32162c936897501da0ca4342920502be252c51c8c270fba22740b589fb0112246a0b5c009143e1bf40b4c73f0cea29020afc44512ea166407683290d0a481403f807d0cda193c8af8893065e34940af8e9911cd057e04e86850b3215ac96683d1176e126209fc33700f601fc71b8bcf27fd04f69bd807900fa1fec12541378ca21b1c39f41359b2a267a07bc241027103ce03c807d049619e43ff40eda6a2249a04fc09f12ea02c62b1805e813f027c058897500be03cc07b80ed0abe243a076c0f701da01fc03d8e3700be01ec44387dd046e157c49d41278aca017a07bc05f0a7e38cc07b8a69022e24a207bc07f00f626cc4408871136a056a079c05f00f226a4489855f1426046407989d3037e26f432b893e81e7390c40040b1813e28f4513805f0a7e157c5c98bf3122e0464719409f8162056c04f81bf00be14fc03d807901e611c4150859901ee1594093811702ee1f5c90c887128ba144436a82c913420edc4d1412780fe01e44948935126e046426383b70a2a21cc23740f780f601e45c989c10ff2250a079c09f037e017c2af8079134a26e432b893a813f017c04f80f301ee157c4e840f7933a01ec03c8e7d126103ce33c867712fe3e5c4e6409f80be01ec03c80f3013e2e4c494856514d2268408b80891d3a05f204fc07b00f201f44008825104e21843ed8dd31286396c6ca8679013d03ce02f80f30abe2fca079c05f01da200441288611cb6157c40092fd00f601f44ff8d9512563e5c33c899281db017c2af89a481d73a5c41240b780fe01e403e8e251c72193a058c9af0dfe02dc4cb80eb0e7e200c05840eb8cf2)) (q (ReplayFast.packedGroup 6 0x49ec14d40978d761ad404b8ef70c1e3be204bc1330f264bb40a88deb0c1e37b2042c0231d7e36b46ee8eb716a604ca036c055004600d403682011d8d01b601180351caa013473a81b31b5a00948f0870100aa180c32083ed0d321e4494e81f50c1e533201ac055004a00d4030cdbd0d761ad46e2860f1b9100d602a804d004a00d474286bb0d6a3a343078e90806b01543808061006a180c01294cb0fce4a749768791286a0fb488b86411e2203140998aa11ded01860128e630d761ad4735860f1cd90156026802500461c0431d94791b8a3b1c7888e8d23c209bc35a8f23043e0fb402a911f1e0e018473582130d320b3c3cc942b0f0a0d8c14d823101c101860f1824f046237ac47e938910d9015638094790c763c440118ec70d6a3c8c35c91e10ea61d543a487030ea23aac02a81b700c207540368c151822261c4548817010a0b3c6f28033117a22aa042c7011736008c763942b06c6363c405406d8e0218eca3c8eab00aa1a7c32188cd05a2466c6d88b9480c3015401187550e021d4473582611f6216b2026c02500461d54380875103da013431d94791eea3b1c788805500c239ac130947d16fe2df435a83b480c3008c3aa8751038205aa02ac23103c6008c7638e6b04663aaa026c055009a009430a861d1e221ad479140558046013430a8ec6809b008c02680251d7e1ac430e8ec8809b009435986bb0c3a3c4a012c02507c60132012c23f00490136a54802580aa103c2568055004a104478c4025809a021402a83ed004a01b40118411080e3b1c735814501b6019c3c88793253a4bb4a658e8d01663aac03086431982025c79186491e0d02ce0788724812f008c2088ec724c652e422d80971bd5013602a83ed00da101c0a28085082239ac0118ec701b6019c3cc87850f264bb4a62860300b200943a986dd0dc21d543a4875101920f7c48288ab018a039c02680bd01663c1c746839304de084c0d98187059e03d4a15802d06c634240e9829b028608c48ef40c59cd6008c76387550e021d441348deb28fa3c6c22d8096817b008c76380db01663a341378213059e50ac1b1829b01ae08c473b8dea81671ddc9f140858e02371431d83e300ab1c0404286411b8a015478c4025804a103c01280858e021c0c2ea856e804b0094042870118f502166e28f1907c601563a987550e921d44114822f047a015448288aa804b02142ea802500da32246e28e6b00463b1c78c91af045e03141cf869f1d56190c0304085804a01b404284e119420fb42588c890189021603680230eaa1d44042826901ce31a40a18dc7004a1a7c0368701018d021622d8749004a01b43a987550db61c043a884ad010a02cc45f80bd018f0fb431d80c5804637147638e6b1dd63c7479180db006a09c40c684a9032902f6012806d00461c04274863901a6039c6e28ec71cd63bac78e8deb1e46016401a8271031a08ec7a340858ea202141138ea10dba12b43a8808512aa31a422d806d00460fb46448dc51d8e39ac6f58eb3012d021601287010d3e18ec7758f230eca3c72012c06d00461d4c36e86e10eaa1c0438187510dbe12bc07e8085010e02f406280c7238209349fb866712f200946ef820a81fb12bc036802301fa05146448ef71b8a3b1c73580db01e230ac2e784e707da116c033879325da211c04b8deb18d23c1c1c983bf081e1d4c3aa87490ea23c64286839b115505161158db70086369207ec70101fa107431c40fd80da008c6e28ec71cd6036c01a8c2b0f56173c1f68ca100ce116c24387931bd64bb404b406d80da03f20a1c6dd0ea23e1c33040fd81fa52ac0a140fd82860fb40ea80230ea61d543a487010e061d44208840f298a37147638f19006e05dc45594350f224ad477680fd01fe38b472581471b22051454041778286104420794e882d71d640f1414384722d4411480230eaa1d44256823f1b8a3b1c02c822f01b608b40f18d3f04620fac301852b0a623c74716818b02861874746816b094a3c1ca6b8c1904c905ae13781770f4605aa0a1c18b00463b1c06d80590ea61b7436c87550e921d44791862104e612a4950817d115647cc0a1908a847f1c04121423d8e06101c6e8406d80ae008c3aa87030ea2078c69f81e707b6121c036423983aa1c0411c8c7b1db107de13781f7286908e60118eb10e021c0c75486b716822fec3348b00845f10041fb8ef6845b3bd41fc8f18845700dc01a8e5e83cb1c045f7402383ca1b64370822b00464dcc1bd81e48047008c30a81e5070e008c3808b3f1db108ae01183e30e0219041218f5e84031c0459f41e580460f8c380864104860c1476c40238e0218ec01140838e06319c0418a8680471c04a3c8023070e3b62011c70128f250ac9db820100461b7436c86e10ea2517c11581e51b764e0c9f8422b8e021a7c21a8f228403280c10094a90e064ccc46b8d7100825202100c70128f21b74100875112a200341158c190d223c8a115c6dd0ea208044aa84bb0cc108065a0869f1e461a445a0869f1e46280c3458d8681931d4c36e86e10eaa1c043818751010a021c06380c9007e3f5c9fb86671d563c1c3518fef1e4619245248a4f14422e644ee8a3114861c241578200844751f46f8421f9e22371410f822881c31c040f1870306023964a3e80e101b2280c5fa8cbb1729087e1ca83f31ded085610d89511b81) (q (ReplayFast.packedGroup 6 0x20c042807518b50216041867500aa0184114804900ba00d438b944b18c603b4311836d106e228491a85fb1b3a2e42041c05500c2017411480490b7a020c980404b80ce0154114804900ba4e8497783370095020e31180f31f3e311a03ac067022a0184610867d03b207ea033c06100ba2c2c02a822900924e845ae8035167a2c6c348888f16b5018602e8af7006a012402a8229274215b40308c7319221c34348846927460cbc19b8c6518b60ca438b86a704aa03e2030c03500920154114876f0b7a01d407980611a4e081c33b8d070082355a030c075022a1bfc03392ef0572333c0308d0680eb19d4001804900ea04543b78bf10cb23fa40858121177101d6024859b022a01d404182b91771020e01a8bc880eb000c37f8055045201249d0876f006a0ca402083cd00ea34a468c8d2b0c4a1a440da407580920ca408a86ff00aa08a49d092ef12564894030918f11260aac6688eb919a5017601a8a9b16be34b4649811525de0ae466a8d0b1afa017433a80619b6a01d44fc405d9afa01746498b5f00aa08a462480bb156635aa02ecc93006a34b45af81150572342c9778cd5153635649da8677107e36d44fc9083065e1fa46244055809200d402e8061001601740418d7d00aa00d46968b91022a2ad4624408380aa2e4408a87070aa6280c0338eaf19fa48049118171280a500c46b88df05620acc0ae87d50f8a052c3f08189010605d2030c05500ba00d40ce806118e6324c38385532446235c46f8e8322b21f543e281790296060c07d808384c60582030c05d180601540ce80350e0e154c98c8e29280a3abc15588d711ba23840ea883f1bbe018431985f70ec22f1c6808c3d1e921a14194836d1ad2067c14b888880c3154c02a8b410e42359a02ac05d16362d7c2a9806100aa47745a74061809201745af87070aa6488c46b92351636399458b8bd3022204b484d8b2480bb2bdc02480610b361dbc041805d026d020e0248e6500c304a45c8811500c201243b783ed17e22ffc2a483bb06ba05648268c63177201041e940618ac6012202ec16925d5012e2348c90809300d45e4804b009231949ef8061106d012e0248af70096341c1998a4715a9012e37f86750d422ee2024cbfd15ee012401a8b9117920ab4387833725de4754347895708d20d943c3811b022620e441a85a700ba06cc40d918f1c9a47ec02586932a2501260248ba480df0ca442183210556053c08782c680932bdc0018035057601245c886ff00de27a46188083065e0d4c1aa80851a5638fc7d58c291a4e006c01483311e8a23e48a48d28810b1bfc01a866d0d1623d43678a0d000e2f1a041c2bb006a3e3c4218d2b04120ba4693406f972201245bc86ff057601bc5ff86751256057c6da88930fba0cbc4fe8843029e082411b843b15ad01be00194e306520aec01a8f8f1c7e0884341832f06a60d541b58dab08d230a40af801b00523d146bd4049806a012463980b70df6323a024c0490cf21bfc44d88372106019a036c53f0359019e01a8d26809300d40d38bc88083000c0904035806a300c0248b4100ce0aec1a4928b064e00148f1871d1cae0bdc422800700824352033c067006a300c024820d11ae2d047a083310cf2341c6238007055e04d2033c0351806083446b80618662323a01ac15b00920be454680611722017c29f822917e200d407588950111018642c804880ab045408c8b4e809301340248c02809b280c5ff404980be158c093822900be14fc2af804917262d646668bf3055a33b41dd8d788093017c2af804917222bdc093822900be14fc04481fd112a03ac662404980be157c09382290a7e29a452e8acb15460ab467683bb15a900d60478bfc806717c401382250582076c084925c8047280c5e58b411a65000e001804d0832013400184130066008c380803507c6013201ad4791e463b1c35a8f108067000c3a887550066078c02481e70386022a019c04d006a000c01187530eaa1c043a880330852108c0dc8269093651f46ea81e4806700cc48280350006008c3aa87010ea2399ca3e81b904d100ce001935d0ea2008c3aa803304d200d43808222806b000c07480230ea61d543a88035009a2d041cb81b92a023c6c24d842b08523c62026ccf5000500d601a80030a7e01542ed804d0635015629f800326ca008c3aa8751010652cc134826109760a34417404d8a7e000c20985da806b1a1c2d08b4111f500ce0dc8002804b0fbc1144003809a0094011870100aa180c03680031b5a3a5473a91e11fca4a743c8803307da445c3208ec68067008c381869900ce39540178033250e04ac6fa40038e0201b402a8603009a009401187550ea200d40f1928704621d6400e81b100c247840018e8504de5324987929d10121e4414d8363010a0fb488b86411e21000e01191e10ea21d540f187590362007411892870c061d4c3a487030d76025c00183630166019c019812b1156183c03740b38f221e6494e878529920a6c1368e708007025c380875100461d540f18759036200749438603010a1e4494e94c9060a000a04bc70107da19046a240858e06019c019812b1bf1018602a802500c101b63a8806d049e1d4c01281c303ce015c24d802f03c608c402a804d004635dc042831700c21d443a9849b0c061c0c37b80971d0a3bcc137843f07da019c0fb87990f0a) (ReplayFast.packedGroup 6 0xfcc114426987f208a2132c5490451098e266822884b70ff41144259880208a20b7c57102dd00d62c6803484a7163c01a424f8b2200d2126c5930069092e2208034848f112401a4245889a00d20b2c165006909062278034847f112c01a423d888a00d211cc5b1006908de2db8034846b16e401a416782ce00d2119c597006908be2ca8034845b13fc01a4141864e0502033c68100cd08ae093935e842b1a0c10a40a98ce602a2113cfd50b75089633a8a8a83c31c540f042238df6278a10fc3291ead080e2f2870d040610cc27788b512b646fc35240bb9726012405d821b8cea0842024c5a1009102ee5c980bb0452133488d83350a9e0c2210bc331042102be195868304422abc3dd80af08a23b7a070c64d1d6a3a7a03dc71909ee1a042f4807b01c104b6318822880ab01540b541238246060a07fc3b9045102ae0ae933b0639021e9408d42805b0ca40198087013a11f4016812d01fe02aa109c4c7045107266da8bc6822736d40e440238046044a108c023182102160118084809b008c02640b5804602d20b9c02302e501e60118078813f008c04f409580460252106c0230bad082e0118c14840f008ca3e42018046228a0fec02325c907de01184dc83eb008c76141ef8046379a0f6c02306d107a6011843483cb008ca2c41dd80464bfa0edc02319e5074e0118d3083a3008c6aa41cf804630ea0e6c023190907260118d1e838b008c58041bb80462d320dcc02316c506c60118b0c833f008c635419d8046317a0cac023196906360118cca8317008c6054189804625ca0c3c0231899060e0118cda8303008c67f417d804630ba0bbc0231a0905d601189de82e3008c5a1416b80462cd20b4c023178105860118bee82bb008c60e415980462e0a0a8c023163d05160118b9a8287008c5e8413f80462eba09cc023165104d60118bfa8267008c6b241318046305a087c023142103ae011868b18a9022e39e82bb0115033e2ce80ea8093168c02440c58b3a033a057c329053e50446848165064101d634185e90436254434e8294807b1ce404587bb02720eac194813904420312011cddf004638a44078a19004638a40118a0311c220fc0578bcb00ea280c6ba85d3007a2ea2011c023140615342a18131045102be46a918f140625ac03a80231b8635d4057810f19ca00d203ac07514062ef4157802316762bea024c79d0069008e011820d11ae280c37c8b95180a2bec0248133177a00146e1889a8267083446b92351406502c9a6909d17e90126501820d11c22f2c02486a9177901265018bcb00461c7c01c803d841a235c50186f91b6601247d68c0e804704cc0118a030e3e04d401e8ddf017a02ec0948301020e37ea099ca03007a2e545d48f1b017604ca09aca03180904ce5fa8cbb02b5008e5018023175104c605d8bf481e7537401a40978e72025c079412d8b3e4fec283412ba02a3c2a090c58b0069047e8888034823712847ae41139a0a3fa4646410f9672088434186651d823d82085c32925a6084205ec6850b3a02f2084c7e30069041e16e94ea80e71a1403940fd8eae3ca2001c003271d03ee001810681f3000c0c040f580060a1a079c0031e8903b600184c281d7000c6f140e9800626aa073c003234d038600188f281af000c4c640d380060dc2067c003087903260018618818f000c9ea40c58006178a05ec003124502ce00181ce812f000c762408d80060712045c0030de9022610b8b2d02322c42042d33b175d020e34194e31f1e08840f4811f1cc102069d38bf480f7383c00540698b3200d201ec03d00d2008c658406980d200f40404069807a1c7c0348229004601ec65489830c26002c66b407b80461c1c4e28b27011a1a0c38f822100ca13dc005859f195e02bc27d927319ae00d498e807a80d300f41148cb700d2317401e8229196e01a463a8229196e4562034c069256e331c8ac8bc680d338a44708aa51a2e2ada01ec22900ea00f40348a03196e1c1c0418a891949020e5018cb71c52235c76a80eb039901a611480690aa6056a034c06900ea38a446b8b0f246a280c37c889b0006166c335843d1a264932034c229140600f403480351a92020c11a8c4a810738a446f88990b8501a65018075045216bc6a48e2911be22640348fb3154a022466b40699bbe04442d78a031a9238a446b899b007a01d403481311a262d043e5406980ea280c2d78d49246a01a446a8e2880d301a43558d1280d306ec0ad4067819e074201ecddf140600f403a82291a9238a403388d7246a39a2033c4eb006a280c71488d70faa1c1c033859f09f218d4266921100d216842c68e3b029e2d9411b8ae080cf280c4a480851c52235c91a886f00ce077401a8b41010502165018cd716c23fc45f940838e0e072427f84cd242201a42d08e3b03dd00f601e8b4100ea020c04282d9022a056a042c03d1571020e5a08a03164e2d94156933311ae23548c78ddf00062084383877306561be4342804118da2cc401a90951b1a0cfc18786470ae500f60018773065600f41e6407594062e52033cc8b2136331a030c62d045101762a7822880ab0ccc16b404d8d0e1a4409f4035806a056a025c3bb0451012637c88d711aa238444d918f107e0d9c24e4035809a00d40258d2700ce00d40258c73022a018461880550452012402e93a11a520764179404b8096)))) (q (q (ReplayFast.packedGroup 6 0x19454f8b390cb6004433f80ef0cfe0ca410a82a68023088442182c105862ce454f84b706520c8434182b7005a01c40b2807b013a004203dc0a1003e2952038c22110860b0c59c8a9f096e0ca41908683015251c48dc824718f100b6110884305860ca4190807f153d00861108683056e0ca403886f10586199c03d8321004200b403fc0bf013251c4120931c80431bc4160832905c619fc10a82a7017e00840f3407b844201c43788a610f761a0c33393ad105a02a401693b70cfd00b6341802d010d01c61108683065206646c9832301823b5c1498c790cfe1994016c4470059019600180710262043c1948145008e0192038c21700e2071203cc185244901c608788f90262084437d88cf115e17840a282bb065203843678a0d026901965e3818d0cda0812023c6fd11ce224c44d88f9106e0514023811d267648940ca800b00fe04c202ec73d003209e43b980bd00b6000c094805d29ca253410c81a30342137c1e981f704861904827405d8e7a0064001812901f209e405e830107c60f4c0fb9038808f04e410281708033056400c81450cf207ec0ec82108033000c0c2400f83a204740dd400b8da60aac36780e08013082431340078b42094a001c0070012090c003800306020064003800f00120c240058211008e0ebc0328ead03160c44653805d026238c42bc40658016011c02b8007001e0024270807107ae453c1f38638808f006400380090612003c00584f7128a39446cb80468033001c0a2800b03aa084400c80790dad006600c800b11c641da00cc00700060c040038003042200241d7800f028a002c18481d50bfa22543e185190a7e52c46618019025e122c296814b023e170c0b9401980ca07e2007c00b11c63992005c00b0012001c00c805b001e39943b9808d26ba34ea007c007028a003c108800900060c24032c67504c605cc99d81828033001c00480030c8202d2005c0070032002c0d440198006001c18180190422003c004831102621ce403d8065162e2f4c13681250c72072c08080e680f7001c00782110012000c732806584c6024200cc3af02c5003e00c800f0012001c399800b00710066032800f00f61a142428b17003241da03dc00f001201ec58b8cc2803304440038009000607bc10880a70156006203dc00f00ca11d424380070012000c0598e6501f203141c5830100f62c8c07540b38012330c0074065801e00242708007000602cc03280b904ba06748c4815c8173001c58b83af1cca044403c814d042102ce0078009000e13845aa83e701f102ae0f780850175029e18486fb11d202ac44c81d9172601742e340919726048c0c3408d80122d1a03cc00703e9003e007800700121902007c0070006003a03bc18f28e1019e79b905704b24162023c4e100e241e48a6814725ea3db2004c009000e000c1f1827a804f096c7a54007800e009c03380470efd019e00192eb0e9a04da023c55f00061c54013805f09ee167c54a82fb23ea054c472863d0c1601da013c55f00be000c115874d008e217a003c55f00be000c17d83248007019c2cd80030abe017c0d44003800e00e40018027003a13dc0338745000e167c053871d011a02cc0f68211046625340b780910171000e033859f000e07b488d87450e3a13dc03c81d5253e000c0cd921f18c214fc18480070b3e166c474827311320734089817280f3019c2cf800703da446c10880ff029e23a405c87db061205ec0bc811500f103fe033859f000e11cc07f41138426171a05cc0070b3e02e207fc0670b3e001c0f6821101fe02e60a880b9036103fe0038091840e024205cc1bb03b202e2048c0670b3e001c0f6821104661d6c048815d039e02e60fd8271022203fa048c1ed2236084405c809105760c7c94591ff065e082409d81128123067c18481150122486c94640b983da05547dc857700f1019e05c806702ae4baa0a6c6fb248103ae10382430c82433a033c007017203ac0ab8b17042213dc03393770289019e088815d036205f4a038fe903ba07b40338181048e443411a822681d703ac05c8157162d03ae27b808b017204441008157049203ac2e88005035103ae00381ef057608447188131029a25341048207048603aa0a6c1310612001c0f7911b042206f413b87c3106e05341148ee503a6061a100c0b902ae217a05cd387017103fe1d78c6101fd02e6732800703de084427b93910a4604b405c83af04fe061c131815d0402171c3d7889684ff051427b9377042105de0b5811d02ed074e84181d284f751e431d80b5860202d20cec19d066e0972135ca55211108de0bf803483fb093c2178ee882ff08d411b897882c30a5c104868b0cda084421d8161031649c426586c081f31dcc0bf859d0c7651e40fe80bd01f207a434f8f2483fb082c1088279028a07f4179417f842207d4a3c817f031208c437d820b06c606420bfc2790422082c2ef81f528f208440ac90a1028903ae2f08643162a03ac8508f7a812348f4048817e8303091c135409182fa02440c04279a13a09e2044c08902b509e60588184839b073408a81ba84ef04b41884273800207ec03c42718df60d0a055c15d040202aa137c62328f2512c38b8bab0c4a2ea2136c737061209b49258f710baa45440a485cf0bb241040ab898a84db453c9fe8f7104b636ba045c71d011509ae11681208453) (q (ReplayFast.packedGroup 6 0x64007867524f500660058bc70df60bf4495815f0cea02dc90c8893107e1f746da836d065e0a5c5bb94f9171e3e3c037820908762fe2007c00b178e1bec62c82fd1256057c33a81a72432224c41f87dd0d5236d460f836d19460cbc14b806f0412088421d8cc8801b002c1978bc729f23e3c5d1400b800a049c002800b0006008c5f98bf50cea006402f853f0059002e00580190232056a005c005001a0be401986790cea002c61180050cd6017c00680190a7e0ad461c8069001d002e002805f001619ac91d853f003219b433b8675006a0ad40348d76806b001400682f90032017c29f803500d228144d38877102e0b2416682ab03aa337c6548b2f1b2500d6002800d05f232fa019c00500be14fc0d68018805319d44fa400d800a00343b881e0801b00144db801900be14fc0148675001a00b61318062801b001401980290cea0c5431189b70032017c29f80030252056c016804b1db640e43008ae715f200341e9402d800a000c0478bf280530014014808f180900a600289b704c6006457d800317ea04740168028806709e400c800314bd00b6002805f0baa330a014c1292079008e0588004801b1674002800302522ac4039800c8037012c1124019972a00140938003171e012c00c805f0a7e089200cc005024e005e0968b9480230354382400f800a083c005c005024e33d4001812900150036001800b820e1e52002c003000a0512003c8cf1192229443881fe800b005c002817700360032002c0070032001400d86ff04361cfc40b800b17e606e4a10818280171bfc10d889b1182001c00c8005001608843418023041a0134387885511ea0124197800f0022132c7c4867e8047086c0038019000a0212005c6ff0436233c457889b11f2001c1938131001601e200dc01b000e09e410d80848037001c00c8017000a05a200bc21b030a3fa2006c21b1fd22eec01181ad0a8a0c22003c019028a001c0f2821b1fd2005a003c1450dfe086c0038039001a1cfc40b801a800f075401c8145000e086c00686830052016c02a4029828a1bfc10d873f026a001c341811d003f016c1c7401580960052003c0070285005e00681da800f086c00f81350052051437e81310e7e20a46d988f9000e1a2c37e873f102e047416688cf115e1f740168333067205d45068103299e4f6431386d30086192c1c98781002e4ac49d48ecb0d9e374c4ca8854805b1bf447a86cf1419001e098816b012a06ec19993f9103a1e3c3b6814f00d210bc003401f826a007c0b48029801a0062010c51305921b4c302401f84361bf4464807d1d0e486441488af003e05c4a05825c803f04c46d988f90d160ccc74f8b050d361db4367842f0b42201c0a780f28037363c0bb82cc802b04b45454005837e0014001801b037e4a2c19494e5002a01dc00f871b25160d2415d873d020a043406482f6803f06fc1a4894d000a07a434f821d25160ca4a7282bb0e7a008400f80030e3a0614094904304aa00a400a822d01d900861a4894d000a087494582bb00423dd4001802982521c7405282f7032e51c2010c1bf129a087419494e503ce005200dc1d5028a043c0c281fa802b003400a80bf019a05940a086f3003608bc11c80348037003400a8165019a02fc0a086f3019608dc0068015069a0ca40b283212516088411980690266027a00ac00d0652006c14e834b0432253400a82608037003400d822f00b9006e39e8329001a051400d82bb004200a437880af005a4c74379926300661d5c07e826101320c6406884b9049900ce006814500361bc40108029015e0aec39e86f324c60ca40168065006500b6108813302621b9c379829f282203a493180330eae00b401e862316660f7201ec6f10dce12ec310402d842204c4105868907b9008600d86f1001a0084a0887bb0079008600f801b0de6011c016806501a2028411f802104bd0196557813104220194071825e80cb1bcc104831903f9011e0348a6301f900f600f800d003600b409886f306520a7ca08823f00661d5c0b08ede806705fc090402d80361bcc0068069005208f4127812106323b040bf402980d2035c34282c30de60ca498e80ad013a5044133824b00430c64127401b801a051437f801b026208442f0866d0d16003437f832907ba226c17088af11f20824070894d0e1e04fa00dc363065208c439e86830442364c6f98211053e034c0548069041651e40fa818903210036032800d0cfe0884194802125a64dc2006c06500420aec71f822106524b4c92f8f8f0d060adc006801b013251c45ce80831e8609143778121291a06aa006c065004200a415d8e3f04420ca49698683056e00b40868105012e095c006402d857638fc110832925a6497c34182b708be03dc00680a3012d00a60328021057638fc110832925a61a0c15b802d003600a40b380330142030c135403380ca1a0c15b80211f1e088404d8b9d088612ec332402d84420ca4016803309f63bea016c2bb04423e3c1728683007a117c027810a8043019434182b704221bec1948021005a0cbc038807b0e1a082c10f82c305823c8404e81f5008e072203dc071005a4eb403282210d060adc108832900f62abc63c81d5009e13ec98e821f0446082a03dc071005a3bbc19780650442084437d80e526d21bc46578a6103ea2662038c02d275a01946d3867e805b) (ReplayFast.packedGroup 6 0x1f446492251c6a303c457881710e21b54010401f981a001c5f5400d8006003200dc003023200365f18bf5036a2fe2005c0030072003c00c802902b60b3c74c800b02322fdc006939c8017000c00f801103aa00e4005800f0032056c74c86230006013400d8ecd000e2ed200fc0030022075401c800b001e00640ad8e99000a0134083801f1d9a2bb200fcedb0e7e151440b805b019e014a00dc08f006d0066001815b0022075433a8dc3006e2fd40058119011d000601e800110761a445cb401180060064007862300222ddc5c7813d17e9004600c815b003600f400881190cf207ea00dc01902b600ac5b581191aea07ea00cc003001e188c00c8b8f172a088c8f48b970052012a00cc0350006003c002810703f6370c00c8d76802f4ecc01e401580060132007c0470069002e34182210109001602b802c8003000c016800f000a002c0148cf5002e180c1e9860f0c2a182c00a801b004a009c0008031003e46f403f807b142e0a04118807524c600cc7b98f5519c606bc16782d301f63cfa019c25b22de44548b38649119900c67ad825b2255009e87b825b1ea1000600d800b005233d4002800f07a6183c0008f7d0d6a3e0a000c025001600a4002825b000205240ad4025805a002c00b8029000a003c3078031005a002c0148cf5001e0f4c307801b002e45cc002861521f209f48b58f7f01ba01642518603052e007c8de807f00f6285c786823100ea455c0db926322d219240d783451279006e0058029001e10fa00ac7f10fde00943f2400f805a0014005802919ea005c001800f0dd61bb43f887ef004a03d43f2806b05dd003e00d8003001e005401a859d00361a1403c8064803700b400580290006001467a80570c4600d4007804103c6009c0268b7d04ca006a013c01f008a0364043802700e10016001800b000a03c40f94005805a002c0148cc30b3a01546158cf500ae005c0378129000a056a00ac0150021002e0058034802b056c00a8b6a801700cc005401596de07c45bb400b807601840288034800b00a40028003001e01345be8265002900160018029000a01dc3f6805d0106013c1e9860f0c2a182c00582bb01160bdca498b9d01c638f45f1826500630f4c21f874e801701b402e8073009a0944132800b00863ce4114904c800b00c4342803500b60012005c089022e0ccc00540318fe2207c3cf401d9fd22eea007c1290462041c00e801f053200c4015800e8063078c86f9012805719e4a40937a803b056c01a8107006200f4118802b003a099433c8eda803b019c00e806905e600da00ac6750029023e15c8bbc811b2fa40ec8b74810f011406c90c68017002c0b640858016042a041c00b025501fe005901c808b002c7ce4005808a001203dc00b1e7901e6005832c80ef002c0d2407380164ef2038c8a7000901be00581ea80db002c29440698016499a033d3a100090196902800480c72f7400240618e5e001202bc729000901463b78004809f1c5c002403b8e26001201bc00b179500c60058bc6805f002c5e2402b80162bba014c6370009007e00582a2803b002c5e640178e5a0012008c00b16e1000600181290076000c02b8231003e075402e90310022018479b80db03ce3b3c017804f209600043828017009a1e4c97688c7012611ac3344011803e00449b28f368023007c0e190270382407c015801d006e414402e903100ae08c401d80510c46000c703802920960f6c22d847d000200c44639389002100de002805d2062007c02b82310076014431b86230006381c21780611e6e34fc031801d038e07040e1901f204e00a482583db160e1a7c009905a8053036c01b80290e09018e01d801f00c23cdc02e903101b610bc02b823103ce3b3c017804f20960004a7888c70f424c243824061807610640284029836e1e44729929d04ea0bd4a64401f800a002c01490310076014431b945f003e416c3488c0c80530a5c002800b0006005c02b803b00a218dc00f8bcb181a1a4482d869f155e2ef48c6934c803f0014005803b00a2000c02680570c6e188c703801f00522f3200fc675000e00a45f5868515fa007c0af40578016001401d80510c6e064c31180031c0e0a8c8188e5d03c6405c93386751a1e0a640038b7f16d615045ba8b7b1f2a2f72028c05700a200149808c0480a3001402b8003007615945fa805120ad015e001803b20b2189433a8017009a0184036805680c3011c1f18c0680af415c001804d00a315140ad403b800a00ec82c80030326013401fc26502b500ee002800b0c4600ec818930111b500ee032800b0076405c028904b00ae0e7401f86231c1600b41ca86172962019c29380c705f5014613494b11e6d00ee01d904b04d233d479b403b80ca0e54031861d00a2407c00081b300760182032c6b320b5018e1ce800307b1018603094ca807700ec11d87e70fbe04b40ef405f8016397202ec00b0ef9015600582fa809b003c57a4017802e16f401a4049801633dc5c44043a2c644d488090571f1a1d7c8464017972629a40248b8f04ca005c0218ae88093001401c82cf0ada1dbc186826f1d322e540148b96808f4c040024043800a045c094819320b100f60058b888073002c17d802c806b002c0d440338ac60012016c0050016023c0d4400f801e2fd2011c0050016042200cc05b019d003e0058bc70df6))) (q (ReplayFast.packedGroup 3 0xa46ba801303b24e9c5bf861b0e1a1a440068862802701a45be8f9f1819002e001800702b63a64008800f001600a40408011011a30e400786230232007c34889d900be2312005c003009a056c08c82651aee06b2003c003000e00e400c804d02b6002608c82650359001e00180391d32004400780290032002c0098007002a0024367870d141a2bf2004c00f000a00443428029002600640ad81d50232186c00d8041010a0024604401b8032056c30d8119003a003603185a110a9001e0018e990c4600340ad801b0462007c3868007005e2fa44ae8bed03ae3fa471a88c511ea215431380df0676046a003c0071d0e) (q (ReplayFast.packedGroup 2 0x8940018007171e2e54007800116d600d40028029007d00160018675000a2e3c74c8b970d2200241978049002e3e3c0208b99171a080c011400980061a4438686751d3223d2000c007001e188c00040078006003c0088007001600340ad8d75002600245fa401380064e9c0258340801b000c0ad8e990c46) (ReplayFast.packedGroup 0 0xc007800700022dac5c78623006a2e5400280290096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37269 : (runProg 6 (evenMask 217) (s37269,get4 s37269 0) p37269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h78 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,Z7041,(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z4516,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1838,(R (R Z5168 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2586,Z6140,Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,Z7266,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,(R Z5366 u90 90),Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z6426,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,Z7623,(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4919 u20 20) u78 78) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5543,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6656,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,Z4203,Z7850,Z705⟩,⟨Z1643,(R (R Z5069 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2325,(R Z5839 u114 114),Z2325,Z2325⟩,⟨Z3323,Z6861,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7103,(R u65 Z28 65)⟩,⟨Z1058,Z4576,Z1058,Z1058⟩,⟨Z1858,Z5214,Z1858,Z1858⟩,⟨Z2661,Z6192,Z2661,Z2661⟩⟩,⟨⟨(R Z295 u78 78),Z3776,Z7347,(R Z295 u78 78)⟩,⟨(R Z1229 u84 84),(R Z4800 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1986 7),Z5419,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6470,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z462,(R (R (R Z4051 u20 20) u78 78) u84 84),Z7682,Z462⟩,⟨Z1497,(R Z4952 u78 78),Z1497,Z1497⟩,⟨Z2186,(R Z5611 u114 114),Z2186,Z2186⟩,⟨(R Z3092 u64 64),Z6708,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4267 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1694 65),(R (R Z5091 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5966,Z2401,Z2401⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7135 u28 28),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R Z4679 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1899,(R Z5271 u114 114),Z1899,Z1899⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6270,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z3827,Z7506,(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z4842 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2031,Z5459,Z2031,Z2031⟩,⟨(R (R u56 Z2902 56) u64 64),Z6516,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4092 u78 78),(R Z7742 u28 28),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1569 63),(R Z4986 u78 78),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2253,(R Z5666 u114 114),Z2253,Z2253⟩,⟨(R u126 Z3195 126),Z6758,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4343,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R (R Z5113 u20 20) u84 84),Z1735,Z1735⟩,⟨(R (R Z2475 u46 46) u64 64),Z6016,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,Z6928,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3675,Z7176,Z159⟩,⟨Z1124,(R (R (R Z4745 u76 76) u78 78) u114 114),Z1124,Z1124⟩,⟨Z1928,(R Z5328 u90 90),Z1928,Z1928⟩,⟨Z2766,Z6380,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z361 71),Z3864,(R Z7578 u28 28),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z4890 u76 76) u114 114),Z1372,Z1372⟩,⟨(R Z2077 u120 120),(R Z5497 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2953 121),Z6578,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,(R (R Z4149 u20 20) u84 84),Z7786,Z625⟩,⟨(R Z1605 u127 127),(R (R Z5036 u78 78) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2273 107),(R Z5741 u114 114),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u63 Z3229 63),Z6835,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4415,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5136 u20 20) u84 84),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z6996 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7049,(R u1 Z9 1)⟩,⟨Z1023,(R Z4532 u114 114),Z1023,Z1023⟩,⟨(R u99 Z1846 99),(R (R Z5174 u20 20) u84 84),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2637 u35 35),Z6150,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z247,Z3750,Z7279,Z247⟩,⟨(R u71 Z1167 71),(R (R Z4778 u76 76) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,(R Z5375 u90 90),Z1965,Z1965⟩,⟨(R u56 Z2826 56),Z6436,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3988 u76 76) u90 90),(R Z7646 u28 28),(R u65 Z428 65)⟩,⟨Z1459,(R Z4927 u78 78),Z1459,Z1459⟩,⟨Z2136,Z5562,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6668,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1650,Z1650⟩,⟨Z2339,(R Z5855 u114 114),Z2339,Z2339⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7114,(R u65 Z32 65)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨Z1862,Z5224,Z1862,Z1862⟩,⟨Z2669,Z6216,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z302 7),Z3783,(R Z7358 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4813 u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),(R Z5425 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),Z6484,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4059 u78 78) u90 90),Z7701,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z4964 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2219 107),Z5627,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3115,Z6723,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u78 78) 80),(R Z4283 u90 90),(R u80 (R (R Z807 u76 76) u78 78) 80),(R u80 (R (R Z807 u76 76) u78 78) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u63 Z2415 63),Z5980,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7146,(R u65 Z64 65)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z1905,Z5290,Z1905,Z1905⟩,⟨Z2735,Z6284,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z3833,Z7518,(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4853 u76 76) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u56 Z2042 56),Z5469,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2936 57),Z6530,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z561,(R (R Z4100 u78 78) u114 114),(R Z7755 u28 28),Z561⟩,⟨Z1580,(R Z5000 u78 78),Z1580,Z1580⟩,⟨Z2257,(R Z5687 u114 114),Z2257,Z2257⟩,⟨(R u126 Z3200 126),Z6775,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R (R Z5119 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2482,Z6026,Z2482,Z2482⟩,⟨Z3441,Z6957,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3691,Z7209,(R Z165 u20 20)⟩,⟨Z1128,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z1128,Z1128⟩,⟨Z1940,(R Z5336 u90 90),Z1940,Z1940⟩,⟨Z2771,Z6392,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3874,(R Z7591 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1376,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z1376,Z1376⟩,⟨(R Z2081 u120 120),Z5511,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4167 u20 20) u84 84) u114 114),Z7804,(R Z646 u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5052 u78 78),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2280,Z5764,Z2280,Z2280⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4440,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u121 Z2544 121),Z6092,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,Z7010,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7064,(R u1 Z15 1)⟩,⟨Z1044,Z4548,Z1044,Z1044⟩,⟨(R u99 Z1850 99),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2646,Z6162,Z2646,Z2646⟩⟩,⟨⟨Z267,Z3756,Z7289,Z267⟩,⟨(R u71 Z1174 71),(R (R Z4786 u76 76) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1971,(R Z5392 u90 90),Z1971,Z1971⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6446,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z440,(R Z4012 u76 76),Z7659,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4938 u78 78) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2159 u46 46),(R Z5575 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3033 57),Z6682,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4228,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1659,Z1659⟩,⟨Z2346,Z5886,Z2346,Z2346⟩,⟨Z3351,Z6879,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7123,(R u1 Z36 1)⟩,⟨Z1076,Z4636,Z1076,Z1076⟩,⟨Z1876,Z5239,Z1876,Z1876⟩,⟨(R u56 Z2678 56),Z6240,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3801,Z7383,(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z4824 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2013 71),(R Z5437 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2884 56),(R Z6494 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z499,(R Z4067 u78 78),Z7719,Z499⟩,⟨Z1554,(R (R Z4973 u78 78) u114 114),Z1554,Z1554⟩,⟨(R u107 (R u99 Z2224 99) 107),Z5636,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3119,(R Z6738 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z811,(R Z4308 u90 90),Z811,Z811⟩,⟨Z1713,(R (R Z5102 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2431,(R Z5990 u28 28),Z2431,Z2431⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,Z7158,(R u65 Z68 65)⟩,⟨Z1110,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),Z1110,Z1110⟩,⟨Z1919,(R Z5301 u114 114),Z1919,Z1919⟩,⟨(R Z2744 u61 61),Z6352,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3841,Z7533,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1355,(R Z4864 u76 76),Z1355,Z1355⟩,⟨Z2052,Z5483,Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R Z6546 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z602,(R (R Z4121 u20 20) u84 84),(R Z7764 u28 28),Z602⟩,⟨Z1585,(R Z5014 u78 78),Z1585,Z1585⟩,⟨Z2261,Z5703,Z2261,Z2261⟩,⟨(R u126 Z3204 126),Z6810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R (R Z5125 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u80 Z2493 80),Z6036,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3710,Z7232,(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1948 u46 46),(R Z5342 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2780 62),Z6402,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3878,(R Z7595 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R (R (R Z4909 u20 20) u78 78) u84 84),Z1389,Z1389⟩,⟨(R u57 Z2091 57),Z5517,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6608,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,(R (R Z4176 u20 20) u84 84),Z7813,Z651⟩,⟨Z1634,(R (R Z5060 u20 20) u84 84),Z1634,Z1634⟩,⟨Z2295,(R Z5774 u114 114),Z2295,Z2295⟩,⟨(R u126 Z3303 126),(R Z6846 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z935,Z4464,Z935,Z935⟩,⟨Z1830,(R (R Z5149 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u121 Z2551 121),Z6114,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3519,Z7025,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7091,(R u65 Z20 65)⟩,⟨Z1051,Z4564,Z1051,Z1051⟩,⟨(R u99 Z1854 99),(R Z5198 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2655 99),Z6172,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z285,Z3762,(R Z7322 u28 28),Z285⟩,⟨(R u56 Z1197 56),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1975,(R (R Z5403 u90 90) u114 114),Z1975,Z1975⟩,⟨(R u63 Z2842 63),(R Z6456 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z456,(R (R Z4027 u76 76) u114 114),Z7673,Z456⟩,⟨Z1490,(R (R Z4942 u78 78) u90 90),Z1490,Z1490⟩,⟨Z2177,Z5600,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6694,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4248,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2382 126),Z5956,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7129 u28 28),(R u1 Z40 1)⟩,⟨Z1086,Z4659,Z1086,Z1086⟩,⟨Z1893,(R Z5262 u114 114),Z1893,Z1893⟩,⟨(R (R Z2713 u114 114) u120 120),Z6252,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3808,Z7392,(R u7 Z316 7)⟩,⟨(R u57 Z1254 57),(R Z4834 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5450,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u56 Z2894 56),Z6504,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4080 u78 78),(R Z7735 u28 28),(R Z518 u43 43)⟩,⟨(R u63 Z1562 63),(R Z4980 u78 78),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5653,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6744,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4331,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R (R Z5107 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z6000,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,Z7165,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R (R Z4738 u76 76) u78 78),Z1116,Z1116⟩,⟨Z1923,(R Z5317 u90 90),Z1923,Z1923⟩,⟨Z2755,(R Z6362 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z338 7),Z3860,Z7562,(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R Z4881 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2067,Z5490,Z2067,Z2067⟩,⟨(R u121 Z2949 121),(R Z6562 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z615,(R (R Z4131 u20 20) u84 84),Z7782,Z615⟩,⟨(R Z1601 u127 127),(R Z5029 u78 78),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2268,Z5730,Z2268,Z2268⟩,⟨(R u126 Z3208 126),Z6830,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z882,(R Z4400 u114 114),Z882,Z882⟩,⟨(R Z1762 u114 114),(R (R Z5131 u20 20) u84 84),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u80 Z2500 80),Z6052,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3727,(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,(R Z5350 u90 90),Z1953,Z1953⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6410 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,Z7608,(R u1 Z392 1)⟩,⟨Z1427,(R (R (R Z4914 u20 20) u78 78) u84 84),Z1427,Z1427⟩,⟨(R u121 Z2115 121),Z5530,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6626,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4192 u90 90),Z7837,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1639,(R (R Z5065 u20 20) u84 84),Z1639,Z1639⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5817 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z6855,Z3318,Z3318⟩⟩,⟨⟨Z943,(R Z4492 u114 114),Z943,Z943⟩,⟨Z1834,(R (R Z5153 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2581,(R Z6130 u28 28),Z2581,Z2581⟩,⟨Z3527,Z7032,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7043 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4524,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1839 u35 35),(R (R Z5170 u20 20) u84 84),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2613,Z6146,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3738,Z7267,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4768 u76 76) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1961,(R (R Z5367 u90 90) u114 114),Z1961,Z1961⟩,⟨(R u126 Z2807 126),Z6428,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z3914,Z7625,(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4921 u78 78) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5545 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6660,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4208,Z7851,(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R (R Z5071 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2328,(R Z5841 u114 114),Z2328,Z2328⟩,⟨Z3325,Z6862,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R Z7108 u28 28),(R u65 Z29 65)⟩,⟨Z1064,Z4583,Z1064,Z1064⟩,⟨Z1859,(R Z5216 u114 114),Z1859,Z1859⟩,⟨Z2666,(R Z6196 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z296,Z3778,Z7349,Z296⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4805 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z5421,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),Z6472,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z464,(R (R (R Z4052 u20 20) u78 78) u84 84),Z7684,Z464⟩,⟨Z1498,(R Z4953 u78 78),Z1498,Z1498⟩,⟨Z2187,Z5613,Z2187,Z2187⟩,⟨(R (R Z3093 u28 28) u64 64),Z6710,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4271 u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1695 65),(R (R Z5092 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),Z5968,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3627,(R Z7136 u28 28),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R Z4680 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1900,Z5275,Z1900,Z1900⟩,⟨Z2719,Z6272,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z3828,Z7510,(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R Z4843 u76 76) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2033 56),Z5460,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6520,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z548,(R Z4095 u78 78),(R Z7743 u28 28),Z548⟩,⟨(R u63 Z1571 63),(R Z4989 u78 78),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2254,Z5670,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6762,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4344,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,(R (R Z5115 u20 20) u84 84),Z1736,Z1736⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6020,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3433,Z6951,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3677,(R Z7178 u28 28),(R Z162 u20 20)⟩,⟨Z1125,(R (R Z4747 u76 76) u78 78),Z1125,Z1125⟩,⟨Z1931,(R Z5330 u90 90),Z1931,Z1931⟩,⟨Z2767,Z6382,Z2767,Z2767⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3866,Z7582,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1373,(R (R Z4892 u76 76) u114 114),Z1373,Z1373⟩,⟨Z2078,Z5499,Z2078,Z2078⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z638,(R (R Z4151 u20 20) u84 84),Z7787,Z638⟩,⟨Z1606,(R Z5040 u78 78),Z1606,Z1606⟩,⟨(R u107 Z2274 107),Z5745,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u63 Z3230 63),Z6837,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4416,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5138 u20 20) u84 84),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z2515 57),Z6068,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3495,Z7001,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7055,(R u1 Z10 1)⟩,⟨Z1032,Z4539,Z1032,Z1032⟩,⟨(R u99 Z1847 99),(R (R Z5176 u20 20) u84 84),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2642 99),Z6152,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z259,Z3752,Z7280,Z259⟩,⟨(R u71 Z1169 71),(R Z4782 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,(R (R Z5376 u90 90) u114 114),Z1966,Z1966⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6440,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3996 u76 76),(R Z7650 u28 28),(R u65 Z430 65)⟩,⟨Z1461,(R Z4929 u78 78),Z1461,Z1461⟩,⟨Z2138,Z5564,Z2138,Z2138⟩,⟨(R u57 Z3022 57),Z6672,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4223,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2342,(R Z5858 u114 114),Z2342,Z2342⟩,⟨Z3337,Z6873,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,(R Z7118 u28 28),(R u65 Z33 65)⟩,⟨Z1073,(R Z4627 u114 114),Z1073,Z1073⟩,⟨Z1863,Z5227,Z1863,Z1863⟩,⟨(R u56 Z2671 56),Z6224,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z303 7),Z3784,(R Z7360 u28 28),(R u7 Z303 7)⟩,⟨Z1235,(R Z4816 u76 76),Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z5427,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2879 56),Z6486,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4060 u78 78) u90 90),Z7707,(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z4966 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5628,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3116,Z6725,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z4284 u90 90),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5097 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2417 63),Z5984,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7147,(R u65 Z65 65)⟩,⟨Z1106,Z4704,Z1106,Z1106⟩,⟨Z1908,(R Z5292 u114 114),Z1908,Z1908⟩,⟨(R Z2740 u61 61),Z6286,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3835,Z7520,(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R Z4860 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u56 Z2044 56),Z5471,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4107 u78 78),(R Z7757 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1581,(R (R Z5006 u78 78) u114 114),Z1581,Z1581⟩,⟨Z2258,Z5691,Z2258,Z2258⟩,⟨(R u126 Z3201 126),Z6795,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4372,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1749,Z1749⟩,⟨(R u80 Z2487 80),Z6028,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3443,(R Z6961 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3696,Z7213,(R Z166 u20 20)⟩,⟨Z1129,(R (R (R Z4753 u20 20) u76 76) u84 84),Z1129,Z1129⟩,⟨Z1943,(R Z5338 u90 90),Z1943,Z1943⟩,⟨Z2772,Z6394,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R Z7592 u28 28),(R u71 Z366 71)⟩,⟨Z1377,(R (R (R Z4906 u20 20) u78 78) u84 84),Z1377,Z1377⟩,⟨(R Z2082 u120 120),Z5513,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2959 121),Z6594,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4168 u20 20) u84 84) u114 114),Z7808,(R Z647 u78 78)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2282,Z5766,Z2282,Z2282⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6842 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4443,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5143 u20 20) u84 84),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2547 121),Z6094,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,Z7022,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7084,(R u1 Z16 1)⟩,⟨Z1046,Z4559,Z1046,Z1046⟩,⟨(R u99 Z1851 99),(R (R Z5183 u20 20) u84 84),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2647 99),Z6164,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z268,Z3757,(R Z7310 u28 28),Z268⟩,⟨(R u71 Z1175 71),(R (R Z4787 u76 76) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1972,(R Z5395 u90 90),Z1972,Z1972⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6448,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z446,(R Z4019 u76 76),Z7661,Z446⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4939 u78 78) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2161 u46 46),Z5579,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),Z6686,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4231 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2347,Z5898,Z2347,Z2347⟩,⟨Z3352,Z6883,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7124,(R u1 Z37 1)⟩,⟨Z1077,Z4644,Z1077,Z1077⟩,⟨Z1879,Z5245,Z1879,Z1879⟩,⟨Z2680,Z6244,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),Z3803,Z7384,(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R Z4828 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5439,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u56 Z2885 56),(R Z6496 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z514,(R Z4071 u78 78),Z7720,Z514⟩,⟨(R u63 Z1557 63),(R Z4974 u78 78),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5639 u114 114),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3120,Z6739,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z814 1),Z4313,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R (R Z5103 u20 20) u84 84),Z1717,Z1717⟩,⟨(R u107 Z2432 107),(R Z5992 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3413,Z6909,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7159,(R u65 Z69 65)⟩,⟨Z1113,(R (R Z4734 u76 76) u78 78),Z1113,Z1113⟩,⟨Z1920,Z5305,Z1920,Z1920⟩,⟨Z2746,Z6356,Z2746,Z2746⟩⟩,⟨⟨Z334,Z3854,Z7535,Z334⟩,⟨Z1358,(R Z4866 u76 76),Z1358,Z1358⟩,⟨Z2057,Z5484,Z2057,Z2057⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z606,(R (R Z4123 u20 20) u84 84),(R Z7768 u28 28),Z606⟩,⟨Z1590,(R (R Z5015 u78 78) u114 114),Z1590,Z1590⟩,⟨Z2262,(R Z5711 u114 114),Z2262,Z2262⟩,⟨(R u126 Z3205 126),Z6812,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z859,Z4391,Z859,Z859⟩,⟨(R Z1759 u114 114),(R (R Z5127 u20 20) u84 84),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u80 Z2495 80),Z6040,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3451,Z6980,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3712,Z7242,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1949 u46 46),(R Z5344 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2781 62),Z6404,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),Z3879,(R Z7596 u28 28),(R u71 Z370 71)⟩,⟨Z1390,(R (R (R Z4910 u20 20) u78 78) u84 84),Z1390,Z1390⟩,⟨(R u57 Z2100 57),Z5519,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z6610,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R (R Z4181 u20 20) u84 84),Z7814,Z657⟩,⟨(R u80 Z1635 80),(R (R Z5061 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2308,(R Z5775 u114 114),Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6848,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z938 u20 20),Z4472,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R (R Z5150 u20 20) u84 84),Z1831,Z1831⟩,⟨(R Z2556 u114 114),Z6124,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3521,Z7027,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7097 u28 28),(R u65 Z21 65)⟩,⟨Z1053,(R Z4567 u114 114),Z1053,Z1053⟩,⟨Z1855,(R Z5200 u90 90),Z1855,Z1855⟩,⟨(R u99 Z2656 99),Z6180,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z289,Z3763,Z7326,Z289⟩,⟨(R Z1203 u20 20),(R (R Z4795 u76 76) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1976,(R (R Z5406 u90 90) u114 114),Z1976,Z1976⟩,⟨Z2863,Z6460,Z2863,Z2863⟩⟩,⟨⟨Z457,(R Z4035 u76 76),Z7674,Z457⟩,⟨Z1494,(R (R Z4944 u78 78) u90 90),Z1494,Z1494⟩,⟨Z2180,(R Z5602 u114 114),Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6700,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4256 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1680 u35 35),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u126 Z2386 126),Z5960,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7131 u28 28),(R u1 Z41 1)⟩,⟨Z1088,Z4660,Z1088,Z1088⟩,⟨Z1894,Z5266,Z1894,Z1894⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6256 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z3809,Z7394,(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z4836 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5452,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u56 Z2897 56),Z6509,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4083 u78 78),(R Z7736 u28 28),(R Z519 u43 43)⟩,⟨(R u63 Z1563 63),(R Z4981 u78 78),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z5657 u114 114),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4332,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R (R Z5108 u20 20) u84 84),Z1726,Z1726⟩,⟨(R Z2451 u127 127),Z6008,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,Z7166,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z4741 u76 76) u78 78),Z1118,Z1118⟩,⟨Z1924,(R Z5319 u90 90),Z1924,Z1924⟩,⟨Z2757,(R Z6364 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z3861,Z7566,(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z4883 u76 76) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2069,Z5492,Z2069,Z2069⟩,⟨(R u121 Z2950 121),(R Z6568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z620,(R (R Z4136 u20 20) u84 84),Z7783,Z620⟩,⟨(R Z1602 u127 127),(R (R Z5030 u78 78) u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2269 107),Z5736,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3209 126),Z6831,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z884,Z4407,Z884,Z884⟩,⟨(R Z1763 u114 114),(R (R (R Z5132 u20 20) u84 84) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2501,Z6056,Z2501,Z2501⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z5353 u90 90),Z1954,Z1954⟩,⟨(R u62 Z2789 62),(R Z6412 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,Z7618,(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R (R Z4915 u20 20) u78 78) u84 84) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z5534,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6628,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4196,Z7839,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1640 80),(R (R Z5066 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5823 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨Z954,Z4499,Z954,Z954⟩,⟨Z1835,(R (R Z5155 u20 20) u84 84),Z1835,Z1835⟩,⟨Z2582,(R Z6132 u28 28),Z2582,Z2582⟩,⟨Z3528,Z7033,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7044,(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4528,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1843 u35 35),(R (R (R Z5172 u20 20) u84 84) u114 114),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2620,Z6148,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3739,Z7270,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4774 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,(R Z5371 u90 90),Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6430,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3976 u76 76) u78 78),Z7637,(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4923 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z5549,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),Z4212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3326,Z6869,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7112,(R u65 Z30 65)⟩,⟨Z1067,Z4584,Z1067,Z1067⟩,⟨Z1860,Z5220,Z1860,Z1860⟩,⟨(R u56 Z2667 56),Z6200,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z297 u78 78),Z3780,(R Z7356 u28 28),(R Z297 u78 78)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4807 u76 76) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),Z5423,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6476,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4055 u78 78),(R Z7691 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1499,(R Z4958 u78 78),Z1499,Z1499⟩,⟨Z2188,Z5615,Z2188,Z2188⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u78 78) 80),(R Z4275 u90 90),(R u80 (R (R Z805 u76 76) u78 78) 80),(R u80 (R (R Z805 u76 76) u78 78) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5094 u20 20) u84 84),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2405,Z5974,Z2405,Z2405⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7139,(R u65 Z62 65)⟩,⟨Z1103,(R Z4687 u114 114),Z1103,Z1103⟩,⟨Z1902,Z5285,Z1902,Z1902⟩,⟨Z2723,Z6276,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z324 71),Z3829,(R Z7512 u28 28),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R Z4847 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2036 56),Z5465,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2933 57),Z6524,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z550,(R Z4096 u78 78),(R Z7746 u28 28),Z550⟩,⟨(R u63 Z1572 63),(R Z4992 u78 78),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2255,(R Z5681 u114 114),Z2255,Z2255⟩,⟨(R u126 Z3198 126),(R Z6769 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4348 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,(R (R Z5116 u20 20) u84 84),Z1738,Z1738⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6022,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3437,Z6953,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3689,Z7182,Z163⟩,⟨Z1126,(R (R Z4749 u76 76) u78 78),Z1126,Z1126⟩,⟨Z1936,(R Z5332 u90 90),Z1936,Z1936⟩,⟨Z2769,Z6384,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1374,(R Z4896 u76 76),Z1374,Z1374⟩,⟨(R Z2079 u120 120),Z5509,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,(R (R Z4159 u20 20) u84 84),Z7796,Z641⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5043 u78 78) u114 114),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u107 Z2276 107),Z5748,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 Z3231 63),Z6838,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4427,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R (R Z5140 u20 20) u84 84),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7058 u28 28),(R u1 Z12 1)⟩,⟨Z1038,Z4540,Z1038,Z1038⟩,⟨(R u99 Z1848 99),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2643,Z6158,Z2643,Z2643⟩⟩,⟨⟨Z261,Z3754,Z7283,Z261⟩,⟨(R u71 Z1171 71),(R (R Z4784 u76 76) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,(R Z5380 u90 90),Z1968,Z1968⟩,⟨(R u56 Z2828 56),Z6442,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3999 u76 76),Z7654,(R u65 Z431 65)⟩,⟨Z1464,(R Z4935 u78 78),Z1464,Z1464⟩,⟨Z2151,(R Z5572 u114 114),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6676,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),Z4224,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2344,Z5864,Z2344,Z2344⟩,⟨Z3339,Z6874,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3609,Z7119,(R (R u65 Z34 65) u67 67)⟩,⟨Z1074,(R Z4628 u114 114),Z1074,Z1074⟩,⟨Z1870,Z5231,Z1870,Z1870⟩,⟨(R u56 Z2672 56),Z6226,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z304 7),Z3787,Z7364,(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R Z4820 u76 76) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5429,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u56 Z2881 56),Z6488,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4063 u78 78),Z7708,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4969 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2222 107),Z5630,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3117,Z6726,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4288 u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5098 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u43 43),Z5986,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7148,(R u65 Z66 65)⟩,⟨Z1107,Z4715,Z1107,Z1107⟩,⟨Z1911,Z5296,Z1911,Z1911⟩,⟨(R Z2741 u61 61),Z6288,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R Z7525 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4861 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u56 Z2047 56),Z5481,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2940 57),(R Z6536 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4108 u78 78),(R Z7759 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1582,(R Z5010 u78 78),Z1582,Z1582⟩,⟨Z2259,(R Z5696 u114 114),Z2259,Z2259⟩,⟨(R u126 Z3202 126),Z6804,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4379,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1751,(R (R Z5122 u20 20) u84 84),Z1751,Z1751⟩,⟨Z2488,Z6030,Z2488,Z2488⟩,⟨Z3445,Z6965,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3707,(R Z7217 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1945 u46 46),(R Z5340 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6398,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z3876,(R Z7593 u28 28),(R u71 Z367 71)⟩,⟨Z1379,(R (R (R Z4907 u20 20) u78 78) u84 84),Z1379,Z1379⟩,⟨Z2083,(R Z5515 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4171 u20 20) u84 84),Z7810,(R Z649 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5058 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2285,(R Z5768 u114 114),Z2285,Z2285⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z917,(R Z4447 u114 114),Z917,Z917⟩,⟨Z1818,(R (R Z5144 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u121 Z2548 121),Z6098,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,Z7023,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7089,(R u1 Z17 1)⟩,⟨Z1047,Z4560,Z1047,Z1047⟩,⟨(R u99 Z1852 99),(R (R Z5185 u20 20) u84 84),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u99 Z2649 99),Z6166,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z269,Z3759,Z7314,Z269⟩,⟨Z1177,(R (R Z4789 u76 76) u90 90),Z1177,Z1177⟩,⟨Z1973,(R (R Z5397 u90 90) u114 114),Z1973,Z1973⟩,⟨(R u63 Z2836 63),Z6450,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z452,(R Z4020 u76 76),Z7662,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4940 u78 78) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2162 u46 46),Z5590,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6688,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4240,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2377 126),Z5918,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7127,(R u1 Z38 1)⟩,⟨Z1079,(R Z4651 u114 114),Z1079,Z1079⟩,⟨Z1885,(R Z5252 u114 114),Z1885,Z1885⟩,⟨(R u56 Z2683 56),Z6245,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3805,Z7385,(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z4830 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z5441,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2888 56),Z6500,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4075 u78 78),Z7723,(R Z515 u43 43)⟩,⟨Z1559,(R Z4977 u78 78),Z1559,Z1559⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5641 u114 114),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3121,Z6742,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z817 1),Z4316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R Z5104 u20 20) u84 84),Z1718,Z1718⟩,⟨(R u107 Z2434 107),Z5996,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7160,(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z4735 u76 76) u78 78) u90 90),Z1114,Z1114⟩,⟨Z1921,Z5308,Z1921,Z1921⟩,⟨Z2751,Z6358,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z335 7),Z3858,Z7540,(R u7 Z335 7)⟩,⟨Z1359,(R (R Z4877 u76 76) u114 114),Z1359,Z1359⟩,⟨Z2058,Z5486,Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R Z6552 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R (R Z4124 u20 20) u84 84),Z7770,Z609⟩,⟨Z1591,(R Z5017 u78 78),Z1591,Z1591⟩,⟨(R Z2264 u43 43),Z5715,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3206 126),Z6821,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z864,Z4392,Z864,Z864⟩,⟨Z1760,(R (R Z5128 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u80 Z2498 80),Z6046,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3713,(R Z7248 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R (R Z5346 u90 90) u114 114),Z1951,Z1951⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6406,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z387,Z3880,Z7599,Z387⟩,⟨Z1391,(R (R (R Z4911 u20 20) u78 78) u84 84),Z1391,Z1391⟩,⟨(R u57 Z2102 57),Z5524,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),Z6614,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4183 u20 20) u84 84),Z7833,(R (R Z673 u16 16) u30 30)⟩,⟨Z1637,(R (R Z5062 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2310,(R Z5777 u114 114),Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z6850,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4475,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1832,Z1832⟩,⟨Z2576,Z6126,Z2576,Z2576⟩,⟨Z3522,Z7029,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7101,(R u65 Z22 65)⟩,⟨Z1054,(R Z4568 u114 114),Z1054,Z1054⟩,⟨Z1856,(R Z5206 u90 90),Z1856,Z1856⟩,⟨(R u99 Z2658 99),Z6184,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z292,Z3764,(R Z7333 u28 28),Z292⟩,⟨Z1210,(R (R Z4797 u76 76) u90 90),Z1210,Z1210⟩,⟨Z1977,(R Z5410 u90 90),Z1977,Z1977⟩,⟨Z2864,Z6464,Z2864,Z2864⟩⟩,⟨⟨Z459,(R Z4036 u76 76),Z7675,Z459⟩,⟨Z1495,(R (R (R Z4946 u78 78) u90 90) u114 114),Z1495,Z1495⟩,⟨Z2183,Z5604,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6702,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4259 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5088 u20 20) u84 84),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2388 126),Z5962,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7132 u28 28),(R u1 Z42 1)⟩,⟨Z1092,Z4667,Z1092,Z1092⟩,⟨Z1895,Z5269,Z1895,Z1895⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6260,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3823,(R Z7491 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z4838 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z5456,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6512,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4084 u78 78),(R Z7737 u28 28),(R u107 Z535 107)⟩,⟨Z1565,(R Z4983 u78 78),Z1565,Z1565⟩,⟨(R u107 Z2238 107),Z5661,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6755,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4339,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,(R (R (R Z5109 u20 20) u84 84) u114 114),Z1729,Z1729⟩,⟨Z2454,Z6010,Z2454,Z2454⟩,⟨Z3427,(R Z6922 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,Z7167,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z4743 u76 76) u78 78),Z1119,Z1119⟩,⟨Z1925,(R (R Z5321 u90 90) u114 114),Z1925,Z1925⟩,⟨Z2758,Z6368,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z3862,(R Z7568 u28 28),(R u7 Z341 7)⟩,⟨Z1369,(R Z4887 u76 76),Z1369,Z1369⟩,⟨Z2071,(R Z5494 u114 114),Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,(R (R Z4145 u20 20) u84 84),Z7784,Z621⟩,⟨(R Z1603 u127 127),(R Z5031 u78 78),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2270 107),(R Z5738 u114 114),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3210 126),Z6833,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4408,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u114 114),(R (R Z5133 u20 20) u84 84),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2507,Z6058,Z2507,Z2507⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7259,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R (R Z5357 u90 90) u114 114),Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,Z7619,(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z5536 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6653,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4197,Z7844,(R (R Z677 u30 30) u46 46)⟩,⟨Z1641,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1641,Z1641⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5826 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,Z6858,Z3321,Z3321⟩⟩,⟨⟨Z961,Z4508,Z961,Z961⟩,⟨Z1836,(R (R Z5165 u20 20) u84 84),Z1836,Z1836⟩,⟨Z2584,Z6134,Z2584,Z2584⟩,⟨Z3530,Z7037,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7047,(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R Z4531 u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1845 99),(R (R Z5173 u20 20) u84 84),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2635,Z6149,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3741,Z7278,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4777 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R Z5374 u90 90),Z1963,Z1963⟩,⟨Z2825,Z6432,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z3984 u76 76),Z7641,(R u65 Z427 65)⟩,⟨Z1447,(R Z4926 u78 78),Z1447,Z1447⟩,⟨(R u121 Z2128 121),(R Z5560 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6666,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2336,(R Z5853 u114 114),Z2336,Z2336⟩,⟨Z3333,Z6870,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7113,(R u65 Z31 65)⟩,⟨Z1070,Z4623,Z1070,Z1070⟩,⟨Z1861,Z5223,Z1861,Z1861⟩,⟨Z2668,Z6212,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u78 78),Z3782,(R Z7357 u28 28),(R Z298 u78 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4809 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z5424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6480,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4056 u78 78),Z7699,(R (R Z488 u76 76) u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z4960 u78 78) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z5626 u114 114),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6713,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u78 78) 80),(R Z4276 u90 90),(R u80 (R (R Z806 u76 76) u78 78) 80),(R u80 (R (R Z806 u76 76) u78 78) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5095 u20 20) u84 84),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u63 Z2411 63),Z5976,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7141,(R u65 Z63 65)⟩,⟨Z1104,(R Z4688 u114 114),Z1104,Z1104⟩,⟨Z1903,(R Z5286 u114 114),Z1903,Z1903⟩,⟨Z2732,Z6280,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),Z3830,Z7517,(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4852 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2041,(R Z5467 u114 114),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z6526,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z555,(R (R Z4099 u78 78) u114 114),(R Z7754 u28 28),Z555⟩,⟨Z1574,(R (R Z4996 u78 78) u114 114),Z1574,Z1574⟩,⟨Z2256,Z5685,Z2256,Z2256⟩,⟨(R u126 Z3199 126),Z6773,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4356,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1740,(R (R Z5117 u20 20) u84 84),Z1740,Z1740⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6024,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3439,Z6955,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3690,Z7184,(R Z164 u20 20)⟩,⟨Z1127,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1127,Z1127⟩,⟨Z1937,(R (R Z5334 u90 90) u114 114),Z1937,Z1937⟩,⟨Z2770,Z6386,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z364 71),Z3873,(R Z7589 u28 28),(R u71 Z364 71)⟩,⟨Z1375,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1375,Z1375⟩,⟨(R Z2080 u120 120),Z5510,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2957 121),Z6588,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R (R Z4163 u20 20) u84 84),Z7803,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5045 u78 78) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2279,(R Z5762 u114 114),Z2279,Z2279⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6839 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4431,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5141 u20 20) u84 84),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u57 Z2521 57),Z6084,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,Z7005,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z7062,(R u1 Z13 1)⟩,⟨Z1041,Z4547,Z1041,Z1041⟩,⟨(R u99 Z1849 99),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u99 Z2645 99),Z6160,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z264,Z3755,Z7285,Z264⟩,⟨(R u71 Z1172 71),(R (R Z4785 u76 76) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,(R (R Z5391 u90 90) u114 114),Z1969,Z1969⟩,⟨(R u56 Z2829 56),Z6444,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z436,(R Z4011 u76 76),Z7656,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4937 u78 78) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2157 u46 46),(R Z5573 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6680,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4227,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1654,Z1654⟩,⟨Z2345,Z5878,Z2345,Z2345⟩,⟨Z3341,Z6876,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7122,Z35⟩,⟨Z1075,Z4635,Z1075,Z1075⟩,⟨Z1871,Z5233,Z1871,Z1871⟩,⟨(R u56 Z2677 56),Z6232,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3789,Z7366,(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z4822 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),Z5435,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2882 56),Z6492,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z493,(R Z4064 u78 78),Z7718,Z493⟩,⟨Z1553,(R Z4971 u78 78),Z1553,Z1553⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5634,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3118,Z6734,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R (R Z810 u76 76) u78 78) 80),(R Z4307 u90 90),(R u80 (R (R Z810 u76 76) u78 78) 80),(R u80 (R (R Z810 u76 76) u78 78) 80)⟩,⟨Z1712,(R (R Z5100 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u107 Z2428 107),Z5988,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,Z7150,(R u65 Z67 65)⟩,⟨Z1108,Z4716,Z1108,Z1108⟩,⟨Z1914,(R Z5299 u114 114),Z1914,Z1914⟩,⟨(R Z2743 u61 61),Z6292,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3839,(R Z7529 u28 28),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z4862 u76 76) u114 114),Z1341,Z1341⟩,⟨Z2048,(R Z5482 u114 114),Z2048,Z2048⟩,⟨(R u57 Z2941 57),(R Z6545 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,(R Z4116 u78 78),(R Z7761 u28 28),Z599⟩,⟨Z1584,(R Z5013 u78 78),Z1584,Z1584⟩,⟨Z2260,Z5698,Z2260,Z2260⟩,⟨(R u126 Z3203 126),(R Z6808 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4380,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R (R Z5123 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u80 Z2489 80),Z6032,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3446,(R Z6972 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3708,Z7221,(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1135 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1946 u46 46),(R Z5341 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 Z2777 62),Z6400,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3877,(R Z7594 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,(R (R (R Z4908 u20 20) u78 78) u84 84),Z1384,Z1384⟩,⟨(R u57 Z2089 57),Z5516,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4172 u20 20) u84 84),Z7811,(R Z650 u78 78)⟩,⟨Z1633,(R (R Z5059 u20 20) u84 84),Z1633,Z1633⟩,⟨(R Z2294 u76 76),Z5772,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3302 126),(R Z6844 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z932,Z4455,Z932,Z932⟩,⟨Z1829,(R (R Z5146 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u121 Z2550 121),Z6100,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3517,Z7024,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7090,(R u1 Z18 1)⟩,⟨Z1049,Z4563,Z1049,Z1049⟩,⟨(R u99 Z1853 99),(R (R Z5188 u20 20) u84 84),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2651 99),Z6168,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z270,Z3760,Z7318,Z270⟩,⟨Z1182,(R (R Z4791 u76 76) u90 90),Z1182,Z1182⟩,⟨Z1974,(R Z5401 u90 90),Z1974,Z1974⟩,⟨(R u63 Z2839 63),Z6452,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z453,(R Z4023 u76 76),Z7663,Z453⟩,⟨Z1487,(R (R Z4941 u78 78) u90 90),Z1487,Z1487⟩,⟨Z2175,Z5594,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6692,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4247,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2380 126),Z5942,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7128 u28 28),(R u1 Z39 1)⟩,⟨Z1082,(R Z4652 u114 114),Z1082,Z1082⟩,⟨Z1888,Z5260,Z1888,Z1888⟩,⟨Z2700,Z6248,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),Z3806,Z7388,(R u7 Z315 7)⟩,⟨(R u57 Z1253 57),(R (R Z4832 u76 76) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2019 71),(R Z5448 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2891 56),Z6502,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4079 u78 78),Z7725,(R Z517 u43 43)⟩,⟨(R u63 Z1560 63),(R Z4979 u78 78),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5643,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3123,Z6743,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z823 1),Z4328,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R (R Z5105 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z5998,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3422,Z6912,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7163,(R u65 Z71 65)⟩,⟨Z1115,(R (R Z4737 u76 76) u78 78),Z1115,Z1115⟩,⟨Z1922,(R Z5315 u90 90),Z1922,Z1922⟩,⟨Z2752,Z6360,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z337 7),Z3859,Z7559,(R u7 Z337 7)⟩,⟨Z1361,(R Z4879 u76 76),Z1361,Z1361⟩,⟨Z2061,(R Z5488 u114 114),Z2061,Z2061⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6560 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z611,(R (R (R Z4127 u20 20) u84 84) u90 90),Z7772,Z611⟩,⟨Z1600,(R Z5019 u78 78),Z1600,Z1600⟩,⟨(R Z2266 u43 43),(R Z5726 u114 114),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3207 126),Z6823,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z873,(R Z4399 u114 114),Z873,Z873⟩,⟨(R Z1761 u114 114),(R (R Z5130 u20 20) u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u80 Z2499 80),Z6048,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3454,Z6987,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3715,(R Z7251 u28 28),Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1952,(R Z5347 u90 90),Z1952,Z1952⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6408,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,Z7607,(R u1 Z389 1)⟩,⟨Z1393,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1393,Z1393⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5526 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4184 u20 20) u84 84),Z7835,(R (R Z674 u16 16) u46 46)⟩,⟨(R u80 Z1638 80),(R (R Z5063 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2313,Z5781,Z2313,Z2313⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨(R Z942 u20 20),(R Z4491 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,(R (R Z5152 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2579,Z6128,Z2579,Z2579⟩,⟨Z3524,Z7031,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7102,(R u65 Z23 65)⟩,⟨Z1056,Z4575,Z1056,Z1056⟩,⟨Z1857,Z5212,Z1857,Z1857⟩,⟨(R u99 Z2659 99),Z6188,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R Z294 u78 78),Z3775,Z7337,(R Z294 u78 78)⟩,⟨Z1222,(R Z4799 u76 76),Z1222,Z1222⟩,⟨(R u7 Z1981 7),Z5418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6469,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z461,(R (R (R Z4049 u20 20) u78 78) u84 84),Z7677,Z461⟩,⟨Z1496,(R (R Z4950 u78 78) u90 90),Z1496,Z1496⟩,⟨Z2185,Z5606,Z2185,Z2185⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z751 71),(R Z4263 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5090 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z5964,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7133 u28 28),(R u1 Z43 1)⟩,⟨Z1095,(R Z4676 u114 114),Z1095,Z1095⟩,⟨Z1897,Z5270,Z1897,Z1897⟩,⟨(R (R Z2716 u84 84) u114 114),Z6264,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),Z3826,Z7495,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z4839 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R Z5458 u114 114),Z2030,Z2030⟩,⟨(R (R u56 Z2900 56) u64 64),Z6514,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4091 u78 78),(R Z7739 u28 28),(R u107 Z538 107)⟩,⟨(R u63 Z1566 63),(R (R Z4985 u78 78) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2242,Z5665,Z2242,Z2242⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6756,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),Z4340,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1734,(R (R Z5111 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2459,Z6012,Z2459,Z2459⟩,⟨Z3428,Z6926,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z7169,Z141⟩,⟨Z1123,(R (R Z4744 u76 76) u78 78),Z1123,Z1123⟩,⟨Z1927,(R Z5325 u90 90),Z1927,Z1927⟩,⟨Z2761,Z6370,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z3863,Z7572,(R u7 Z344 7)⟩,⟨Z1370,(R (R Z4889 u76 76) u114 114),Z1370,Z1370⟩,⟨Z2074,(R Z5495 u114 114),Z2074,Z2074⟩,⟨(R u121 Z2952 121),Z6577,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,(R (R Z4147 u20 20) u84 84),Z7785,Z623⟩,⟨(R Z1604 u127 127),(R Z5034 u78 78),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2271 107),(R Z5739 u114 114),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u63 Z3228 63),Z6834,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z887 u20 20),Z4413,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5134 u20 20) u84 84),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z6995 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,Z7261,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,(R Z5361 u90 90),Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z6425,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,Z7620,(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4917 u20 20) u78 78) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5540,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6654,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4199,Z7845,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1642 80),(R (R Z5068 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5838 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z6859,Z3322,Z3322⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4515,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1837,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1837,Z1837⟩,⟨Z2585,Z6136,Z2585,Z2585⟩,⟨Z3531,Z7039,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37269 ok37269)
