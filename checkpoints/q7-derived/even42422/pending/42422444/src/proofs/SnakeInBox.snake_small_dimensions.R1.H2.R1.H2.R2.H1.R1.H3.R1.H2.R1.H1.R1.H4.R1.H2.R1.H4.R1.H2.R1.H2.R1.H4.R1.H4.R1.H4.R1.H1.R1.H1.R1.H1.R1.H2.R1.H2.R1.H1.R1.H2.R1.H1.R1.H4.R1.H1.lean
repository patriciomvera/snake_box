import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 868404) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1008906379203444790) (lf 5973286983) (lf 5973286983)) (node (lf 7047274537) (lf 828750302298767380) (lf 7047274537) (lf 7047274537))) (node (node (lf 79174032212100) (lf 10470121500) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 954875279644983372) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 6494019616045590200356) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 94566456066059) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1117009263874179112) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 972888582535184458) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 1035951068926492768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672815) (lf 900825483422728244) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 8191246156226359771144) (lf 6510288929) (lf 6510288929)) (lf 3457321))) (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 123158187999296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 918839885556187200) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609034) (lf 8560036929110215540756) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644405983100600336) (lf 8265123246295321624660) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1008906378532012043) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1008900880973856812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 7305577260705321746440) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 103914654638221) (lf 136347898544139) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 112157300195380) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 7969660049559096819724) (lf 7181459523) (lf 7181459523)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 13691076684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 1035933475868033088) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960551) (lf 7010456384819777716246) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980775231620) (lf 1106046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 94565113888808) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 9150593986731289870426) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956185305) (lf 8781559997477323096102) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 105562176995392) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 900814490588217388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 6272640657369000624136) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277077)) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7969732107153134878732) (lf 61029942616135) (lf 61029942616135)) (lf 3195205))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 136354475212896) (lf 57727649128485) (lf 57727649128485)) (node (lf 129757137707210) (lf 8265123239698251857992) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449976881) (lf 8191210137324945391642) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302667) (lf 105562176487464) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 100062672109608) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054487) (lf 1117019159881777254) (lf 14967054487) (lf 14967054487)) (node (lf 1941725) (lf 891809487940780080) (lf 1941725) (lf 1941725))) (node (node (lf 1252030384766599174) (lf 112158642372619) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12013887643) (lf 9150566939844758159404) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701855) (lf 8560081958509419560968) (lf 69825498701855) (lf 69825498701855)) (lf 3440925)) (node (node (lf 10625612834976808796176) (lf 112161729380396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 972878683977744396) (lf 131407143526599) (lf 131407143526599)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 109963377180726) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 1035927978309894198) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 8191075026037589147668) (lf 8121032777) (lf 8121032777))) (node (node (lf 109960827576454) (lf 11543085067) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 7527091322972686172188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 123154362794036) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 1117012562409111592) (lf 12282388643) (lf 12282388643)) (node (lf 1549291054346960968) (lf 828739306377019400) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260675) (lf 891817184522174526) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 105560230330420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345490593) (lf 5534689831825006821388) (lf 141302345490593) (lf 141302345490593)) (lf 3375405))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 12885934144) (lf 29140078370853) (lf 29140078370853)) (node (lf 127556839325832) (lf 954868681233039424) (lf 127556839325832) (lf 127556839325832)) (node (lf 109412288176132714901618730) (lf 7453277320681902964756) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 81000834017453136196747268) (lf 15033171975) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 9150566931048665137180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 981901275455766612) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 101166210383910) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 7527091331768779194412) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 6493947543058389352456) (lf 50033349713947) (lf 50033349713947)) (lf 3260685)) (node (node (lf 8117414157133615939732) (lf 10469408796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744825) (lf 1008922871206674484) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859747) (lf 6272586616372495335436) (lf 1859747) (lf 1859747)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 123159530176596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 7822338331533634011208) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735119) (lf 828753600967917590) (lf 8523735119) (lf 8523735119))) (node (node (lf 385041) (lf 918820090991050763) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 112155286732840) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1035947769519194202) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315186360) (lf 8560081977201117233194) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981059645083369476) (lf 1008916274136809479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 7305658325498614562824) (lf 14832853197) (lf 14832853197)) (lf 3227927)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 136347495776308) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331913224) (lf 15436071014) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062970472097464460) (lf 9150593976835685220424) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 893033) (lf 828759099197227040) (lf 893033) (lf 893033))) (node (node (lf 1433735) (lf 136347495235595) (lf 1433735) (lf 1433735)) (node (lf 3288703017) (lf 918844280247222312) (lf 3288703017) (lf 3288703017)) (node (lf 14967005383) (lf 666609718516678668) (lf 14967005383) (lf 14967005383)) (node (lf 69826975227999) (lf 8781623053369664536624) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224791) (lf 1008926169741606923) (lf 12282224791) (lf 12282224791)) (node (lf 103366039781530) (lf 1008900882987483180) (lf 103366039781530) (lf 103366039781530)) (node (lf 12913153249393756454942) (lf 891813890416492552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178785)) (node (node (lf 106113677910173) (lf 126455380754476) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 918834387998048310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 7453376395475658784780) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 7527172407557188288576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 6272631656766815633428) (lf 16712016103) (lf 16712016103))) (node (node (lf 352267) (lf 425995) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 819740901202378780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 647241) (lf 9150593979034708475980) (lf 647241) (lf 647241)) (node (lf 1859763) (lf 8560081973902582349860) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 136347495333899) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703204) (lf 123153758814248) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564368585) (lf 5682263782215928414216) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1044943972181000260) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 123154631475296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 981894675969933364) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764448) (lf 6124985642184786214924) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 126457259802696) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 8486484164185122619456) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 891813891221798932) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1116978477548781596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1008922873220038740) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 999900283486847014) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 819749698637578284) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388194831515674) (lf 7305631303900850290696) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211535)) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 116556688949300) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906660517) (lf 7969687071156861091852) (lf 15906660517) (lf 15906660517)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 14228111444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315497035) (lf 918844282260521032) (lf 7315497035) (lf 7315497035)) (node (lf 69826438324303) (lf 891795194289618966) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 1035913685531148316) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 126450682724392) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708308) (lf 1035951066711900256) (lf 118761551708308) (lf 118761551708308)) (node (lf 1040507) (lf 8781541985277836836906) (lf 1040507) (lf 1040507))) (node (node (lf 954848892909928580) (lf 1117002667811340360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 918828890439909420) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 8781397851398063046664) (lf 15101304989) (lf 15101304989)) (lf 3162395)) (node (node (lf 12819095707) (lf 15033172008) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8265006136212335362102) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 7453250294686092181516) (lf 131407277777123) (lf 131407277777123)) (lf 3293511))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 819740897712603164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647239) (lf 1117002666804592712) (lf 647239) (lf 647239)) (node (lf 958563) (lf 891800691847757856) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 94561490010123) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 109958276907048) (lf 4362477585) (lf 4362477585)) (node (lf 16577519767) (lf 101166210785318) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902529086) (lf 1071961177267748926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590831888008332066826) (lf 119853881704459) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548445) (lf 94566456573996) (lf 1548445) (lf 1548445)) (node (lf 15101321423) (lf 7305766411889671651336) (lf 15101321423) (lf 15101321423)) (lf 3326241)) (node (node (lf 123708011454621) (lf 12214255668) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893165251) (lf 954863183674900534) (lf 13893165251) (lf 13893165251)) (node (lf 9076870068535266394278) (lf 6272586620770541846548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 7047028745) (lf 8043699256020504772672) (lf 7047028745) (lf 7047028745)) (node (lf 136355080093896) (lf 6494001592850987663380) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1400971) (lf 13422878792) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 7527172387765978988572) (lf 95119232770189) (lf 95119232770189)) (node (lf 794701) (lf 1035940072937799756) (lf 794701) (lf 794701)) (node (lf 958549) (lf 8781695104366632828964) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 864791193073483830) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 819749693805723692) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 6493920521460625080328) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 103914654638235) (lf 136347495776267) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 109959619084340) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 116561923440716) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1008911876761583680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941709) (lf 909808493555908628) (lf 1941709) (lf 1941709))) (node (node (lf 6346382602072256233604) (lf 16643981319) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 918828887084204072) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 116556689129556) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 972868784883269670) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190509587) (lf 1035933476472012864) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1117012562409111604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15571108004) (lf 7305631306099873546252) (lf 15571108004) (lf 15571108004)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167947789) (lf 8265096218100487585864) (lf 5167947789) (lf 5167947789)) (node (lf 16040706222) (lf 7969714100451206758426) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187975) (lf 85770362912779) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 918834384642424872) (lf 16040452263) (lf 16040452263)) (node (lf 14564352199) (lf 123153758896224) (lf 14564352199) (lf 14564352199)) (node (lf 208915397509228) (lf 999900284157935664) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 116558702747780) (lf 981896874993221643) (lf 116558702747780) (lf 116558702747780)) (node (lf 12684976283) (lf 954857687458938924) (lf 12684976283) (lf 12684976283)) (node (lf 8265136760400524181660) (lf 828759097586614280) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293467)) (node (node (lf 14966841503) (lf 1032232) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 900819988146356278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266635) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 1035913683047612444) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 94565113888775) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 1117004865827602472) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108004269683425430) (lf 1071984262918291560) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249018049) (lf 127555697705028) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 981884780365135924) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 999873890375729160) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 1008911880453079196) (lf 14227767348) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 981884781439172662) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 6051252713483388846100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 16643981364) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 9150593966940080570422) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 720657308803399700) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900799099506311300) (lf 1105960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 774704904928591900) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8265123241897275113548) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7969759141945038684196) (lf 811059) (lf 811059))) (node (node (lf 139273) (lf 105562176487476) (lf 139273) (lf 139273)) (node (lf 3691421747) (lf 1008926169741606952) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 6124949611188743929864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 1044946176573243466) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 123154362876000) (lf 1286173) (lf 1286173)) (node (lf 69823216672799) (lf 918839882200645684) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315872) (lf 8560181037701221892104) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162411))) (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 8043735284817523802176) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261609002) (lf 6494019607249497178132) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000833945388945089052676) (lf 14228217940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 954848890023739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8486484175180238897236) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7305703377987562766374) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 94565113954348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 675614715459846152) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178765)) (node (node (lf 121506840682637) (lf 136348771008632) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 1117004865827602484) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459491) (lf 8191020978444014092300) (lf 7181459491) (lf 7181459491)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 136353133035596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 1116998268758081600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735147) (lf 7305604289999667413014) (lf 8523735147) (lf 8523735147))) (node (node (lf 139275) (lf 1032203) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1116987273641295912) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623764) (lf 1008926171754922074) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185273) (lf 8781695105466144456742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 105561572507659) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 900814491930394668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 6494001586253917896712) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326229)) (node (node (lf 6375596055) (lf 426024) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 123153758814260) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 8560027917512914272268) (lf 61029942616103) (lf 61029942616103)) (lf 3227973))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 15033417824) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960038027404) (lf 981894677043822664) (lf 120960038027404) (lf 120960038027404)) (node (lf 909417) (lf 891797393312874522) (lf 909417) (lf 909417))) (node (node (lf 1433739) (lf 126453166161960) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 981890277923356712) (lf 3288719401) (lf 3288719401)) (node (lf 16577667271) (lf 136347898544234) (lf 16577667271) (lf 16577667271)) (node (lf 1941693) (lf 972874282441408560) (lf 1941693) (lf 1941693))) (node (node (lf 1252030385236402182) (lf 116555346771979) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 104466222563498) (lf 8486511174787770613804) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825364451407) (lf 8781442887394336833544) (lf 69825364451407) (lf 69825364451407)) (lf 3473693)) (node (node (lf 10625756950164884652048) (lf 116559775957036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027628456416746422278) (lf 8486421108292781178934) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 1044936278015803404) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 112162400469046) (lf 3422871587) (lf 3422871587)) (node (lf 5973286981) (lf 1116992771199942710) (lf 5973286981) (lf 5973286981)) (node (lf 8121032745) (lf 8560009907512451268628) (lf 8121032745) (lf 8121032745))) (node (node (lf 1138699) (lf 11543863340) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 8043600157037493141532) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 981896877409255500) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7305703376888051138596) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 123154631229492) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486494280) (lf 7305541231908302716936) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3318163) (lf 7453376422963449479230) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 123153758814215) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 105561572507700) (lf 12953575607) (lf 12953575607)) (node (lf 123709890961569) (lf 5682263784414951669772) (lf 123709890961569) (lf 123709890961569)) (lf 3391789))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 112163608428616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874296258696) (lf 9150539929242110165056) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 7969786154746709934100) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 1008892085552283676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 8486511196778003169364) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 891813892429758502) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 100064618856502) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8043600165833586163756) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002698) (lf 7305604282303086018568) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 100066027552796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691323553) (lf 1035944469373550644) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 693631312992616460) (lf 15504007363) (lf 15504007363)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 126458065109076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 8043699260418551283784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523735087) (lf 828759098526138390) (lf 8523735087) (lf 8523735087))) (node (node (lf 647185) (lf 954848888546885643) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 116553870114856) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 1117012562409242714) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315055288) (lf 1044936280029069354) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670547) (lf 1008916274136809483) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 8486421102795223040044) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 7453232278088559411208) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 12819112095) (lf 13690830888) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8456585268) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 7453232280287582666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 16643981418) (lf 1400875) (lf 1400875)) (node (lf 129757137707148) (lf 1008916276150272072) (lf 129757137707148) (lf 129757137707148)) (node (lf 860209) (lf 101165807730720) (lf 860209) (lf 860209))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 954873077803057192) (lf 4362477613) (lf 4362477613)) (node (lf 14161600663) (lf 666609718919331852) (lf 14161600663) (lf 14161600663)) (node (lf 69826975096895) (lf 8781695110963702595632) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 819742003734659206) (lf 1035947770391609434) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465551409306) (lf 1035922479409578028) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357932668928030) (lf 972878683709308936) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211553)) (node (node (lf 123705863954589) (lf 11543593004) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512067) (lf 8043735279319965663286) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 8191264172823892541452) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 12214681654) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 900825485704495168) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865))) (node (node (lf 614411) (lf 1138740) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7822284264148849655836) (lf 97318390292645) (lf 97318390292645)) (node (lf 794703) (lf 1008918475173527628) (lf 794703) (lf 794703)) (node (lf 1728691) (lf 8781442902787499622436) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 136348770959412) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 126450951569448) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885013) (lf 5903624711100845686792) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 999917870841004100) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 126453166194790) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292319) (lf 1008916274136809524) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564941984) (lf 6272559594774731063308) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 13422641224) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 981890278997311552) (lf 58829979623499) (lf 58829979623499)) (node (lf 893005) (lf 1044936278552674324) (lf 893005) (lf 893005))) (node (node (lf 112710479093893) (lf 1106026) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 85770363551772) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 1035944469642133588) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 1044936279760633894) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 981890277923356679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 6125057697579801018376) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 2214846491) (lf 116558702215196) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 1008926169741606964) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709669) (lf 6272613637970259607564) (lf 15906709669) (lf 15906709669)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996941) (lf 9150503904843137646664) (lf 5167996941) (lf 5167996941)) (node (lf 16040902862) (lf 6272613645666841002010) (lf 16040902862) (lf 16040902862))) (node (node (lf 647215) (lf 85770967531548) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 120960574963860) (lf 9150621011627589025888) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007723) (lf 8781695107665167712298) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747794) (lf 1117002668079775816) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 8043735273822407524396) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 6494019600652427411464) (lf 14832804045) (lf 14832804045)) (lf 3195163)) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 7527172402059630149686) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 7969759128750899150860) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783114616842) (lf 918820090991149084) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 778319) (lf 109959619362888) (lf 778319) (lf 778319)) (node (lf 958547) (lf 972865486348386336) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581133446) (lf 864785690750451719) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 981896874993221672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621060294) (lf 101166210834470) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 14093884496544902398014) (lf 108863999754308) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404368998033136959498) (lf 1117012562409111559) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 1116987274044571692) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 8781505937789120135176) (lf 14967070927) (lf 14967070927)) (lf 3195173)) (node (node (lf 123708011454609) (lf 12885426228) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503777987) (lf 954863185017077814) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 693635711039127572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 8265060184905422045248) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 828753600833699860) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1663115) (lf 13691314252) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 8265060165114212745244) (lf 130303739125925) (lf 130303739125925)) (node (lf 630801) (lf 1117004865827848268) (lf 630801) (lf 630801)) (node (lf 958517) (lf 828755801064947750) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 900819990092513334) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 900814488306352172) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 828743704423596040) (lf 123709622493385) (lf 123709622493385)) (lf 3227913)) (node (node (lf 86322065875085) (lf 136348770959466) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 954875276826345524) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 666609715228344332) (lf 7181492323) (lf 7181492323)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 9150593972437638709312) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941677) (lf 8560181044298291658772) (lf 1941677) (lf 1941677))) (node (node (lf 7526974222789667537028) (lf 16644104312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 954857684640038952) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1117009264277127252) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 7453376409769309945894) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 1035933476740448320) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322647) (lf 7527172396562072010796) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867210) (lf 7305649318299359805448) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 2080595991) (lf 10469851164) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 119855223881780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15839543460) (lf 7453205258689818394636) (lf 15839543460) (lf 15839543460)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 14630764634) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124496039062568972) (lf 8486457146985404858440) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407076245678) (lf 6493992588950267789338) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 3489988619) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 981884780365135912) (lf 16040583343) (lf 16040583343)) (node (lf 14564352151) (lf 1117015861346893920) (lf 14564352151) (lf 14564352151)) (node (lf 2105581) (lf 1044936280431722544) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1008918473160097803) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 8265123224305089069100) (lf 12819259563) (lf 12819259563)) (node (lf 1826911) (lf 792708305771692040) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 11543150636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953832472922519257092) (lf 900819989488533558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 101164465553420) (lf 131407277777063) (lf 131407277777063)) (lf 3293515))) (node (node (node (lf 9740205152082650513412) (lf 123154362793995) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452195) (lf 85769020833820) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 8486457149184428113996) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 94565113888779) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 1008922871206674472) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568620961942) (lf 5460866824533992112136) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17248821441) (lf 130854232637508) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698127515) (lf 119855828156506) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 1008906378532012084) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338137) (lf 1044909887320522760) (lf 6510338137) (lf 6510338137)) (lf 3309863)) (node (node (lf 8265006124671624773776) (lf 14630469684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528773) (lf 9150566945342316298294) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 6125039689778361270292) (lf 1908841) (lf 1908841)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1032244) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 1008906380545622070) (lf 4899528713) (lf 4899528713)) (node (lf 66527500754985) (lf 7305631310497920057364) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900799099506311300) (lf 327691) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 819740897712701468) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8486484170782192386124) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 8560054952304818077732) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 105557411659787) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1035947767908483112) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 1071975470918910040) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 123152416636939) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 981890277923356724) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490649) (lf 8781541966586139164680) (lf 141302345490649) (lf 141302345490649)) (lf 3195179))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 29139809902627) (lf 12885770304) (lf 29139809902627) (lf 29139809902627)) (node (lf 127557845983430) (lf 8265096213702441074752) (lf 127557845983430) (lf 127557845983430)) (node (lf 109412288176133265261412394) (lf 7453250299084138692628) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81000834017446539126980612) (lf 14630838362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 9150539909450900865052) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 981901274113589332) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8560081975002093977638) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1035927979182309430) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 94566456131628) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 6936696433977169445004) (lf 10469310492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 112158642372660) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 8559955859918876213260) (lf 1892579) (lf 1892579)) (lf 3473719))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 13691240524) (lf 100617059360931) (lf 100617059360931)) (node (lf 927853687049044106) (lf 105561572851776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 8191048005539336503318) (lf 8523735143) (lf 8523735143))) (node (node (lf 139271) (lf 774704907143184412) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 100059182432296) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1035947768177016922) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 7305703380186586021930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836931262867980292) (lf 918844280247222279) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 7822338316140471222316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 828753600028393480) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 6375858207) (lf 12214255656) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 126450951569460) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 6494001588452941152268) (lf 57731273252903) (lf 57731273252903)) (lf 3260741))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 15435907174) (lf 57727649128457) (lf 57727649128457)) (node (lf 129756131049612) (lf 9150566955237920948296) (lf 129756131049612) (lf 129756131049612)) (node (lf 7449944113) (lf 828752502127362080) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695883) (lf 7113867275) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 1008911876090232872) (lf 4362477615) (lf 4362477615)) (node (lf 14564253847) (lf 747672312786239496) (lf 14564253847) (lf 14564253847)) (node (lf 1810621) (lf 7453376415266868084784) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856606773254) (lf 1117009263874179083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222563482) (lf 1008900881645305900) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825364451359) (lf 855785093397463048) (lf 69825364451359) (lf 69825364451359)) (lf 3490077)) (node (node (lf 87046201075363972919820304) (lf 119858310889516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 918834386655871030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7453340366678639755276) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (node (lf 7047028805) (lf 100064014712886) (lf 7047028805) (lf 7047028805)) (node (lf 7047028777) (lf 8781370836397368541204) (lf 7047028777) (lf 7047028777))) (node (node (lf 106507) (lf 425991) (lf 106507) (lf 106507)) (node (lf 11068532859376786292748) (lf 8264961085922410414108) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 8486511192379956658252) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7453277329477995986980) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 7113965579) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 123152416636968) (lf 1466531) (lf 1466531)) (node (lf 1549304248956297288) (lf 8559919828922833928200) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3350935) (lf 972886377069330500) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 123154363039840) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575599) (lf 918844280247222324) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441441) (lf 5903624713299868942348) (lf 141302345441441) (lf 141302345441441)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 116561655005256) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874296258696) (lf 954868682575216704) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 893035) (lf 8781442893991406600212) (lf 893035) (lf 893035))) (node (node (lf 112710479126669) (lf 15033171979) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1035913683316555804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 1008922871877861460) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 909828290939273254) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 100064014286859) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002650) (lf 6493974564656153624584) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744817) (lf 116555346772020) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 14227947604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1044936278686892054) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 981870486713761803) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 119852807651368) (lf 12819243183) (lf 12819243183)) (node (lf 120960776315090) (lf 119855224012890) (lf 120960776315090) (lf 120960776315090)) (node (lf 1121531562716496056) (lf 1071957877793341482) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 117108525670533) (lf 1035937874518523976) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 918828889097732140) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 7969741112153366380552) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 14966595743) (lf 14227767336) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 136347898544180) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8560036924712169029644) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 1032298) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 1035937872572366920) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479536) (lf 909828290536620064) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1433759) (lf 9060728872) (lf 1433759) (lf 1433759)) (node (lf 4362477609) (lf 1008916274136809512) (lf 4362477609) (lf 4362477609)) (node (lf 16577716423) (lf 720657312494387220) (lf 16577716423) (lf 16577716423)) (node (lf 69826438225983) (lf 891817192172601406) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 119853881704455) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 1035922480751755308) (lf 1581245) (lf 1581245)) (node (lf 15101321435) (lf 1044936277747367944) (lf 15101321435) (lf 15101321435)) (lf 3244321)) (node (node (lf 106113677893777) (lf 136350985551916) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 135805189808295) (lf 8781559983183671934988) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 900825487046672448) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 828752501322055700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8043645193033766928412) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510190665) (lf 1035940071595622476) (lf 6510190665) (lf 6510190665)) (node (lf 135255098540210) (lf 972878685588357156) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 9060728884) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 136347495776296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 6051198663690790535176) (lf 15101272265) (lf 15101272265)) (node (lf 3383707) (lf 8781560015069509140550) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144030826654) (lf 109958276907060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564909216) (lf 6493920523659648335884) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 136352864600136) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607107) (lf 9150566950839874437184) (lf 58829979607107) (lf 58829979607107)) (node (lf 892973) (lf 1071957876316946452) (lf 892973) (lf 892973))) (node (node (lf 112711552835717) (lf 868363) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1035944470984310868) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 1071957877524906022) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 1008911878707740736) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 8043645201829859950636) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 6272631650169745866760) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1035947767908483124) (lf 106115288670369) (lf 106115288670369)) (node (lf 15839592674) (lf 828750301761896460) (lf 15839592674) (lf 15839592674)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 918844283602698312) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 720660607338283034) (lf 16040902830) (lf 16040902830))) (node (node (lf 81605370723245044590002182) (lf 85769020735499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8456142888) (lf 16040452267) (lf 16040452267)) (node (lf 120960776315028) (lf 1035951068054077536) (lf 120960776315028) (lf 120960776315028)) (node (lf 1007707) (lf 855785096081817648) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 109960223506504) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571321) (lf 8265096202707324796972) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 828755799051681800) (lf 14832803997) (lf 14832803997)) (lf 3244315)) (node (node (lf 12819095703) (lf 868392) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064261315) (lf 8043681236124437119030) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608643239) (lf 8560054939110678544396) (lf 128108608643239) (lf 128108608643239)) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783047434250) (lf 954848888546983964) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 909391) (lf 1117002667207360584) (lf 909391) (lf 909391)) (node (lf 1007735) (lf 999887084515262496) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1008900880973791239) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1008918473160097832) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917878626533526) (lf 972874284790382640) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 14093884496544365527102) (lf 111063023042628) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671595675) (lf 1117012563415990362) (lf 10671595675) (lf 10671595675)) (node (lf 12953559197) (lf 900819985864507444) (lf 12953559197) (lf 12953559197)) (node (lf 14967070879) (lf 891787497708224520) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 864779649745649808) (lf 13422362676) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503843527) (lf 8265123229802647207990) (lf 15503843527) (lf 15503843527)) (node (lf 9076843046387410583718) (lf 7305604288900155785236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 116561118134336) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906183) (lf 8486421113790339317824) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076801099) (lf 747678906567671828) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 13690830859) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8486421093999130017820) (lf 103915460059277) (lf 103915460059277)) (node (lf 794697) (lf 112158642618444) (lf 794697) (lf 794697)) (node (lf 2023543) (lf 7305676356389798494246) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 918834384642424843) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 918828887084269612) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 7010429355525432049672) (lf 136904298930389) (lf 136904298930389)) (lf 3260681)) (node (node (lf 121506572230805) (lf 8456585227) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 981896874993221684) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 7305577262904345001996) (lf 6913024067) (lf 6913024067)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1008911878103760960) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 8781623037976501747732) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 16643981323) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 981879282806915112) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8486511200076538052698) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 7969885243834116915238) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465157) (lf 105560230330379) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 8043681230626878980140) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867162) (lf 8560027915313891016712) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 1035951066443415604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15839592612) (lf 7969714092754625363980) (lf 15839592612) (lf 15839592612)) (lf 3547567))) (node (node (node (lf 738671712145571973) (lf 3391869) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57727112241161) (lf 126458870415456) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 954873079279550536) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 828753601236353050) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 100064618266664) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1008906378532012072) (lf 1450033) (lf 1450033)) (node (lf 14967054535) (lf 1117019159479009382) (lf 14967054535) (lf 14967054535)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 1035940073810214988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819259547) (lf 8486484153190006341676) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701915) (lf 7305703361494888349704) (lf 69825498701915) (lf 69825498701915)) (lf 3375389)) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 7822338321638029361206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288199) (lf 891813890684928012) (lf 135805324288199) (lf 135805324288199)) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 10470088732) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 783720904639398026) (lf 1116978477548240924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 954875278302806092) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8560036937906308562980) (lf 1007699) (lf 1007699))) (node (node (lf 139277) (lf 1116987273641295883) (lf 139277) (lf 139277)) (node (lf 105564995960976) (lf 1035944469373550632) (lf 105564995960976) (lf 105564995960976)) (node (lf 1108007568218308758) (lf 5682227753418909384712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303889002688) (lf 1044943977549987910) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10671579283) (lf 119855223881739) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 1035927976698888244) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018337) (lf 7453376393276635529224) (lf 53332690018337) (lf 53332690018337)) (lf 3326247)) (node (node (lf 1008911880453079184) (lf 15033172020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 981884782781349942) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 6272613642368306118676) (lf 8121032807) (lf 8121032807)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 105565330604086) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964745) (lf 1035927976967716918) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 7969714097152671875092) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 109960357789828) (lf 1138728) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 7379517370382741323804) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 981896876067078220) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 828759099465662500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270353) (lf 119852807651339) (lf 270353) (lf 270353)) (node (lf 1499315) (lf 119853881704488) (lf 1499315) (lf 1499315)) (node (lf 66526963769417) (lf 6493884492663606050824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1071984267011932264) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 1117015860944044039) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719620923834398) (lf 1008911876090232884) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179297) (lf 8781695088973470040072) (lf 123710025179297) (lf 123710025179297)) (lf 3309867))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 136352327729216) (lf 29140078338083) (lf 29140078338083)) (node (lf 118760746303624) (lf 8486457142587358347328) (lf 118760746303624) (lf 118760746303624)) (node (lf 109412288167125515646877738) (lf 828759098391920660) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81000834017453136398098442) (lf 14630469643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6936768500368374268044) (lf 981870487788011548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586627) (lf 9150566961834990714964) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 855785095410728998) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 100062672109579) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 7379517379178834346028) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 94568469331996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 981901273039798324) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859779) (lf 8781316788803793485836) (lf 1859779) (lf 1859779)) (lf 3162431))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 1116998269160849472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449927727) (lf 6493992586751244533782) (lf 7449927727) (lf 7449927727))) (node (node (lf 253969) (lf 85770967089180) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 109955995041832) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 9150621008329054142554) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153058410315186392) (lf 7969786166841337839658) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182981046450943836164) (lf 918844284475113544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 8043699245025388494892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 747672309497905160) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 10805829787) (lf 12885426216) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 126452293746740) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 828753600296828940) (lf 65428391780423) (lf 65428391780423)) (lf 3342661))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 10920940892388331929636) (lf 136354877866086) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970472097464460) (lf 1008916274808094792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909361) (lf 828753601639006240) (lf 909361) (lf 909361))) (node (node (lf 1302663) (lf 9329000488) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1116998268757737512) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577667223) (lf 891787500862357512) (lf 16577667223) (lf 16577667223)) (node (lf 140753327849660) (lf 8560262124484747264048) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 12282159251) (lf 116556688949259) (lf 12282159251) (lf 12282159251)) (node (lf 104466222497946) (lf 9150593961442522431532) (lf 104466222497946) (lf 104466222497946)) (node (lf 12913288357932669026382) (lf 101164197117960) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3522845)) (node (node (lf 10625756967207516225552) (lf 123156845821996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106405347334) (lf 9150503894947532996662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941383) (lf 891789696731480076) (lf 135805726941383) (lf 135805726941383)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3211615) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 119858981978166) (lf 3422904355) (lf 3422904355)) (node (lf 4899512329) (lf 1116992771602710582) (lf 4899512329) (lf 4899512329)) (node (lf 66527500509225) (lf 6125057704176870785044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 221195) (lf 1105972) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 8486322014807327686684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071978770998051014) (lf 1008918473831350348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 7969786163542802956324) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 136348502523956) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1117015860944044072) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 5534689829625983565832) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 999907975236206660) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 123153758814219) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575583) (lf 954873077803057204) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 6051198665889813790732) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 123158724870216) (lf 11611185285) (lf 11611185285)) (node (lf 127557845983368) (lf 8265123235300205346880) (lf 127557845983368) (lf 127557845983368)) (node (lf 7315742797) (lf 101165002424340) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1035913684658733084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 972878685722574886) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 819749697295401004) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844702937114) (lf 828750301493461000) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 109961632350236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744801) (lf 1117009263874179124) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638225061) (lf 7453178237092054122508) (lf 15638225061) (lf 15638225061)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 136353669906516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5167996997) (lf 8486421118188385828936) (lf 5167996997) (lf 5167996997)) (node (lf 61030076833839) (lf 8191210135125922136086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 1008892084880637963) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 123151745187880) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217428) (lf 1117012562812010586) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058409375531192) (lf 7453376411968333201450) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85771907383428) (lf 1035937874786959432) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 9150503889449974857772) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 8560036922513145774088) (lf 15101305037) (lf 15101305037)) (lf 3326231)) (node (node (lf 10671579287) (lf 14630469672) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 8043645207327418089526) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 828755799320117260) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260743))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 16644030584) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 647243) (lf 1035937873914544200) (lf 647243) (lf 647243)) (node (lf 974965) (lf 972878685319921696) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 8456044555) (lf 1695903) (lf 1695903)) (node (lf 3288670225) (lf 1035937872303685672) (lf 3288670225) (lf 3288670225)) (node (lf 14966907031) (lf 792714906532446228) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902529118) (lf 1044939579503476798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10404098780955983101962) (lf 119855827992666) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1548461) (lf 1116987273641803820) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 1071957875511640072) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 123705863938193) (lf 11543756844) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794375) (lf 8486457137089800208438) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 8781695091172493295628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 12214845494) (lf 15235063971) (lf 15235063971)) (node (lf 5973286921) (lf 7822338327135587500096) (lf 5973286921) (lf 5973286921)) (node (lf 16712016073) (lf 7453223277486374420500) (lf 16712016073) (lf 16712016073))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 864776897476165660) (lf 130304007577771) (lf 130304007577771)) (node (lf 630857) (lf 9150621000632472748108) (lf 630857) (lf 630857)) (node (lf 991349) (lf 1044936279626416164) (lf 991349) (lf 991349))) (node (node (lf 792721505079361672) (lf 8456142859) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387172460461588500) (lf 8456585256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 6124985639985762959368) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 8781695132953935151192) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 126453166358630) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1117002666804314164) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691488) (lf 828743704692031500) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 13422805064) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 8486511185782886891584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 891794094777991188) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 1138794) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 819749693805658152) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1117009263874359380) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 891803990382641190) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 1008911876090232843) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 864785693569187884) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 119853881704500) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757943185572) (lf 720652910756888588) (lf 129757943185572) (lf 129757943185572)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 14630600794) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315497029) (lf 8043735289215570313288) (lf 7315497029) (lf 7315497029)) (node (lf 131407076245678) (lf 7305631313796454940698) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 900819985864507432) (lf 12819226791) (lf 12819226791)) (node (lf 14967054547) (lf 1117015860944126048) (lf 14967054547) (lf 14967054547)) (node (lf 1007725) (lf 972878686393663536) (lf 1007725) (lf 1007725))) (node (node (lf 954848892909928580) (lf 109959619084299) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341467) (lf 954857686116761644) (lf 12819341467) (lf 12819341467)) (node (lf 14832738461) (lf 7305676339897124077576) (lf 14832738461) (lf 14832738461)) (lf 3277083)) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 7969786150348663422988) (lf 135805726957799) (lf 135805726957799)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 9060024331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 981870486713860124) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 112157300195368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621060246) (lf 1044931878425788464) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17249018081) (lf 118759604551748) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 1117012562409111563) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 918834384642424884) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 972852292208853000) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)) (node (node (lf 1008894837821505680) (lf 13690830900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486430125394151096454) (lf 8486484158687564480566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 7969687075554907602964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 119859653066816) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 918839884214009920) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076604459) (lf 7305658332095684329492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 918820093004709916) (lf 130303739125901) (lf 130303739125901)) (node (lf 598033) (lf 1117004866230616140) (lf 598033) (lf 598033)) (node (lf 8523817079) (lf 8781415882289246978086) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 981879282806980652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 666607516205088776) (lf 136903762026697) (lf 136903762026697)) (lf 3293449)) (node (node (lf 88521223348365) (lf 136348502573176) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 1008918473160097844) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 126457528238156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1035933474525855808) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 8781695095570539806740) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1008900880973791272) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1008926170412744794) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 8781541983078813581350) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46731190509573) (lf 1116998269764829248) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 8265042159511796252716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253801626) (lf 8781388844198808289288) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 6375596059) (lf 10470015004) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 123152416636980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 15033253984) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 954873080621727816) (lf 130305886871693) (lf 130305886871693)) (node (lf 909421) (lf 972878684917268506) (lf 909421) (lf 909421))) (node (node (lf 1695889) (lf 100059182333963) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 1035927976698888232) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577716441) (lf 126452293779558) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 7305766433879904206896) (lf 2105533) (lf 2105533))) (node (node (lf 1252017190627065862) (lf 112157300195339) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819194011) (lf 981879283881033772) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 7969786148149640167432) (lf 69825498701903) (lf 69825498701903)) (lf 3391773)) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868503918762827780) (lf 8043699250522946633782) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 128108608413863) (lf 909828289194442764) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 110510650499205) (lf 10469212171) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 6715389547731715719196) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 8781397866791225835556) (lf 1007667) (lf 1007667))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 116555346772008) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 5903588682303826657288) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956063) (lf 100064014286900) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338081) (lf 7969885227341442498568) (lf 6510338081) (lf 6510338081)) (lf 3408169)) (node (node (lf 1008911880453062800) (lf 15435874356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 40136939708425) (lf 8486511180285328752694) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 6493974571253223391252) (lf 7047274569) (lf 7047274569)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p34902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a225c09b0895428603682cb01e5427e38c88590f820f6a84ec40f0941424e0de808f2125426e06f909981e20bea84bc48d212b0b6432c477b86361dea849c11f21230c6c80e508f81aa1cbc42b908d8f7e0f6a845c03d0149422606f82fca10b11bc03083c72109421e0309085880a0f92841c061080a0f9a840c4870cb141fe16a8658a0fb002403b47398e72035283dc27f05f5057e030815ea0f3036c07682faa0ef0c6412450758e361f92383c0610e0d41ce38583e6a0e31cbc06a4fd19fa208fa420c85f10821a1a837c05b029d41b60308255008201d2835c0ef01da1962834c0ff04b20adc3bd441380c2010c2098076a0cf06c406d80ed0dda0e241cb82fc9fc703bc07685db0cb91dee0309007102a1dec11e8013000e3f8a803c0610e3e1d34803506580c2058a3d5c8330f553fb606a8fed03cd418e06d80ed05f9418613f82f69fe3006406a8ff10e051e1e40a87868f87211c3e1505f82423f523e9c7af0fa541761d282fca0b7067c7ba47758eea035282cc0590532415e10982308e631cc406a4ff984223fe282ac06101ee028403b90538e361c9a7e4c06d1f9109be048826ea0a3099c3c08850a0631a5c818504f85ce0e82826c06101fe06d40f0815d2097400c3b650498c221b22823c06900a63eea822c11505f9410e3f487af0e591cae3c388150e55410616582fca027025408782a1202540fe500903d949a05044dd503b8596092281cc6bb206f1b64425885f10b940d63cc8781907a1e02389c7130fe53f261658fc8903320642c15033844616da818c69f0d7540be436880390be200a816c6110b6d40ae176839a909b213c42647378e6e03523f6c85f0fd940a628784ce90d321ac4348fb28e7b1cf442c87188e1b042c386502785b61962812c21104613f5603581d51fa91e0e42b87829ef701547bd5023841217241214777908e1dda810c76d0e37211c38d501780ca096480b501f80c6057a80ec06302c9406e34d83111f621aea80cc0530105405e01f80748e4b21643924f398d0e1b6479c883e8de71c5437950158d2e1c547d9501380b202e23c2c8590f09402603290089fff06cc0c380d501461dd639788570e451c3604a805101711c2e3e980d50e1a1ce2380c7750ef61c0438587170fa23ffa808c73301a91c1e06a872f0e661c0438387170f9a3ffe7ff8078a01f0f0c06a83e50e66403642387cca0171dec40a87d0a013082411f500780ea00140ae500580a60202800d00101a9400e4238748a0031d24423873282cb035439987070e9205923c8c70b0f213ffe00483e48e8b215c3a24feb80c63faa7fec063008203fc7fdc0751f9b03547e687169ff30b5c036832d04911d5e41987569fbf3f7c3ba4ff7837605727fac8570ee91d4e42c87528f93215c3e44ff381aa1ccc38387cd07c53fc642c87309fdf1da40f14fed9f9a1da27f5c11f1fd3035439987070e92057a7f3c10b01013f96090816a8e971d2c41987789fc7057403a8fe18e8a3f7e42b87169fbb1dac7edc8590e793d7e04d8f5e9fb31c2c3bd4fd790da20a642f88289fab0cbc0b54fd3859a043c17d4fd18ef6035438587369f9f082411e4fcd90ae1cba7e5c06d05ae3f261088248810f01a40434fc780da0b5c108824a907719b4388c71110753f1634f86f11e4b3c9435c4fc3804600dc1184fc18d4a3efe378871590d21c5442dc85b0db13ef608982fa9f7704440404f278d3e3c9a7dcc55309993ede28986ca90a7086c10e86948e271c4c4294fb58d42180c35c4fb38d3e3e9a7d8c84b0f2b217c3ca470f909a1c3c3da839a9f5f1abc37c834b0d953eb63dc839c9f573d8401c4fa98d4e1bca3cfc86b0f3d3e9e36886f29f4b21a443587929ec70c4c3cbc6d91ec61e5a35ec6970d79210e42186868fdf213c3f74801900221ac3ae4fa38fd63e8643588009f3f200443588489f3b07c42cb4f9b86ca0d9c186827c9f33213c3cb4f978aae02b40f781aa9f2b087c16a827c9f270dd43734f9185a209f27c7c5531f1b18e423044a9894a12a41ec80190f7e215c37f4819909a213c40c4f8b8b6a3e2637084cc9f0f1a9c1bd831e9f0b085410983689f070d941b48f818132084c169827c9eff13bc27481329efb01a408980809ef701a421180869ef304940a744fb879613ea7bbc09b09060f2c2254f758242053a7b9c36f06d13dc606d80df0aed3dbe35686cc8f4f215c3d34f6d86e61b9a041c0690222020a7b5c7cf1ed320cc3a545dd87ee174e2e985dd0d293d9e0e685769ecb039407580389ec7213c4304f61842a085c34a4f5f890a112a7aec6ad0d8d3d6e36285229eb304440e481f49eaf12340794f558d121a3c27b4f5382223d460e481f69e9f04447a6c0690101203642b880c83ff153c23541f983fe036c0fc4f4b80d2044c0424f49822a3d1e1da82fc9e8b12843e488570fc13d0e167865a89f7026c241844289eb13ec34584f49e831b641cd885d10be1eca79fc5570dcd3cf636a84330c5e14ac79dc6d910023ce6435885a9e6f1b5431784330c493cd636a86371e670a2c798c6d90f1a20f44314f2f8c7a3cb62a786e69e571b5421985309e5317ac78e4f278d761bc4792c8491e4721ac4344f218262060278fc6970d461af2258c4af096200e278ec21905a2094278dc2eb0c6a0a2a35cc6970d713c6624b849d1921) (ReplayFast.packedGroup 6 0x14405d51578252069a29bc5371e41165606f80dd0cb116462ca86dd0b2145560e7816aa2a71a547b091518b4e00e28a7c1c1063605728a6c4b30a8a15b429d45e781fa012422c80a48bc317842f38694a297155437343cd879e0f3434a51498fa60f8a8a3c1550aaa06aa8a2c4ab0999450e166811507560bda853c115214d3f7e101906d1fbe08f28a0c41f010944fe23987d4a27b01ac0ea80f2a27700cc0a7513987621b9a89bc03d081e116403b90530145429e0e490a6a26b075c0b551339faa007c7a64fef8e8a3fba892c39506e24492898c2cf05f51cd60358734a25f03b40fa512d859a4112895c52502e50a9615286e6a253154c3735127872a44961838368a2470e9416682fca2430e3c0794f5783b23d5a88fc511223b12ac7dc511b8b02128288cc3c307c5445e24690f686770cec19a86949eaf0b6c7ab51158e7e1c9a889c74b0481444683a84a0a21f1164051510d86221e543d9839aa217407c3a58242a2133da400c51078b5e1a52882c5d90cb544063ea87390e2e1f4c8805103882e01f2880c07900120f8a825c57d03c6412c80f50ff8faa3fba87ec4bf028d43ee7c28230a1f3060c0ab50f785b6196a87ac029046143ce7ef8fcea1e31c6c03c50ef86320d32876c3c307c943ae0ea8fe4a1d306ec08f901ea1cf1eec36c42ab891603ca153c2ab0dc60a9a872c7e10941438e7b4901ea1c316040f150c78e3601f285cd003203d42be36c909d8f760e72849c1bf0fa9422e03a8fe11fed421e16d8394a0e301d4837c7170e8a407a834c311063e1e7c3c950558e2a1bba811c0531e99405621090bea01712941eb84c0a00b04848374fff8d6a0d021a3d00302b90cfe19f868d068d3ff680583e48e6701b43994775811a1dd27e8c0651fa11bce36886f2895303e47ff44a7894e12a22eec06f0bb93f1623b90ae8e03019c3804fa9836a3ff2793c103213921ae161909290cf019c81148658da24052431c08d20a9217e3688f2690bb06d4863485980de42e20afc1b502bd215e0da9068909f11c48434847811a422a421c6d11f8920f63688fa880f3018403c407580c201d203dc06100f501de030807680fb018403e46298da618a2312c6d30c49189e36986268c471b4c31146218da61882297c6d50a5d14ae36a852a82df023c0b7423d80ca08f2052c08d014902a604680a884e302441384171811e05c20b9c08f02e50f9603383e4814302340504439812610e21f1c06707c50fa603383e887cf019c1f3424380ca090a11fc065047d0906032824082c3018c0b0416380c6058a0aec06302b910de04984368147023405140a7811a029a18ac69b06290c4e34d8312862f1a6c18b44c78d32131a262c6990989130e34c84c286231a6c1884275812209d235dc6970d751bbe36886ee8a631b54298452d8daa14b235fc6970d7d130634c84c08de31b4437846f58da21bd2139c09104e520ce0359004905b213c4214823909e208a3d1c84f0f45207642f885c8f17217c3c5475f90be1d7a382c8470e091fee42387fa8e7f211c39f47d590ae41c237fc8570dfd1ef642b87d48f771ef43dd479d8f7a1e723c7c7bd0f1d1d9e3de87669037207440d4809903a20223f9c81d0fe51f7e40e87de8ecb20743b24827907a20b2412c83d10491c264358708903f21ac413481790d6207a3d7c7af102d1ffe3d787fe8fd31ebc3f447c78f5e1f1a409c83310251ff641987fc8edf20cc3b7470390b21c0a3e0c8590f811dce42c87728db3219c36c486190ca1b6242ec85d0db1211643186d8907f218436c4687908a1a1a384c83f0d0d006638480188e0b1c1400c47038e06006237fc6ff00313f3e0328fce9fef047c0318ff6a1bb06cc86e503b80da40ea7dbc6ad1f6d3e5604c8f949f2302647c850df80b63de2221c09b0885030604a80c0817b025405e4f2980da3ca2124c06d0491111604d84448893026c224425180da0942126c06d0499092e036824a849f01b4127427d813209f21fbc06f07ed05ae035816a811301a404440bb812a02ea05cc095017102fe04a80be810b01a40424f21812e3c820c0c09703013d2e02a8f4a9e3b01b478e4fbb80d63eea7f2c06b1fc94376047811d030a05ba86dc7990f1b20f43c650178202405a86cc6390dcd069e03581c902d506960d386e50349435e31e82a8a1ab14647ae50d3857204141cc82f2a16f01ac0e490b69e5f1bec1b98f2e9f7701447dd50d181ba196a867c63d08c14336013803507ed432e0e6858703ed432680187a8902b15dc25985408f5b20543d647dd8f5e1f723a8c8570ea1431e08d815ca18b0abc08782fc8e6b072407940d581aa1cd441988130ad1430e02a8f7ca1830b5432e50bf80d2015404245298a523ce20f2c57f03c942f639a80d49fcf01440348fe6a17701547a750b988420212040c029004202023bac775014942de0b5801f1f7541de16782fc8e9315fc2b4474190661d02399c06101aa018439988470e9241dc0ae5095890e425285ac39903c142ce048901c8f9b035439988470f9a420a858c7c90e2d42be03080930e164212856d04b03cd3f3e15e8fcea1571f2c3ebc8590fad42a604c82c901e5111e04d84468e5f018406a872f10ae1c5c03c80071fa141f6030907ca14f0ed40fa50a380c2428a852c0d50e5e1ccc42b88470e2e1f34851c0770012)) (q (ReplayFast.packedGroup 6 0x5ec0d452e1847222ba96fc0e901b20bf296ec36d07794b6e2a586e6a5b30c1c1a452d784b2095474352d58c7616f2969c5a50be94b462118088a59f3d340108248a1471c743e784052145458e0db9162a59b0adc7e852cb8e0208fa964c36f06c94b1e1e183fd07c54b1610192c3858a08fa960c155029e4afe2aa84cca1e3128487887e4a543014495052bd804600ac01880370962134295dc7c30fb14ae67b283f6a56f122c1fb52b58bbe4852959c0ef01be07f2958c2d1052e0bea868c0df21a11d6642982488e570a0c3ac816f000a004c39547598eb21d5c3c3872904de001c05052af817202f479fc3711e7d4ab629381728e570ad439552ab80c6070c39b52a9874e0ecc1b152a7896a0f4c34a52a5857a090a951c1c102b94a860858084a53f016c2dd529d8a2a163a94dc48707a6111294cc827100d475e1b691d6a52f21f444f8141111d2006036824b005e03ca0c7c801031d4a561b686e6a5271a8435c529189564a3e35a86949edb1bec7b6528d80a6021a945c51f1f714a2633c867b247d4a1e2a88592a50b12cc29d91c309f94a0e33d86baa4ff18b42ae927f0d0219e431092819fae1bba93fc55d0c5a4764295527d8d3e1ae293dc6e30dc206ac0d480570179497e2d2925ea4f31ad4279452b8aba14aa93bc6410b36188293ac37b073949ce6a28ea907fe3aaa938ce9b1d5a187c75a526f932a1804475526d8df24352935c5a507de17d2934c6ab24cf1be436452658c760aba725ce4b1d420c6c76a52638a0e45ca930cecb1bc60a0c76d525f8c2616d292ec6a90b363ce292dc5190d95496604d80970a9614fa92bc02f0491206e04d80950c72119a2c1c81b0b05495628b86caa4a70254016801d012e05540d6525183121164263524f88b2113c6ef524d86261e7442a86bca31b04d48c6524b812a026431d82aca493146c266524786060c4a814c54d205147068e086d8a48b1a8c6fec697248936ce42692429b5302646d48db3030e06246fe4db39b52025404c8d93030a36ca922d0372487182c35d518d8d2e140c430883f0fe64632920c4330a55394e25284c29147026c04b85471ca5224e44088930282228a91fc4c3247b0c4c91dc79d0fe9451e04a802d003a025c8a381a49ca712b42a04df1803a00bc11845d18ba21a5241dc83b108936a604a8099012e36a4729818b1be148e6156923781c6035c17e52358b4a1a52919d17f0c45488e3ce9222a4631574296522f807a01dc82988468e271c4c26146cb8d5a1b2a916c0e301ae0bea915c7111089464e8c9883ea45346e426052278daa2072912c6e5077d488e42a86ba9b7b06246de522185a20864125521f882648767f0815ca4370b2c90a4fc18da218c43268fc0a4331b7c186821f8d2a087c1b4521781220ad439b52158422092a909c5c907cd4846222844b0a924612907c09308f21f52906c2c3038a4042789c057241539d62bd856a9ce739cc2bd85811ce939ce789857f1ce5482e08782950179482635286f0a40f04540e580f2a40b04540e680f2a407103c77b520185920bea8ffc869109147f6252852ca3f70fac01c516580d645928fcc453089e366a8f7d1ef06a547de81b8f1ea3eb0bac7a051f3a2ea188a8f8c66d0e2221428f7c6ad039647ba716ce291c5a187c711515da2ba0f8a8f7c1fd0a2e1bdc1a686caa2cb01bc27a432588e210148b283e6863b0c7433d83248e570a0c39551ed80b60552395c0a10e5609ba40dc81b10c143f602690fca3d7026416980f2a3d312fc284473d882212fc39e8076a3cf046c08f8d8a8e7b1cf40a351e58e061c627f4c0631fd142e60dd90b90eaa05ba8f1c5ab0d661a528f0c47f0b820f928efc0f101be092c0108084a387120c8e15001836a40040b151dd8c46476e1bc826b06c547664048873100e209c32186210cee1bba17fc10f01790be617f80dd05f11ed67cc87b4a3af0e2c1838362a3ab158c32886eea3a712347a151d18c8a180433641598df21b9a0a9c159003e054a8e7c6430de1473630b90d4a397469426651c985a60e528e3c4ad0999471634c8844a3870f2c1fb51c18ece06428dfc63b0dcd46f634d8844a3770c0c3ce8310a3731fcc43051b78a8e12b42675029895640a28d0c62d234146d625684d2a36718cc41f51b182f606b2312c63110b6207c31251af8d6a13f28d6c6b5068546ae25584d0a3531bec2c751a7908a209c31351a58d1e16d28d1c4ab099d46863218624a33f07c41dd519d86f20d928cdc54b02f614f28ccc55d0a5d465e047809322da12948cac80523271fbc261519190961af28c7c54921b1463642684c30cf21af28c5c14d09a545462d49150a31312b429d518782f64616259853c83df0dbc37341eb83de07ac079518385d60a328c0c141032145fe4138844a2fb0de41ce517b8db219d435e5179a06e1ae28bbc21304f945d6426882aa2e740dc35e5171811e02340ef818ea2df201442686bca2db1294298516b80ca1f448068fd92022003c11f5169812611ec3ea4e61812a04340794e4f803e08c2722c5490a811a1e2e688250d0d390672081bb1c9d39067228e4103863982722c1c1037a07147224e4f837e06f4727516787ca45968588078a2c70ae41cc8384a2c315440d7515f80860ffc1f2915da16201da6f4cded0b9237a28adc5450a9e060400f80baa2b3) (q (ReplayFast.packedGroup 6 0x13fc977811b00be04d4814889f0d7e212c3f683fb08e2379c2bc8069114a15b46bc81c32699379e25284c09b63080c9664d818aae43626b8c1352051357629c81809a6308c42dd4d2b84de1e1c90b4d25811a024c6e5487b831606146d8458d8b1a4caa42ec6930691215e02f806926b21636202805e8b1706d41abc11b203d08ce0e1901e80bf01bc1ab805f1de506860e1815c80bf0d5c037849100be0d5c977813507f2039c06c806f046606847ad81f7076715549af41a186ae01bc02f823301ce03642c5858d03420eca384c637103906861ab805f0342220c2d987088b0b0bac1d04491881e10647884233882e4cca0d0c3b525bd05960d086e680bf0d5c02f806f081e39c202fc35700de01ac0b2805f046606d42078e5084670d5c97780ff00de01b4207849d03c61db438d8233202e3ada119c06f1dc1017e1ab806f1de612741ab840f02ca4bbc07f805f092206d411983a503c61db480190ef10b908ce977835702ca103c2c2849102364ba4119458580de01b475b449180de01ac728423380de413418d8f0882cb0d5c037806b081e39441ab840f00de01b475b92ef03060d5c2078d25031601bc6f380e7004e06042c2835700de4bbc06c801b017602e431e81651de615249a44165892208cc06c801b017602e431e80e7004e06042a481b5081e03fc03785391dc23c3c373825910ae15fc239877b06320594784933910f5124611981b501fe01bc695849102c934ae04880931d9e3b941af82590ef63c2a119c06f056e0b0c15e8edf06be3b120b2c0d9003602e413f81b5023603fc01f806f00be1f5439881650e2e1e1403a90170e1208cc6b8826f1d8934960c2806f1cc516161ab92ef00de1b7c37292ff0b2616140c2840f1a4a398a2c2c35725de4bfc37286df0b2621f42bc80ff007e01bc0358d250b0a01d438e876f03c606d40d98e428b0b0dd41bb80e901b21612692c56d2689161617b85850e134cc40378e7b04aa3a2a2c2c01b21e90d5e037806925de35a49968d7f0e1234c46ae857900d201bc0358d25036a046c80f90030eda1d3c3d780e701b2009c00d810703c60d5c0c1818b030a342c69580bb017206048ad863d0a4a1b9c2c28d8108e615a26aec06900de01ac69292ef1ad21c2469881b50236407c801876d020e12740f181830316342c083806900de01ac69281b50236407c7b4806d1a92036402f801b017209fc72b8d57052a12742488d5d10f60adc85e4e5780d201bc0358d25036a046c80f87470f0a01b46a482bd041209ba43cc18b10f135c606c801b053202e243cc0f901451c260378069265a35fc0358d25023621e472b806900de01ac69283a71ae207040368d49076a357415b831b0e120424248901d10d6023469581971a1521e60378069265a35fc0358d2521ba046c38481f106a91c26036806f00d235240358d2501ce036486581f51b020ed41d381c31aba35c415b8109063611cc80e870910f14cb6037806926594376362935c87671b9c1d9837103e90d5e034806f00d634940da811b00da35249b281e30eda1dac8018753229e35c41ab90dd1a554d9603780690316342c06c801b03060dbc05c4db9808a03e46dc53638d1e134a9b0d3170a454d7e25584d2a6bb01bc034935b1aea10346c1535b880635ee1fd8d7aa6b30fec6b3535780de01b435885f49a4701ac03483fb1a454d5618c8162a6a71ac427e5351850e02929a7c5a50b694d3680f934b8ad21ebc3a75349a5be44e61db91388b9719142e5534780de01ac347868909f94d16073802706e206029a1c79d062d4d063a787af0ad54cfe34684fca67b1aec99dcfb106254ce607480e70df60e5299bc10104b20adc997c7d51fd21c5c0028074a5df4cbc20292eea66b08247e852efa5de4cbc20b806f2667103c7865009857a40227efc2551fbd4cc616e82591cf54cbe977932b80de01a49958d7f265b102c6ba532b80d210041fd8d76a65347fc81852cd84a64b32993c1b503cd4c963168796a64705ec984c30706c94bbe98492ff0a1e4bba384c6b525b1083633d8312841708341058708a6431f3c8068f692022003480f531f8b4a16da972c68f0d1213e26a7d2e51a9d4c7630c85a50b754c6e29c85768953023c254511585861dea2fbc795062d17ce2fb86890be5395e07380d903f936e60c591149b5b36b472b81891b7136b60c581851b594c663a2815ca62f12ac2a984d2a62b1a7c37753138c7a02dc2355311878e10da7f5c1bb1fd5349e4258795062133fe67e8d1319f6061c6884cfd99fa33fc0c48d2699fb062c0c28cfca22b028c88a8146a61f3bcc6b451e5a3ca01da8b3c017000e459a979d30f25e54b8e1b892e2a61f146444c530d8086427c03b530ba5e6146497f8898a61301bc9848e37880a103c71b530980de01a468fcd2107f6347a983c51925e53bce202840f1de54c1638b87c907c54c0e357834b24cd4c0635686c8a5ff1274455510d8606443297ec2ed0741457e1e1915e9cf701bc03680691a9239ec12f8ea2a5f7100420b8d48a5f30bb448c52f581d6039c037806b25e94bde037806b095613e297ac4f9096615da970c88325c22252979d16501d6039c037806b0aee1ab425984f8a5e31be436552ef804e006c0aa52ed8d5a499a975c6450ddd4ba61cb92dea5cf0e6c3dd8874a5cb094c6b052e38a96) (ReplayFast.packedGroup 6 0xc0c69354318b4a50be3588694a85b026c25884cca857052c01c484397922f2c4218bc4a853077c4dd4f9f9f3e14c28c5c5532315509e1b98158a84b017c4aa495180be2542497c05f125d508e98e85bca8431a5c34d890ea83f1ab47bb8faf09e613d425a84b7089603bc0b5541d90e64baaa0dc03500460552949d293178d36ce28186be95f7468457d8c2b9b6620aa612cc2b184630b4a0a927f1849506609a8312a82f0c0c18a540f8056503aa0ac6f70dcd504e34785eea7d74fac5e054118d4e0dec378540f81d6112aa06c6b109e5502e35885f8a6d71ab42795299a6d619c43398627253214c29b5c85b234e3e849b5540987a616d29f1cba727c62eb2979c6a125e649da8b7c69f0a0645bc9e554078bfa4bac9dad3b510dd5016281850518cd500e347868909e5500630486b8908719142fe8842a7ff0d0c9fec1cf025206029fdc50322e54fe635e938b90961e543f6938aa7ef1a14261523f89fe48fa9fac2230b754fce36893a2a7e34f5c26153ef90961aea9f6cce319961b449f25195a79612942819194a7c74f8c5d853eb977249fc5e653e990961afa9f3c81d107e212c7cc820d0d754f7630885a527b94d3e308934ea37346e426253e59e764f2a817c55d279640bc97553e18c224f82975c6a525d54f8698193e0a7c749fc5d453e1849217ca9efc6ad0a3213ca9eec6ab0bdd30fe3228c3ea7b7199c71a53d98c8a32ca76ccf99062d39a6734857f1db14f5e0a089bea7ab0f4401a86ad09fa4a9c183816aa7a7166c8d353d18bee212a9e7cce3199a2acc28186bf094a050438953cd9872310c6148c4521ce30ca9e5c4a50a55439e252852b0d3e439a3dac1410f694f2625b86949f4712948b68fa309814f1e0a08aa6a78b05044d647b583be491c3da83a0a1cf3e7c35d439fa1ce0e7a9e1c64119694f068ff86bc8c53166c3268628a77f084c2dd53bd893a31ca9ddc64310854e960a093a4a6774cec78f53b9a342190c41388710de14ede11785baa76b213481853b38a2a109a9d8c1410db2469c3ce868306254ebe3689398a75b3e6418953ab8d2e1a645d753a98c8a48229d3c1c701e54e9641f8f99248d4e8e40e884b206140060319000936f05044db51a78da6469a9d0c6d1103a212c93e539f8da24e7634f8dfca73714042818c70a7334684316917ea72f1ab434a539585920bf29c9c6b10c3145d68ba91a0a723077c0c6538f8246055a9c6c82724ed4e2e26193898d0a0c4a9c3c699028247029c2c6d10d3e45ca739d0370d7d382627f857b0b0239cc25f8e08a707073c27e53818a02140c5cb537f8da21b4c5e550f1820643c2395c2b90e55412e0dc904aa423121c9084e7188fa39c22e5c6a50b95428e08190a2a6fb0444044520d80ca48329bdc0ff03c539d62398e74864b040c1924fc582063f12996c69126594d460239350a4ff190c93f52ad837e4ab28ecc62d23b1484e23f9212a21f03f48875207859a481a85cc11f217144de07e9136a6f30afc13748678582219a431c03d10c5217e34b885ea493153492453698a964da2486c54712194cae10d932a9eb711bc7ad4ee183a63b829bbc1d31ab921e60228878a627155c9895375859e3d2293bc62d24ed4dce1bd883ca10f076484351878a96461a8aac12922a944ce089913290b3044c42c484781ee211a762c5d51d89495637b92548a6f074c29b5371a6ba02f49b7c021004609f40788444a6db172495b536b8d0214c29b4c17b0a7d4d9e0bd853d26cb1a4c1b4535f8a2245129aec0dd01be09f401b844491b7123416a80f28c4b189446d535b8da21b544be534d8d1a0d8a312c62511694d2631d88faa66704d418b528783e24a1a486c17b202d189631586250126024448691a126654d167d08530a673084412453338c762402486c62b0da61a6c8bf46258da61a6c04980910c4a02340488f310cce0a32478c3070681236e486863b11e20ba446d490d921a18ec478862b01260234048828d0f12207c8d08916a6630b2c12750a5a14a000c008915ca65b0d941b5836f1f294cae194824ca637084412652ff80220f8a979d1750d794bbe34885f4a5d3040495b52cd8d260d12965cfe100ed47be1d391eea04b015481250d38502434a961c48721814ade8b392caa54b123490bc1d90aed456e10492a49cb33c0c783861f1d9536f631a8b5698ef31dc31b8b5290f721ec6de8e58899f15342675159822a164287ac405092143be86e8c6f0c8231ca86ec6450c8631b286cc6b30b4a17ba577c5fd0c162bba865c74b02c541360859158a02f12b429e4f918b5a00e2792c69f1e4a1bba7adc3c5089e10da788c39506da0da2787c5d9256d3c2e10c8f909e1304449684ee5809e10341ed4ee1890a4c6a76fc1291fa90cf604d806b067a0cdc429869507a600e2767c6b10bdd19560ea83948ca7194c07886549d8b1a2434788531d6f0b2c1254e7b811e047c0dd8ff09ce3023c03381bf0e164b1a731c3c308e2179c3938e57a01a0f8a728c1f71eda07d2721c11325a135e61818f389a4722ac28192f31175215e2e492c28b1b155c0d7405f8b1a017c2028d228b1b017c202858d10ae017c97783f91af2394472185229ca304d407380d900d2009c00d84ab09a615542a9854703ee21f40c080bb19f9390e03486c526b535e62c68d790a2e22ea6bcc6090b1a)))) (q (q (ReplayFast.packedGroup 6 0x17ec9c290e716e139a621d8e6906e2297c35b8f770d361bf4373862b0c72111c22480f1090e00dc1e9827d267e51e45b886b71eee0dc40c190e70bf64e1465c8ecf2935439e35b8431279a0bac9f98cb9199a140ca2c86be9cd31adc52f837108621a3c34983d129ea112c22480f10c724efc23586e70b6a0d8c0cb86fd0bf60eb41d4838b29d639a45ab8b5f21ce2dc2734c6bb1cd2212c174880315fe2c1c9e58b16a9ef1a6c31a86d5107e2134a3c903109fe50142fd8424a9eb1a3c34983d11f061124a5ec6390b754a2e9c88a249f0b126454f443b887624342a384ad0a7a3e140b6869b099a4a2ca5e851319c552f6a7986d110c21d94a7b8a41297a27aa945c43b095a3e14a7a94f919c64a2c9de54f9887612b42a384cd121a14f47c294f90c6a53eaa7cc4ad0a8e1b4431c84d3026a05b434d88610eca53e40c8809d08d553ee2898b6ea9f31334a7bc513156153d62a384ad29ca335aa78c22916193e1621d8f8526d718d44f54f858a8e12b4a744c6d8bf618242fe85b50b4a31b221dc43b1eee53c47c2844907a24daaa79c6330c6a2d329b5d36b255d4e262ae92eaa55f126464d4f85a9e23ddc7c294ef19953e162a98f771f0a134c09a93890c6a4aba9c4d36b16dd4abe7bb92af26d6338a957c6d50d36216c7d0883f1f3210c49c4852a9f0b154c31c940f1eee026c21884a30d161a3c34984af0b7616d422580f101be121c9df846b00b202e425892af06e208447c283630bf205b40cd83790a62135440486c110e6338c9d48cdca9e3335c7bb94ef89564daaa76c67929d614c40b69454a9d71a7c3518c0ca9d3134c266813509fe4eb221dc43b29d2112401b802307a20f4c69886e127a153a631c855306da12ac26984cd026a13fc90c94c18aa6134c31c86910b520f4ca68844b024603bca698180887710ec223844901e203bc01b803507a20f4c13e94e927a3134c266813509fe486431593ada75a19d433f924ca43316ec90c85b4887718e42a9843b08960f441e984d3099a16ec2da813509fe486611185fb27a110ee31c855308d610ec06f940f013612ac26984cd026a015c27f94c1255e02e40a5819b243200e2693c3030c7216ec2da82230bf6349aa74c6e50aaa449aa73c5fb0b694f469e886bea6d7144c9b554e58a261332a71cbfb186a0dec66753458da6216c9a294daa9c315749b954df8d0a0c0c2958c0ea9bb3f5c66954db998e3f5c66754d99e160d8aa6bc16d1f355356369883ea9a7154c235819b09a553461b4836505a609f29d6c6972759533e34b9172a99b1a341b251798d2e45e2a65c37906cd083634b883f1f32133426984ff026a08349e954c990321af2a63c3072521531609a9246a9872da41148b10a75b4f4c41f867b27595306344869d0b761af411193d0a97f1a7c3508c98a97b027c0c8813509a53eb63b28faca9770c1c1c88362a973336ca2d8cd2a96f04146d8519d83be49d27d9c547095a016c26948058aba201443791991f6605b48ce54b58d36515aa59c37b1e8152c61738f409faf1934a2d8fd7241152be18386af0d294efe9df827ca95b1a342fa54ab8c622072a54c69b1039529e38786baa94b1b4c6588c81196a317c31786a10a0e4f4aa51c30706d544361bd910ca8271ac441f884d22e61aec27f85fb282613caa50c6d522e54f96368869916be4f945b2549f8da21a6464793e5190d4efe2d493bea8b3026c218884b10aa200c3dd916d073605b4a2c549d886245baa4dc09b086233345e58ce319b22acc66f8c450a061a849fc86bd026a212c42a88030f7645b40b681a922fa3e6aa47c79d291d526634c916f27d9523612485f4a907129436986990b361934352945b290620ac436882d291a1bc2a41c59b094a1b4c34c8803105221048b694830c51525e32686a50ddd52561eb8501292712949145191860621048c854919f32523e33d8310a91b0de41808362a91703c401b827ca32b2d7c8ca8b64a90709aca4154898da61a646678b7319b631d425286310a02464aa43c16d06cd52163768f40a90705b41808368a24f06048938366a47b48f42635481860e475c1c586af06963c2c1a0547f8d5e0d2c1a0547d902e2122a3dc2230b7945f60ee917ca8f31b4434f93d2a8ef4b9ca08547586e215240bd853d0d1e1a4c7c185baa8e71a447c1547189fe3d72a37c4b324f148d635a9234a2a701648a952298d3248a2a19d4331e3d51b634c8ce319ae1b44a1f53f7a7ee0c52a35c09d032551a628b858ea87f50fc36c546783be27f2a32cbc30c9a2ef2a31c0590181518631f9410a8bf0c0c18853678a960dc49b35343a6861b62a2ec36d02b1516e2cd864d0c412c76318862f163951661bc8f9aa8af46ec36c545586da0c1c1c58364a8a7140ca28c14127f1513e02f891aa89b016405d544b86065102857c1df215d51261bd90aea88f0b7415454458a064fe694493f8a69b13fc93c533f89fe49e499f84f3072a4d32a21c4b3235d47de3698ba516fe18bc8fb4fb19f621ae2a20c223062150fe3b3943da72205b48c2543b897605fc29e54398f361e743f986d90cfa1312a1bd38909894f4e34d9172a70718bc9e951e3860e478a84ec3cb09061112693cd27206121d684e8874a24f0604893533fa67e4e0aa1acbeb06f632a299fc1d103aa4cfc1b4538386c60d9c3469382a867) (ReplayFast.packedGroup 6 0x24347bb94ef07062434a078f770aaa0dc41cf8431041a2dcc47a915316620c0c3518b5d088e11240778037006a008c1e8942d09fe1af40b5884b105249dc9a98b6c96bb18e498485bb0b6a088c2fd86bb10961e5418a8135262d23d65b986fd0dce18e422483d107a64f42106c383041a24341b8839f11ea2d845ae8499168d2d7631684310c724c242da85fb2062212c414945b16ba127492f8b3c91eb10c493f4383921a3ddca77839f041a0e0c318890d0da61a6c47a88450db2209c3ce890d1eee155421892771a56111c22480ef006a0f44269813502d6491c9a98c089a570dc431c93090b76088ca2f8c0909561ac48c5934c91eb18c42aa83710da61a6c21888450db2209c388879d0a56190c9d788f50c4211242cc868307a2134c09a831504460a042dc85fb0cd914ae369885b1f422114413855d233214ac0b686810cf2189c379826b299523d62aa83710c724c242559317223e133409a84ff11ea4cfc59fc49d18c923d690c8bfa870724347bb94ef22a615541b886fd0dce18e422483d3298d08364868f77073e08348a991e3165a2da41c194ef16cd0e0e5ad88f51eee10c41c185fb0c1217f459f8b630b4a497c2dc8639088e121c21490250be50e0e321862d0d4e40c442f884b10a221241c0838310521c4479191a10c4219b48ea85a3021234aa8f1c90d073e08348a98f770c6253bc34d86d30db21e742aa91e319b63014351830322e60c4c27f813509a9478e369869b10b63e8479186d90f3a2114413855506e210c494583032722478a9d2d41909a54e461818639261251042dd528ba5162fd29a6cf610461454e8eb9153088e522c224533f9a4e4c2634794c0a2a718e4a2a91d7277e03c422583d129a50836486940f1eee15541b8862d22a6112401b8023285a144c10651538c72454c373528b8c8646848ca862104d60de4340836702da14c2928d3dd212b42542fa420d8da61a6c36c879d0dfa083437383030c72478e1898449026a0f44269420d8da61a6c422882708621bf4373863908920f4410694b923c6300a8cac6430c4219dc3785153a9de1bf27c2c6d10daa3332734cf1b0f1a1edc1cd4ced826a07740d44c0b98162c54636c22928bd304e35193d295471b54a4948d3893a304a299c81d0f660e8221dd18708910e7e734843b0936297c46994f3154631b455894f30d361b4441f8f99073e3e140a092af290212649238be4873f1a6c36888610eca20fc3f78f99213a3e140a08ced03be491c9c8943d032605b43728533073e2d34597934d24a10e7e34d82eb013e0e7c5f28e0d86f24c22676c499183d31b628194791563126464e4aa3893231f2469ca5f093639a421d85490c72234c6de9459154618d45b7934f0ca62dac322945d1506050459b81df02a607e47064aa39b7a140c31a94511505234e24d85490c72297c734843b18da2a8c4698ce328ba2acc0a085490d3631140ef943f02a607e467648d3887639a424d8a5f0a9218e463688d306da056453548d394be10ec734849b01361524a1d8c6d15461a6c368881d106e21843b2885b1e462ac481e88d3230a05b494548d38c724d3c2a488d315062a5c55682eb0c8a12cc356866d282217ec548846b0b7a0c1c8a94ab19562310c0a0946c954718e42a4869b197232dc36888610eca2a8ca2e8c28954746140b68aa3207a4e4224dce69087610c47bb9195088e1124a7980df01de121c01a80230172055c24d933f2936527c65c8ccd27e2338a99fc44701e2112401b827d07a600d407794f31eee1a6c35b93cd224e1b8c99f85b5197217ec9e7449ba9e61a6c6568cbf16ca33645558c8f0daa12940a0809f107e366c9c38da31b4e36743f7849b0c9639c42615195886218e4a4e93a51b7a51648ca863516be2dbc2ae93cb269e2024a0e8b6aa32b36f431a8a83028246529d2c639293a3ddc34d843118da4f949ef93ed29024fc46668aa717f21b449d253f18d3610c436a84a5107e216c3f78fa1283e4f2c27f93f0a7bf32e465b93df269e194a9f2c69b29ce4fb49a793e514d9539e65c8cb7269e4f92636c69b18da32e4a50d453156552767bb869b195a32fc5b28cd915561b542528635028220fc40e87ef106e130c27f94f719ae4d3c356941f19a213cc61c86450d1e0baca73866ca05f17ec2dc4e69a30e10ec2188f7714be39a48178447089253cc0778487293a527e9ef8499293d4f7e368869b0e2a4f7aa4dcf770862526ca4ed3d519c5526e34d86d110b63c8c9ef93ed27ba4f929efccb727ba439a817ca5f06e218e42ab86e727be36f481786f9293318d45b7502fa8b240bc37e54598c6a2dc2817d34f086218d45af902f16d54f7e21893df0df232dc665949919c54f7e7bb869b08621bf49a793e51972333436a885b1f4245b40b694f527be4ef29f2c69b0da2216c40e8f231f4220dc87393e527963314619864505d619b424e85fb18c6146421250e7994a4e246594e698876297c73490e7279b3ddc34d8447089253cc078803704fa475ca7593cd1972333428194a0a79b1a6c99fd38527e613fc28185070bf6109462e50e78862439c6de863516be52745b850e78d3631b465c8ccd0a061b5442d91731f4253b2636c63927e64e142fe8c6d0a06497c6594e6988760dc452f8f770d3639a43708557088e1124a7980f107a20f4c9df85b5267e)) (q (ReplayFast.packedGroup 6 0x21a6a68843f279e2454434890ea3172cc40ac85550956133427f85112316505c792cf25283a50643048b99171a10ec5c84f25a7224e4c50286431e4a1574a16c49917394e4e24e8b94a7232e7c24b8b92a3ef1a5c8fb518b8aaa12ac2698639231616d42dd814d27260c34118518b8aaa12ac269814d272200948c553938aaa12ac266851127261a528c5c5550956134c0a6814b0b52169c8c58f6501ce50ae2bb9346a83f0dc4a6881a9035a00840f680bca67f0dc499f8365039606a2563c6090c162b1aa0ec609172950663048b92a82f2f245dc8ba308664faa739c6971ce5504e3218f24a7e318dc5d05293a4fa4a4a9f2c36506ce02649e753e1812e02641b353df81ae03840fe9146a7a30dc49e7803902ee53429e7c30d061e00e29e6c5a904414dc61b88f9b06ce03749b893a583fa06aa9c8c6390aaa462c9c6c09508d53d8e34d8f62a69b1b4c8fa533f835206b408681fca6771b543698ccaa2f721548bd53178cfe19ec9e9530985d60e6a926c2c904f93e5690c8b65197e30e417586d51e8134ae1b18f950d2932ae3698bf517c2216c7d08f2a92a31a0c18186210c822ffa0acc69b0aaa0dc40ac84ad121a05ec2a08afb099a134c27f84df0a2204d40a5814d133e5344180830712a208346558d2b19c61b4c7b14d2b9146509401c843f09324cec5f44cab99b64cec602495182b212b42aa817b0a822434269814d06e2228c26684df133e53441838301029604d428884ff15f6156c9268cab12a200e421f92af0c8612646958be6995753441808caa90d353443488639087e16d401c85fb01d249f47cd884906f221a2926c55502b22434256817b06e22bec2ad84cd09a613fc26f8135133e534418083071956335c60186431a571a9c3778fa5062532ae34f924c97d7190c98a4b5d886614aa4cfc30d0b521a524bdcc91092e31a221dc43324fd056621d820d02b111a6234862f0c622d42234cb710c6e3272106c62d28b1056621d8b5d17d615540ac820d15f6333a106c6d50d36155442286d910b6209c3ce8fa1041a11a42198afb0aaa49dc2558ce109a61694a63813529be0c4a234cafb193d083657d8ce282b32fac10685550c7211a44bd86d50c72155423480b3012a23d434d83710db21e746558159133e462c69593170b76303c09a8223282d32ae2aa8afb0df925ee059809511ea18e42aa8371199e25ec65552098b3619348ee920892df141c515443b887625bc59892a6a5cf18b431a8b5ea54f18b4a4c497592ea18bc3188b4e92eb2dbc31b8c9a92df25bc21d8b5d12ea155457d8499191125d62aa8afb041a18e42aa8469016602541b8897523164a9c98b4caba31632ac953c5bb033643ea4b7c43b16ba08342ae86d10d360dc4422885b104e3c8c7d08f8f12de190c37786f50cee19e41bc86230a5a09aca4352518c221b324b7c55509322bec64d443b96ba08342aa83710d6e2fac31586e70dfa10ec4b792198c5a53ca4b7c62b0aaa11a4316896e887718ac21d51e38c6a2cba8e5c7152629349e35a88f092df02cc04a863912de34ac8c58d2717f110ee2aa83710aba1a7c21d884b10921e544018f231f4e0de48e5852d02da0d94349869127a1472e25186852749328e24b8c6a96bb328c2aa8b5d15f6336a5aec55516d233643188b5c9947328c8e551d5a5ce1bc28e5c20d1f1e320c2aa84ab099a144424b8c60a317155434785a90b4e50ac269517f86062bd48a9c229062142562d485a52571328e52f8ca3041a3e3c31686d10d3615541b8884510b6209c7918fa11e6e2bec6484f378c8610cc79b91950c4209ac1bc868106ce05b47955025983650445f04fd78b6a51cc2de4d2b812a1554a2a91d703364efc269827b096132ae26a84d30d824692651c62d17d5308e3688433275e211442d826b104e3c8c1b1837923292fae2aa8b5d895653a25aad1f120612d4ea7883109663155457dc4ab29c910ee35e86bb09fe17ec8e5420d86e2026c10684851dc215dc1cfc0ed03b23e6a1c1c39f086208348c3838316a62d5493f8b5887070e7c318820d0da61a6c2188f7707062d7421d8845104e49dc65a86ab166110ee7bb863106e21b4c34d84310a56190c57d8beb18461be447a843b088e00dc078848727c221149c68ca297d72fac175943528ed2bee7bb830729021abc6118b3119462bec953843a96bb0e7c1068f770c621b4c34d843116ba32a465d8845107e216c413884d1f4249dc65a85a50d6232ac5f986a30d76504c2fd9094995710c41838695254e128c21d853111ea05b4a2a86fc96bb0e7c10683830c620dc434d84310a56329c5ae85a5093a315c3098b73087600dc0118c25846216e25b9c63924bd2d7665185fd27e523d631c8f3e870718c41b8869b086232c432188f50c72155c1c181590d6e30941758b5d17da50441bd92e696bb18e421883710aae1adc0ac8c2519623ddc3578afb19562cc62d2861124a12bee18382eb0c72190c3188371086249dc7eb883110520de43c7883706c619b413585fb28f63c6a47ac64319421b4c04d8431088e31e4078884510b6209c7918fa10c424654340837929ae3caa1c1ccb1195e190c31883710d3618e42ab86e70dfa0e0c5f6830311ea32ac92f8c590c1240c442588510f2a20a4388831123420a0433648f58da645fc93b43838d3e475c1358afa841b) (q (ReplayFast.packedGroup 6 0x2024791881f098a32c200cc6d51e7a20b479581bf0b42047400c44c582b232b41b88f3684f702b448a827b015a13125cbc223205d2cfe3698c12930f18ac5d386a3176913160ac8371172e13147c28371130e25d459f8c65092a322259fc69b10b63c8c430880925262f645ed8501167d2f6e63a93f118e12f6634d8c9b193e2f9c29586a70aba0c0c294861d0ddd261e90c8986974f2e9c31b862f165d2ed6252869b06061af4425879510820c442cc93f4974f2f943188b28930f140c7c2869b1826261c9c28bfc930f1a6c2818c131546261c1eb8bdb27d62f624c3cbe917a610349d044c586e205645cb818318b63e1434d88610fbe1fcc4048ba7180632446348cdb1312261c9c08cc119ae128c18183d70d4e3cf479c843308b613140df85a30b42011409d801982de1d5c00c4ba78d363e1442d881f1e4621844049283174e1414a028c4d1e6e31825d3c69b10c21fcc6098be117ae402c5fa4b979f0a1a6c5cb8b45174e32a462b8ca70d3e498a5d3cb450d3631fc5d3850727a2317a5d3cf850d362e9c6098bf116ba2fca5d3c69b27a232025a2cb450c6e18bc5ab4b4598fa18c45a24b979f0a1a6c6578bed196231649a286a322e610549f9497b9e7647f213dc15904f62e5c056897b174e4eac5da53f188664f2a5dad3e310d20c1c430881d0fe620244259229176a2ee2914c371094a4e6c261816d026a3ed6a1a8f8329a216ec0108c6f8dc24fa25dacb9d17220f5c7da922918de2ed29f1cb1d27e22c8a9cdd0fb22da2e942198bca974f2e7c5c98bb318b62cfe1eb8aa292f70564421cb9b174e180e5d6843327c509ee056860304f5128e648938119823cac66b427b82b248c499d89750d360c1c1b8886110b61fcc4048f23103e25ec251884329a2008413d93bf0dc22cfc25293e9026a130c9cd850129123cdc62953e9835206b408680bc90874cec430880902da4a4c52c44a392ea1a6c99d886110120c1c1b4836302da0de49498c8918ca210c1eb8501246a128c9145293a1f645b464f843319c548c64ba869b06e2329c6578c7f996e31fc219852b197536ce8eb8f0b18ef0e2c6934b11894a3caa402c6d50da632fa301c307015a05641b886030c562c444024c6f894648d2588cf850d361b643ce8b110bf631dc941850322e619e433d86a124520c4411185b90b4a52fc1eb8c6e98ef4e142818505280a31346118c60900b1a6c4024c5da86a3e0c2db4b119f0a48c42348db2900b2c444028c8118be125465848058d364a4c9e88c77100a141c624862f18b920162ae869f0d7a21244268f23100a1bbc30d845118f94f469c285071892315c5ae8c5ca52731649a2841528f12c467c28b1108d2317c658881d0a0e4fa2588c69f27e640c463b9345109221342ae88051e461bbc30d8b570c6e31f2301c0ad0c063e1434d815924321b649e8879d0bf616f4111929306222c4433d93faa7d710cc8b753d19f0a48c46d9c81d2506212c6d94f858da63e12941cc6b19864a0c2828aa2a77745ec3ce83110cfe19ec8b94b119622183c6355293a4321a6ca0b9384a46348649f950fb894a48c262dcc5b0c5e18c45a44c5b991e18dc5b246038d36056470492190db220743ce884b21f6169494993f30c06316a9a2cc790c5e32b2301c6030c0a2baa949d4a519714a0e64983d718d547ce2d485a727a143ee2dd85b5044617ec9418310a1cf2ea45c7c49d171d42068f986ba98b7316c3078afc9c131b543698ca49b7b3ddc27940ad8c7202b41b88ccfa86a02cc4b7d0fb0b7502b631c80b3015a0c8619085b48167155c31c80b308d502b6056832112dd331e658850718bd2eee3168dbc85170ba414545f98d6215dc274848d0bf125be31c83710b76254682b8231061a0d8a421c69b199e332c5b08fc1198d126e8738cb887eb0c0c351831e87073b841c140ad815a0c860bb817502f6025c2d485a71eca50ac9e840ada8760e2c1c68175012e155c31c85bb04623f2c014846b015a066c079908106420fd4a0543218bf618641f686390aae1184770843111ea50ec1d7835f02f605641b8884309fe13d40ad832127c638245de8bb317862efc316948286433b84218838b06f205ec0b6849b07063824316832129ba336a190cf250d76212c424880310521e7c8b6895106422fd2421c43106f205ec0b6815912de210c9f193eb25264eec4258bbb100645b24b7cee1086250ec1c5837902f605b434d849b070625bc95394db094a4d124b7cf2512dd420631c908108c150ee37e88f4a86b1a442d494d0a67f055499f541d8d422f1a9c0ccc1094a32ba262c4c5195d2e5e9c08b97178214045d75381a83a4e042838b8ea83b2e4c2828ba8a833298451a8501149d505ea0b85030a0e28b2a0bca2f0a0a29221cfc0e1073d504e31c94749133017c44c540f812e00949f25393a79e0d8a8c5c097005e5342792c69f0d461a84604496f8d72212c401916d2776296a485d40f08c12426485890927a12456a0b89fd06e23c944b785071229309624c8bb7893a2e324b7c96f174524565cb8b9916362e545c886970c6e2d72487c697103924362cd86410c4521a636a86d3176d137e24e8b9082b305642aa8371231612b4451890d02f61334269855b0a8213fc0a5814d15f6137c288899f29a21a444349391121e17ec612490f893a2e5c5cc94131729) (ReplayFast.packedGroup 6 0x30bca088bf488cf190c34d817b100a0dc431c862d10c2202436c878f103a21b441b80b302da025c8b6843108ce2f4449a86a723e61bc42db837912a1119e2ab9411123e2cb48f982eb08cd2e5e34d8805103a20dc5d1498d82f602cc2ab863902da025c61e898d16d2330c17591f322da10c423386410c3e335478d8611206525fe183817b0166155c4c188050d3618b442d881f10c2202436c878f103a20dc0b680970c862e5c8b6843113ce25fc49a91f308ce2b961748ae492ff190c2ab8371174e0bac23385a512fe47ca5d1c5fb0cda274451082e713cd187630e8d789307155c0bd80b3100a05b404b869b197e2d944c18cd9187212948f982eb0c6a207436c8861106e1e3c40485310a5a10c4a4284678c6a18e433685fb08ce16dc04e82230521267e31f864519a2184412385f087070e0c4cf4b9782f6294a4cfc5571f1902b60568819133e2f0424c8ba2933f267c0ac8371003205ec05688192756152c8c3855b26fe48645cb8c0b26fe2e5c2818582972f4dfc5d68c0f1761267e0ac80ad10322efc36993ab24322074436801910322efc8c38bc917852066056801902f62064a2a91870ab6267c5cb8c570d36486440e886d255e2f646018499193d300e32186a70ddd2f6624c8be6972f315c34d921919ae300c66d86a70c8641524cfc019230e156c056899f06e205ec34d92190a9605645cb850317b21b4c2c18c0b83ba46340d44bd98a061a6c90c938514d92e5e24c8a38933f0dc400c817b015a486440c94550d3650d48c3855b14be1b4c40e883f109621b47cc8beb180a0c0c3518b970d7525d611185b890331a6c40c8c0b015a25d400c91870ab6315c40e886d133e311c62186430dea0de45ec499f8ab625d44cf84991875315e36886d319c530ee64f8be706f630ea4cfc37102f60c1ca6884b30d6a267a61dcc9b193e1b4c321881d10da1bd2605c819015a25d434d8cd718761b4c40e886d0032335c0bd8371230e336c2ad864326e61bd47068c0293231214222486586d20d9416993be90330dc400c817b286a152c0568159230e156c37e86e7132248645ec83791032486434d886516b232e49a68c2c97b30dc42a5817b073e0d9c1b280990d264dc42a0499186e205ec34d8c5b17b2264461e8cd916d21b4c175881d1e821ecc1bc83a11f36077406e927a97b3316c0bd854b06e21b44432837906ce0d9434983010a824dbc7b1813527d12066281869b262e4fe48bd81350f3a06a40ee881918ad2f36369881c9793156c5f54b6f8c860bac5aa4b5d86ce09ac3114019815a00645ae8b9d09322eca5aec01916ba2f240568ba308662f040ac93e327560dc42958bcc931716944c54b5d815a00640ac93ab16de4f8c434837117b22d742818c0b060e47dc2ae8c0f8c86472a605c37102b202b400c93ab27c62d7443488610fe620249144b5d97362d745d84bd9975a2f2c281938496df0dc45e1827b977e2e7c9f188690417218442d88091e46207c79b4019815a09ec00c820b14b12a8ea2f8229161117e676784c585b20922251c3031ec5082e99d84c515462dbc27f84a50d3625d442d8f2310c220241b884a3252605b41058bd908663cf49e594df0ab632bc607420ba67625d44308809252605b4183836904d617e41058b4e8bf312942198f3d27964e0c2ad8cac84170c1c1b2839306d23c2ca1a933b12ea216c40f8c9f174e1ad464b86950bf2082a251c159267625d442d881f10c220241b88c91094610cc79e816d2972156c1054b6f92ea1a6c41f8f9910b63c8c430880916de335a416c82d23f92dbe5b7837119c64a4c2ae816d18162dbc183836506f23e9c33d831104522c52551c4c50d364cec4ba88610fe61294261813510b6207c791880906e22a8c62c929302da2f6c1838bd908664f2c5374cafa4ba32b61058ce098b3324479b8cda95472a8c66b8c9b089e4fb2262c15924610066056801914a631642624c7f8db616f2638c229160d31be59a8ba7186131965a38ba71909316690c85030d363e1441f884d1f323164632867b0d4233242d28c5698cb3e149e94c598d3648649c2498784264932262c159148d0066056801909891bfe37f908c8033261c00c4c578d7e2e5e5cb831097fb16942dc49878a061b545fe898718262a8c62b8a17089e45ba4c3c6d5130d315e28186d5182651e45f44bfd8a062ff490c8c4d860e129436a869b10c21fcc40484c3026a2f6c0b690fb1e5629b25fed219060e140c25286d50d3621843f98809098604d45ed816d17692f6e1b88fb4976b43ec522498b87de3b3a105d4350c260fbc35885f509e63c2c9b2401994be316c36a8bb517b61a6c36a886110121294795808f107e3e6442d879f030642e4105898b180a0c0c3518323062200647b1420b8d361b5443088091e56023c219883f1f32216c40f879f1e460dc40c1869f25160c0c19183111ec6019400cc20b009600625edc69b18b620fc7cc8b4922fe2f825dac3070daa1a6c62d88611012297c2528371147a10cc795816d06d209ac8d386770d060dc4a6880210d3620fc42686bb1ec617ec09a8c6f18b92e9e7e0864d0b36477248ac3791f2920b62be83a0898b20b42628159168a29342198a510d360dc4295482d898a056434d8c810daa2d1442d8f2318fa1a7c2ae86430ddd13160ac8b450daa1a6c63c886110b6))))) (q (q (q (ReplayFast.packedGroup 6 0x260a572c69b15823e1490c885b103e2074436883706e22dac5728691165643545d1c6db0b692cae5958bf718622e5e3219410965748643268b2b1667126460c4b2ba8222cac5998bd496d714ac2ae8433292e30749b98be295833e1490c815910b6207c4308809103a21b41b88307131a05b45608ae5167b12646454ae589323192560cac1126a2c445224ac18a56157487d8433292e31ea55dc30d12171ba404b80b30aae18e44858b3c956314ac87d855d0866305c9b98bdc89373e141868383015a056424d85a50d562d74439921915822ac434d886110121b643ce881d10da1ecc35585a506e22aec5b58abb21f60fbc6198bf928c23b3a560d2191f0a2b9434d92190db21e7440e886d0f660dc455d8ac116d705b42c18c3316be2dac5fc45838d3620fc3f786d90f3a0dc4252855d172e1b6c37086c709fe130c6768582972f31742db830128812d7605685a5295e0c1c3558371234a1b6c36486c709b217d45a9cf0b165b0cb41b148738b4a20b631c85b4893705647c2869b105a2d4c90c881d0db221843d9886d0f3a202424d8ab106e22d74596887302da30cc5af943516d70bac4cf48738aba21ca5a9c63901660c84374482d82b23e1434d837116a648644c6881d10c205b43d9886d1012126c5ae8c4516e2327466682eb105a31325aed0fb0932321a5a9c371060e18e4059918b26162cf68f985b4966717fc4a84ae599723274639949519992b0634d8861101220744368abb21f6321c24a8c629577329461494e117e125fe349830f0a8212143d0c445004605549f4430d815a0c343d086110c2e17ec1c186d30d36486440e8837093212746088951167524d66408ca9196a24562199276861b0dc431c830d02f6333a469c36923920d92186c0ad0c2e18e43d086110bf60e0c0ac8371016624540b688d30d220c346984915816624d2469c62d0da61a6c4698861101224544bf849d168525fe87d849d16792456369869b103a20dc48a8951093a30524a8c2eb0cda127487749158da6216c40f88611012207441b8ba721f62c14637864312fd234e369869b103a20dc4698b3316b22aec32182ed0cd9234e369881d106e234c65a8c2d0c822192469c6d310b6207c40e8837174e190c613886585d619b23d0c0ad0c22185c1c1869b0f42486443291870ab62544469881d12291bd6a6884bb0de9254636893bc922b21b45ae48d386e205eca1a8159015a0c1ca5794d1097600840aa8bda90cb02b430b87a1243218441c1869b02b23e1440e886d093625440b68865277a21b45a98b2d06f6234a432c37102b20c1c43294d10dc2008457247a1815a0be4308861707061a6c0ac837111ea1b0436189150f4205eca09855b16d62d8c31a8b3716822b0428082ed1dad2dae3688c4516e231cc175850119e92d8e3088617103a21b42338b5da77a21ce43986a726e630fc3774873a5d6301a3d0c38302b202b430888f50d86245431c861706e202cc439816d0f412d4e43693bd165a1a9c378849d21b92cb65fc9389180d2b961b8830729a200cc99f48738d36254410692e721f6157440488730c6a4bac5b549519f0a218440493bd21f6127463149158ca60be46148b57197232cc17586451db91bd6010933e8c3b47b42dc43838d3602b448a86f9290223d462d838319b2301436986d90f3a0c0ca61831087070dc40568383122a1be447a89510da2316c34d881d10c2216c4368809103e190c30e8f3714a6461c2ad86f48c3b0dc40ac80ad0706245437c88f512a2190c368869b18b62074436948118f22f843538c030de2156c1bc918706ce320c135861d0a4e4eba4a8c6d118b6520434d8b6518020c0c36c879d16a5247e40b8834922b0dc41c194350d3602b44a88c5b122a30f46498cd916d21b4c40e86d90f661e74175891f133e2634602499f8606517c1d083130446077409a85b70dc206a248fc617194524564a88c5b07061a6c1b886d1122a194440e886110b621b4404881f123e461c2ad86430deb1bbc37a867706f22d7248fc37118b6190c4c690251e6e247a4c6d435060e260e7c185b88ca31b4462d80ad06e217ec3088643103a218442d883710da202440f8651230e156ca4b8b0b186e2d8c4bfc2e70cd91946321866d0ca22d2479b8b5a922b1b444a88c5b06e20e0ca1a869b015a323c61c881d10da25fc48a91870ab64bac9b98cd118021aac183836529a20de44cf86f4922b2d9461c82eb191e0dc4a1a869b197e245413589751e69245634d891506cd25fe30b849718cd25be3208cd492a302cc1c1893586e218e43d0d43512dd1ba631c83711fad19461758ae488cf50d425994ae870702b40ac837102f620141c186f911ea316c52f846702da294c30ec69b10c2202449a44678d362074430885b10da202440f8466870705ec402816d0d3602b40ac83710706316c40e886110b621b4404881f14be119c328861d060e24d45ad8c83174e32f4308849718c24d3c36d90d48ca3324c5888cc28c3b1a6c36c879d103a21b43d987a10c3a2d6c4b48c2f17ea0c0c1bd941128be4dcc93a8f871f823d0432881b9296d187634d88611012207443684a522da3cac2968cab204a1ba430e4935894a3cac51e4467994231e479b8cb0870705ec402869b015a0e0c4c1862d103a1b64430883710da1e3c404898d0c8625fc5cb8467123f) (ReplayFast.packedGroup 6 0x2f6e3598bcb0d292f6601f807697ab06d47f44bad975a34e496b8e7884cf08a41334bd18d6a4f225e5c30917952efe07783f689cf139c26dc4db0d292eb65df8bac97970c2c01c4bc985b2092a5e2c065266d2efe12f82531a892ede6b68bb59db609647594bb3976a2ecc6634bb598ea32ec2808cda976714142818c6a975b3a8496b8d589753019c852486f8f4621ba5d3c551282917d630886ab0be92e465c88ea104ba35625d2c54b0a750f5625a83d48f431e84a084ba1824606aa055c0ab03552e6e25d853c8bef17dc41b4b958d7640c4a0e4b9184b609946a24b8f8c6637f25c6c49d0932312a5c5c2ed10752e269da931497070e348904b8193c614144ef4b6d949a141451944f389f244d42794b6b81ba036c1ca4b63804205548b04b5d87de14542154b3d8da21b4c65c4b3b86f60e6a599c56d230d2c761c8839316392cae1bd871527512c8e43686f0963b0dc48c5801902f653447cb802901e610f42b79368962302740d74ae5a23e2d1a560c6b10d2a16ae2d58f90957b1a7c9e04abb8c86188a558c3ef0849267e1748268931b12d42d5942e9307410c250497f8d4646424bac37b0c8651da4b7c30729b223c24a8cbf506f6330a49ac64312dd24560b681a89217144c8d146cd8a321b32484c81d0f6616123d0cfa528bd087e10f94d08dd31b543698b5e8ae71edc1cd452b822206ba233c59b0d5219041cfc2390b990aae03782aa861b0d3492d415989ee13e42448576815b06a40d5805702a900661cf801902f60c340ac80ad0ae61ba430b90e6873f00640bd830d06e21a641cf80ad177e2c842b98bc311ea1ba423386f90c222dec5c38bbd06f63f021cfc699003205ec1868371073e02b459186350f4223d4a0986e90df2156c9bf8b62873f00640bd830d0da602b43d088f50df21ba42fd86c30c221b0430b8653073e0be4280852b0c863c123d0c0190ae705648c380ad06e205eca1a854b0d5a12cc2b986950a820c3c3d047b78e221eda469c6a1185649da40cc60b15ad1fc63d9904e8de710c42304321896a0fac1ea420b8d2e4e1200cc30d00322efc105832100320c3424c8ba080330c3400c8bb304160c8400c830d285909ee17582e915c50066105830d0de609ec05987f100310e0e3368837070620d23f8c6390c2e16d42d485a7121109ee3798159061a0dc45d48bc30d3209ea379c0190de6082c3f5c61724d91bce10586f3064302cc31c801906e2185c1908fd68de71bcc00c830d02b22ec4105861708d23e1418683710d32216c7d0939b21aa05b436d8fd68de70064105830d02b2210c7c28699094a1bcc1838b1d0aba216c79e8f2318062dda379c61706e21a6458e855d1f0a308c42d8b831e463e849b9939b16ee05b44c64651890a111a105c20b00311876174866c89bf12d434a449b8c862d521c1c8291e464822105c30d04161be447a849b2721082e10586110bf63e141868159070623d436084df177e2e1c5d48b210c5a519434c860385d620ea26fcb8f05f2137c295c65317962c945cc8b8b178e140417586411dd1137e17c865309be2c8c5ca8b89178a140417586451dd1137e7c2849d073f1a6458d8b810c6248ac4a84383841618442fd830d02b20dc41c18bbf17522f0c34c86508707486426f838317062e6c5d08699073d082e485820b061a2e7c0ac820b061a2e6c105830d173a1a64105852b1f0a0c34301850127c62e945c1855d10b621847918fa10fe64dcc914830716ed180e1868b8c84170c340ac8371089a3e149f1860317862efc5d48bb30d32082a301c383092a2e421c1c603089a4f8c24a8383172914ae186815906e21be447a93e309362f0c5c98b9f17522ecc1eb9471177e379c3f887eb104e3c8c7d08f3689372edc4fd8495173210ec5ca438388661a64295849517310c360ac837110320c3437c88f5070605ec2a5918709365344a0f80210066055224dc54b02f60dc44bf4383893612641c1449b82b22064186891509360e0a2c1c6d50da6321a24dc6f911ea4c0c7c2849b193a31f45f28c870d4e0c0c90c855d094a1a6c1b88f390de6216c2cc83791f4243ec0b694cd0b05126e37c88f5260648647c2869b10b61b6430e8f231f421e740b6849b176a32044698bdc922b02b418686f911ea0e0c30b8611122a461c2ad84990d36486443986d3103a21b424e8c55292e313a48ac6f911ea185c90c94810d363e1440e886d093221cc24e8c4b18aa2f4c469c55d180521ce24e8c508deb0bb455e461d8d361b643ce8371286a260c18089750621126e5a38bdf28be08a4579439f8da6207441b8499073e127459d439f85d619b424e8641189d0c360ac8371061a126c2a5817b230e50d41cf86e90dea234c349830f0a82121422280230c3a4fa237ac17b06e202b42a58159286a0c1c37a94ae89370c341c180ad02b2126c48a8b5d10e6169435589351f0a486424c869b0db21e745f4897528bd24d67c2869b2432207443689350c862ccca08849917bd24d634d921910c2202440e886d06e22ac4295855d02da10cc2c18c0317b9245624d8f85061a0e0c34d80ad02b22aec90c885b103e2b045728935167a1a6c90c886110121b643ce881d0f660dc4252891519322db46208c0916220bac0b69435133d245634d885b103e2cac18189149657216c40f925d122b24545f44983a86a)) (q (ReplayFast.packedGroup 6 0x14fe07280e10136025c3568f830d8e1b7429f496b81ae00747a6443b9302264c4cb896b087625726a5c0e301ca196c071802f04a2026c6a58099262a35442e08992a62b350430f8d50a61740341f247158fa61c5297bc099012e354a974c099012e0dbc1b34d5386da0d9a395c1870e5534d604a80fd0212341a682cd051a6a0a1c6a94d499b0a170c6a44d7d8132355c04d8d7d1b0a187c4cd93dd132533263218cc8a5af154c9b194bca5771b4c317881ca55f0dbc14a82cd06d20744079529986de4a6413c9392a53300e40bf93e48adf10f42b7853aa52718ec9db528f8b5208b4a5e528b8da618b4a6752878d2e17f441d5283a1860efa93eca6124f712645215275822242fa4f8c9f124db28340a089aaa4c70e9c843525d89de109a92dc6a32446517a92bc17b28a942c68588ec6a4631c9443c52298f921efa8a5c4711e8a3b1a840c1c106ad40d60818ca29ddf140c52e4e83809a3a0a771c6b306910e7e354839e9c9b3acc726831b1ddd34ae2cd86410bfa4202133d03504cd14de1b085371a553afe1bb914a87a30f4429a844a9d4b09e47b94ea38daa20fa73ec63b0b6d372608881f69a9f103c7714c6198c200e2645c48d191530f60e98c3c9a7b37246a78d3c9b93372412c82551d21372673e825f1d4909c675f8ea304e237228ffc06102020ad485e4029806e00bc014802106e24e4a8fec5470dcd47de2ae9314a3e715142a88180a3bb1b8437282aca3970f1421c92bb07b5316e0288c5aa393153428784cca38f1a8c9215027891a409a8d3c6990d3627e28d2c6390b79468e09181270a7946562aa84d2a3233bb42e28ea6a31b0b0c1204f1588fe4db2760c043078a115484f8ebb81ee01e238ac1b7020e1ce2378c6d30c5a1bc44138621232a19c438a46f190e2211433786f09d2f3aec74b8edb04a63aca75dcebb04c2095c7504ebb9d0e096c73c4e558da64a62703c55309a9381634c881c8a3b1bdc28e86c69b6f36dc75d85c11d8136de2e285c31e2936ae6d58189030a36da6d5cdab031639526facdf51b39380e01180849bef36846fb81871c0d37ce6f981871c0537d670281871be932a66cd8d911b3a11fc10183c307fa32a28c5d25701e5373612c8dcca2ff010403b517b8c763db2199c24f04960ccc4295173823e05c28aec2190bb6092a892c52503013fb615c8feca2431c743fe8508a23700f403b4ced99da079a887c09f13d942b60da90ad02b944263e3872ca1cf015411890e18c7616d286ec111039207f285cc6f70b2d429608390e0a05b169481650a384320b44124508da672015406e8f4ca0cf044c8204f7580a63dd2827c05302a940ce08881fca05f45ac1f290258022005c7e850179452298c0ef89bea0170b3c8448f429faf3b1490d85ba9f83100488d4fa59f4e16e2191c3231f4a018c884455f8c92157c3774fb58ade163a4bfc69b12fd325e37b8c968d9b1ab43664fa78d1e14f42a083d313213e9618f83230382407a7cdc48508853e5e349868d09ed3e5625b84f89f231a5c9f94c2b8c8630ac1de82dd16a936f67af8dbc9f071bdc29086c6976b01c45c88bb49ecb01ac9f2812900713cf62e485c31df93cee15b92e895ef18b43198af68fb70dc41b380991e7e18f47cd416583460592138c61f057611ec2298f3b05060024003843904e21e1c3ed4f3b88a60a0c30f82bb02120294391878304e53ce6429824c9dcb113c7724f3783860d5a79ac47d258d3b3e23892c69d8f11dc1e383e29d1f15f40dc937a8e7b04a49bb43af807e1cf21d1c3af07461b9a741c3c307fa393e25f83d89c1b151c80b4dd7820201e26e9c71d00ed370616183849af31ab449f4d398282491a698d4c509a133d607f81e119db408403b4cdb81d6039c2889165195a15da66bc503299122ce35688bb0d6222bc35694210bfa23049f9862d1165335628892f699a301b40358ccf8d221a241a247138e261ae22fac5a500de01b42fa4ccd8c764d8c2dd4cc98c160ba431a8b54998f17ac5e44cc388e2428a64bc6ad192d32ee37d9286996318f49db4caf81f64d42623c545188d2e6e2a58b9a989f18ec6274cad8a8e471a655c2c720cd1196031932088c711943708462995317247fe88569947103c02180768ef31de438e8075000e08fa650d0a3080a3da40af8015000a457264fc08f1fd5326e02a8faa992f145c3634c9380a60212648c2ed1e81322e167920498f318b43198c9a98eb47fc93e4c3f812e025461f4c6f812e026c2a04c67a3861182632c16709f22f8c27b4c6382ce0d12630cbcb17a131761b88097013203840719125281d316e08580bc98b3169c2da4c578d221a241a145e98bd21a52627c5a9045a16da626c1af0356048c8f64c4b807205dc9f244df8d6a137a623c56d230912be25784d2988b1ac49e44c43812e02641b44c418dbe06ba61fc0d701c24e9261ec1d906c930ee61d8ec71bae0a147474c3b98760a041438dd2987737041418e82986f0d541a04c2d979620525cdc17917352056259928e8a7f205429f4c2b86f2217a614c049221d309e34885b4984700cc7274c198886121427a4c178d2e4e8260ac4491823169c2dd4c0fa03e302e00687d49813187c1384c0787a2110a601d2f522c92fde16b824a97c712241fb4ba58a9612ec0bc8ba5132215025d2c54b174a14f422281791ec9) (q (ReplayFast.packedGroup 6 0x35ec6bec66b1b2935ee6cb8d77059e04447a34d778cc6369a6b9c3fb1b35355e1988d969a9711fc1f34d49a146350e1968d969a83024499a4d3d9b260d7c6c54d3b82120b1412c8d37880a3c5269ac5391eed34760da8d1c9a673624696c4ef1b4534a676f8d969a43363408b81b71eae366268ec4ef1b111dee3bd8d889a23219c6cb4d0d84be363a685c3991b31341e80683e69a0713842008da090cf340c6c681a70252219c6c58d95037e06f46d18d99074e421c682c6671b4d340e0d991551b15219e8aa8d8b036606f46c68d99022a47ba38ac7151b4a095c8618d8e8e2b1c2c1fc8d9b0842367423a85c907863ff46cd811301220b1403285c910ce11fc1e18319216e36346cb91331b3202241fc871507c934062e483c308fe0fa2137c205050209ba2e8c5d70ba1339e1fd84051aed30fea0b9418976f138c26c8694976b13a4276885283c303fc0f04893912629425c8c169134b1ad427b49a393c6269c0a089da88c3155c230499b88b2113c6cf499780460fda4c9c1b502c5260607b922e82af015c0ab496b8fc61f5c21c495d938627340a089a492a7488490d82ae929f0d548d6492989023ea2492cfe908ca244e00a83e291ef23dc4898d0704b6340a489c25d04ca371247bcdd91b9a343245fcb91176d224e9eb8a049117095c12e8d3e910327444e381df134921ee69e888111ee21ec69e888111ee34da443c4bf07fa28b2440cd3d04c2098c12b8d4290f7096c6994861880a35ea385c1130111146e255942e899f05047b141518c7205420c6c8610eca0632138c87b1bed0096012860b110d05462a9938c805f146c2674025917e038c07085fb04e20074018802f005a009495c851921aa1be429f80990dbe1c2c89386f91101009638580d702a2007407080250bf607f404a8097034a00b44408f5d0a260552440c6dd0dbe30fa0a8c6ab0bf60544289872b8d8e1b748a24327812a026436d86df055d054600e802d02a2009406b870b0d56038c04a8099005e17ec4498881064e1b2436d86df05fa24944454327804a035c07182fd004a0d34385801d005a054444988811226035c04280e103f609c404a802f012e17ec445823124961b7c7ae84e509b2137491a83270652221c72089291a22344c68c8d351a3a1cac67d492984ba099470c488b812a0264153888b11d64c52440c0e101ae07ec6d48880804b00c448980e3004a035c016801d005e025c2fd93030df249a41b6808504923d749f28513074e0e940aa91471336224c118888711ee34541308d1892270fbc13848eb850a0a0c709470b8bf6325c38548d186da310a385d26f04e20fbc4a9860d11d5124631a91f485ef17ec204849084e309c407180d711a2244c4ae82f705fa492a17bc8871252244c06b80e305ee098c132806101360254045801d013200bc04b8231129e3a1c7468e5b1d1636fc740824b06620cb423b83c7081203dc2df8e471d120f940dd82bf0e15257644389290d5e244c2fd86df0d92265404c8097129e0cb4a51492992260d34494494f81c6035c00e802f05ee08c447b492981c2038c48985fb072a4c040128031003a025c36f93e49227009407080e501ae038c2fd93032316007404c802f012e4bdc788868d24ce0e944cd8231110e23de12e826504c639da468c27111d6098c132825d01c6035c00e8099005e025c46888f72946265417b82311cee0cb474348f784e223ac12e826311a2039407180e1004a035c2fd918b069e0bf45da48d19226025ca2a92f712520de44d183030d4e41a2462c1df0a6517ce8068ec684e3234401780e30496264c2f980e50bf6195c93786af12d623147c1827111c618344a748c58bf625ac98180e501c6195c017824b01c2035c04a802d003a02644ae881b23ba155c2a981fb0462055c4cb88c511ed257601780e3049609c44c0849912b909c61388ce71aa133f61838c4284e3026467e809b1b6e02542e185c104e133f667e85c30b823a7267eced10b8a3a7a673c5c51b09264e46889930be5265604c8097060e3dca4c9c0e301ae17ec17e930324dd23462f985fb11a24362492c2ad0461234607280e30cb117ce2fd85f311a2264c91648c5812a026404b8925132a17146ab8d3b118a34824cac0950132025c6a08d331a2e23161428cfd1189264e468896b0132025c2fd8ce725d23dcc1d289930d1a499c4ca4ce7a46e23464b588d099cb36b46fa499b812a026431d9320924b342c2e28d0291a3266c49280e501c6038404a8099012e17ec1ca8f1121ee264c1b6868d1afa26546a59267074e238c8a3825b11a2341c69481871a59266e49280e3005e17ec12480e301c2026404b92ef1e21265e04a80991277341449d8d010502341a49dc283050a34da492c5fb12d6249449d80e30132025c1b393170dc64cb249dc99b0da624a40718099005e025c2fd899504a2265c1b5836725d2244c34886e311fe16dc318822328ad24964b592f70bf62494672899312753396071802f0b4a1aaca46499799ce1714672492592d64cfc492899381c6039432e802f04a24cdc6a4492581c6039432e8997124a264c321837b1ae54cfe07280e30cb24f7299bc5c51a954cb699c931e8be7035c01280e101ca038c8c586590be54c861b782aca5df1a3497753178be6026404b836b265a52b298ac0950132364c6c782811b29) (ReplayFast.packedGroup 6 0x36626d6ccfb01b603b413182651b1e365c6ca933906620cb46c480c91e8e3632663c0ed0496176c6d28cc71b3a092418c85bf0362036c8388cfb08124cb46d1847d1aae36246d683e6a65b075c0ec81cd1b1203246c650719e9a01545fe4fe399f606c41088d8f00824c9c7f18d99039607540e88d8d1b12479c07f90709fc7086410d83791fc636340e3836a9fc708646c982bf06f233ec10893270122363c0208061036203fc03a8ffb0e3a1c7c3b7879121a636549968fe31b4636940eb80c91b114cb60d8857d08fa36740f385eb072e402a993cd8f04c64c867f18da4a62f1d3c3e983e6a62b3cd42b588130f9d4bbe23f84811b3a3ea626e8da2995732ac6ca49298632036c0768249214608446c98d8f01220b047d48929010233ea7d4c3192146364c160809101da09241088d8f0042093c0d880db1f52021455f83f91b3a11fc8bfc10712493ea667d80c91f52369423f85df1b3940060648da519f603fc6cc81b101da018480083192672428c1278d8f1b26177c2ed8d9d1b4e11fc746871b080a45fa800c0c91b4a33ec07f8d9901da3f8c6d382c7258e36742ef824b2442364c5da80911b46120480052c783620b1c23f84652002024490fc0111b260fa42df9220a00f03246d28cfb01fe03b495a92151b3a16fc2ed8da708fe302e8af8d9a83b73fdc6c540c9819241ac6d340c99af633ec07f81db1b16074c6d18481019206c40768061200e098c6c793390632366c209921f18161c5a803cda30902401c18c8fc91b1e3ea495cd0a30122364a803cd991b4603fc0d890070f5a32aa383c29305f5076e06481b119f6023c0ed8d9d0b8211fc20487070e66098c1088d8e83b707740ad816d03b62ed40648cfb08ea1cce08f808f036203b439940c981da33ec06482c1058e0aec6c98d991b2a08640ea81d11b12362c9328d8f0082098c845926f86320922932c3931f9124a60e581d91b1a24a46d1422b8582369c15a8d9504563f7a6a4cd491b2548be2df9082a16f428c6c94e5b890a368a3a4c1130596092c3a48f4c9b5b48bc3e7474984de363419c80230076366c6d2840d04de363408980891b5a107c6ce84710786396c3e587cf0f82204c1ed844d133626442248da30a4a1d226d6cda5084a17ac6bb4da98596486c1278e8b1b1d1cd608a87349af719946ca426f84de35ec6d2426fa57236746d48da724ca3c246d084711b3636b46c88da91b4e3904963826f0fa236247ec90b7063242ec9378d8ea227444c0b152b988424df2937c203047a094c932cd9726ea365291bc1c100c60c6c8859011203a1ddc0098242a2170034007910aa0e716fc1fc83ef1b3a019c839522f9ed2058a8fac08519f51dce39b87ad0632458a19cc1b5036e0c966c483391b3108ae2ed8da501be036c06e80d7045633ec74f8d7c845708142f58d9d0bb6369407a80410812098c03c87170e320c943b98d95050208aa192c3251a5b11c423a8d9d0bd6369a192c0410b7e34b41928d9c9a5b04546c680f500c202442f58da705823ea43ea8d89037234b28f7c47123c311cc6968d9c9fbf044c67d81151b1a03d406e8fdf1b2247848ee824aa0cb3f8483251e181ea044c67d81151b1a3f7c6c880dd23de36748f0824aa3df04546c6811319f603d465051e181ea044c67d81151b1a3f7c6c8821b043a00dc0da806101be0fdc5db83f91b4245fc2c087170e3a1c6c3a2876f1d1a058c9938d9906320e5c5b551dd88e211cc6ce8bb51b453f7e04881b5057a09547ef8fa9222a0c6423984751b2e36646d18da722bb0e94843515782d63622899c1c3037e06e46c48d8b22ae36325e8c2d7006604bc899869517a21ac4128513380660b5c2f18d4304a141a63e48d431e523c746ce85bf0bb60f9c2048da49ff3365c7fc8d8ea0cf044c6ca84211c8d3ff626e8da09f0701546c782530e163652607c7e50fc2400c6074f4f88420222788c4210bbe477c1fb4ed1803a026c06b80251b3e369404284210be6367274fc069022603ca74ec1b705721f52746c091057e4042745c2551b2e0cc46c84e8980ea3a1e0218d9a9d03365c1988d889cb70f948f085bf0b8a369c6c880811791391e3358da48be735cc083806708de024c0348e471b2a39042f99011036e06e40d98d991b46396c6c54e7789c2368272dc0970cce369c2ca8f569c8f47e4083846f1c8636847e085f30fc9390615982b5056e0aec6c98d9122ba369a6fac11119f635cc12f804100f5373610c836f04224992153c21904220a9c6e683731bea37de1d28d969beb086410d83629b9b08641089067054d371623a8da6957f08446c78abf00420214210821d0b712afe10e821b176e086411180df0222044c6ca82a7157e10842dc4abf8432364c1408da11b1a160401b83f7176a177c2c88da504c22afa137cdad1b220adc0338f091b42366c1e190bb1e9e363c01d820304a611c40848ecf1cf61f2c3e88d8b0f0a3f6411e831b1b3209bc6dfc35f1b2536b66d48da705b2176c12580211e9d36a631f8da91b1236b46dbc6671b2936b66cd847f1e12368496387d11fb2430c6c78dad059636126d6cd91058a172410182431b2e0c6c1da912d1b3136a66d3811103920f846828d951c86430c7a78da11b1e007438a80f11b0b4114654c3b51b2d1c5603490a12152364465487151b25020e00f80829af7)))) (q (q (ReplayFast.packedGroup 6 0x3652064cbe30b7e13bc6c481b5019236640ed8d41193e34f2066c26f1b1a13bc6c481b509ba2f8c2df80d308ea369c7878da5010203246cc91130632421c6cb83a91eba0d42064c31b21964632040c25704b6363c7a58d9480e7020467d807307f235ea040c073081e366a039c08108e6368c0648d9d1ffa01cc6c8808108e6368c0ec8d9903ae362418d81cd1b1a074c8f381db0b022afc856408183b601cc6c881b119d602040e58d8d019a24a46cc81d503a207646c491e71b4615fc3978da11fd2407c162874f0fd21ffc3d784a10a1a142473a86331c0a1a7c591472f8e5e33ec0648d9d083e35ea494c1db010203340e58d8d00e6364403281b1058642f43b789291b12075c6d1857f03ce2afe06d80ed072e0e6417e8d94925301cc6c881db058648da066c1db00e6364404780cd1b16073c0e88d89246e3662397c1db00e63644397808f000600346c581cf03a236246cc92cb229d1cbe0ed808100e636440d889291b4a0974605872e9253072c6c681db019236740398d911252369c2ec8d9b157e0b0c15e8d991b2607649618da31946266c2bf9110957f366c0ed80731b2201940d88993a0221c6c651492983b601cc6c8806503620b143c1d0110e3615d66518d9a8397076c0398d91036207240e381cb1b12362c8f38d99011e0b0c84841db8206041c0ed40818b7e03246ce80731b22020467d826f1b1a24a4210841f1b4a366c6d085c30b02369c3c180c91b3a01cc6c880650362264c55f90bd0faa204c3f084a1089a13ec29285750ad2368a55fc0c91b3a0f2c0398d91058636640e881d92421264e0398d9100ca06c40768d9f13360f1425087e50fc21f0c3ea8ee5057a0adc6c78d931b2a084c149827c925303246ce80ef01b6380c1fb4081925201cc6c882c3047608dc6cc8abf010124a66cd80731b2201940d88043194624a438b82390e8a1f54047800d1b1605740e78d888f0702440498d932586367a064c0731b2203246c481d51b320b0c0d881cf1b16023c0e48d8d020e01944c98cfb080a11c4808900d01de03b43c14993932635ea6d6c3fb2231264e23880c91b12073c6c5808f036201cc6c880650392363408381d51b320b0c808900d01de03b41fc878387ce484c2df865b1b4d03263c18d8d020e11c40398d9100ca06c406d8ca119f6264c6cc81d11b16023c0648dad202240341f383f9011136b60398d9101de0b1415e8da710d741fc6c940c98f0636342388107194233ec0648da100e6364406d886a93271e0c6c68471020e328467d80c91b4201cc6c880db058648dc435c5c525a236923c1c47100e61e0c6c840c988e201cc6c880c91b1a1e0e13781c7039633ec6c58d99020621aa064c40108e201cc6c88065036233ac083858101921d3c80187d30fd21ffc1f183e72426128428680110c66404415b9286819301cc6c8899301921e0a655c47d195636726bdc0db011132ae24084791b4e367c1e58f0e98170b0c6cc80c9157f3f8403e492980e6364403281b11ff6023c6c581cf03a21dec6cc478386363662399d12b08950406082810103b736341378cfa819306c40ea81d11e8e3622040c1d503a2076c6c44073810201cc67d8d571b5901ce74380810392363407f81d51b3201cc06d80ed00ea1c5c38f87830f22032412490a3040208446c98d8f21a64de483d8d948193355c040c0731b1232ac6d3808119f6032449487328103302c55f80811b392afe6d28dad1956369c55f8d7a8103302c6d6831904de36346558da71b1202043a48d95020a4b1c740cd431b31020606d8080981736b418c8cab1b4e362406d80ed1d02367480085bf0496008401b8c0b01093a060768abf198f177c12540c99b1201cc0d880ed19f61ccc07f80c91b42058c7b4871d00fa01d420d8407008236946ce92b51b1d32ae66380db00423d347408d8901923f8c6d047339b1a072c6cc81cd1b46071c6c580ed1d02092466383191b4e3fdc24082c70e9a1ccc3d6810119553a066c681cb038e086c10c836a819333ec03980ff1d02369c66382111b1e010403a87170e8a401c0649320a00f06c48384f47a3ce407a740ccfb01fe01cc0d892ef12523a040018005008240746c782bb200e49946ca4e8180e624a407f81b11d0201d4006921c9d03018403981b101fe24a48458ffb1b160b1c0e88d989af71d246bd4dad81b603b4967407381b603b403992cf1d023d1c6d680729e8f03b41248037049e01cc7a38f110bd641ae6bb8da49e8f41ac7a35071a03e07448f34f479b3a03b4124802101b601cc04290a31b2602440d88da708fe0b041fc826f22fe36326d6cdad0b7e3d1c2ed85df1b4e3674800cd9b063209bc6c6847f0786041c1fd92c707ca36643e781d103b23da48f381a11b453d1e1238da50e9235f26d6c0db01da02041254c0b84de36342118f111b42366c6ce89931ed63b3a039c1b101da33ec0399215049648841278d8f264e364c18c8e8b1b4e02441608d891b2e0cb48008d8d23ba040c0e391e7203901ce6d68da519f616fc2ed85df1b4e367423f80731b1207246c680ff1815352617d8d9480e736b46d285db1b4e177c6ce847f19f601cc67d80db01da09241088d8f04be365417e8cfb1b2e097c6ca83b5074a40046c640739b3a369c2df81b10632058c3a787d307ce0fa40398011002a407416382c11a92) (ReplayFast.packedGroup 6 0x5ce09686671b2a0b2c6c880650ba204a46c5808f0eb605cc23f81db0e6105ce0948d8b025a199c6ca82c91b260b2c6c882090ba203c43ad8119006a1e143a9827502e6187c6c2441b883636822e8c12d01e203740948d8b0eb6009c01680c7037e06cc0de8da31b1a36647ab826f240e0b5c6d38cfb1b2a364412c84ef1b3a3c542038e76825b00b4433812d1b1a17846d387351b6d04b62f08da708fe04a46c581b3025a367c016802700e6219c07980f50fba3644032808f0eb6046401a90bd0eae1cca096c5e11b4e11ec016802700e6219c07980f50fba364403281291b16023c095875b023204b46ce8f7f0ba2368a096c5e11b4e1f746c885c9025917864338658825b04b4016802700e6219c07980f50fba36440948d8b0eb6046423b85e11b46340c0d98d8d04de35cc95b8cfa9a07340c81745e180ca023c2e8c1bf217a1d5c956412d805a009c039886701e617846cc812d1b4e199c6ca8d97065e0e945b5412d805a1f746c888671af63694096812b0ba2196a680c32f1b2d219e0ed85e11b3234046cb832f10cd340623680df0bc236643ee8d9100ca04a46c5808f0eb642f43ab8d011b4e199c6ca8df705f9340608c8d1c8bc304a46c581191a0234843ab85e11a3b12342438da3255a367a2f0cd210eae34040ed81291b160de43ee8d91025a04ac01680331a5216fc2f085d11b3a36946bd8d1d037a1d6c08c80351a8205cc23b8d858a4a112c6cf4d7b80e6096c12e8d951d3e33ea694c65b1a0134860ed81291b1606f43ee8d9100ca023c3ad91ef217934060ed8d009a3b34746c94d019b4e04a46c581bd0fba3644032808f0eb611fc85e9011102640346908d9d1a02366a690c1291b1606f427784e51b4636843768e7488ff04ac094848108fe368c7bf8d9c9a3b4b2413e47dd9aae1f722f6c5e50bda1a52685c03304951f7601982488eb71d6c159803304921d6c3ee8da7058e3a023eec02d0566009c3ad8035003e00cc9e784b7049617a62f185e88eb70acc6c882c51b4e19646c882c51b4e121c6cf848d1b460af46c982c31b3204641af8d8b0a4e4ab43ad87dd1eb6366a32ac55b1dbe3f546c5811909ca367420286551b3e3b1c3e58753255919567ea8035065e3b7c1598d0b1b2a0e9432a4d0b857648446d34c9f838a219c1978d9898170fe42bd847303b61fa43d784a1089a13ec29289930ad12ede67d857b08e6076c6cd8ca313261c5c390880d0fd215a47938525089a13ea4c9c1c3037e07146c48d8b1a523662278c0610af611cc0ed87d50fc23c9c39c844d09f6149406a42c1976a368c10d821d176e36842bd8da70432364c160809108ea076c01b802118160fdc1fc84211b3633ec030896b1eee12cc42984f11b12070c4c9496b88ea367c4cd87390c3e0f144b54c0b9b4e037c1f691f5082e43ba604c1c10e36018c0ed8e8d1b261c5c3e4800d002a1f5416182b91b2236546048cfb244216fc2f5884f1b39302610c92212146176c3a44b23838200148328abf83b601dc2028419082e36746d28da11d8a2eda002c1c100c6076c0018009000a01040ae8d8f0e9e400c90d87d30b7e213c6ce85eb1b4e251623a82c72021192e0328d9301221c5c3ea8d97033336640e08d89037a362c0db8d8d10ce429c195819906c50f4612c8dd683af15fc0dc8d9d08e2075c2e08da508463684322931483af15fc0dc8d9d08e2076c3318da50846368498a864b0dda075c7388d99012234f219ecd9b1b3a0f0c238806701360fe40ed8073090a25146d38abf1b1a0cf403481131d3e428485482cd1b22364c6cc85c9036e4c2c746433d813612144a28da71b3a366c0398cfb164616fc2e48d9124360b2c8508d8f00ba4884998824b1b2600cc7ef83d1067a3622591c47103b6457a55fc07304de04542138587195207f24a2cd9d1b360b3c4a28d851b1925160398485059e3a7c67d847103b625142df915e928b11c403381db2586445c6c98d99012206dc15f899292531ebc3e98d9b0f9a3b3c6ce47cd87f216040ed87cd1b4611cc0dc86658942113433284fa8f9b391c68283f90b0207740ed806f05ba108467d81171b36328c38e87210ede1fa439c809b1a423d5c68581e68e73076c6cf899b08de1282397c48b00e60b3c74f801d004a21646d246658a4a15a2232c0ff00ed09ce13981c5037236646c68df7225909ce20281db08fe019c1608091217a1f5439c8f690e2e1f4c13984650b92364490d93311b1e0c6402080791b52362448981a088cb0244160847f00ce076c3e6427380ce076c39c87d3245d075e0ed806704de36346cd81b907f6403a0e5c2cb05f609fc17e84850396367c84287cb0f0a075c6c982c10c3e09ca0ebc4851b3e42143e98721080a076c14990a31b1e01041c580791b323a2c1638d8903823f120eac2c11811072e2df81cb1b220b2c17e82fb06e618ec4a941cb8b7e17248e98da6836336546d286651b4d033623283e2810302040668da5004621646ca8e4104de363408283cb1b3e024c6cd8463133611bc26e8da10b02102c25089450fc234743ea40cd81020f2c6cd846313361034515408197c602046c885eb0bbe41aa064c6631b49020624484ef1b1213a45f185bf019a076c0408da50bb217746d382c5193e48dc6c5835d1b310206066848904de363403980250102032415982b71d3e)) (q (ReplayFast.packedGroup 6 0x36943b983471d0e01dc1988d9a868f1c5c3d3916286630fe41ff8411195636747d48da0865b36546a18d99063204048b187a90e363a2216dc2d126610b4e89a8da285a3365c128c31906620cb41948d8916463662121c2590202431a11fc31902d506866d285d91b4d05ce3908259056e04048e18c0b1b4613bc0b085ed1b3105866c481c10ef5057e87b8d98826332a46c6408185960202096c1b9241d001e0038d9d08e204b40b08d8c825b001c6ce81311b2235cc016802702be369c0d08da3191636540b9826f19f63cec2df812d1b121d6c03181db048644040e091171b3105ce0af8da7026236440d08da3004e00b40b08d8d04de322c67d82591b2905860af8da70486076c0968d890eb604645ea415f83b6001c6ce812d1b12007c3338d9502be36346508f7d19f5057e0af86671b2a04b46c481311b22076c3ad80071b3a1724169415f826236440038d9d025a36243ad81db02be369c2e492371b320b346db415f826236440968d890eb6046416d82d51b32364c0e0831b216504c60af8d8d04de33ec0b985bf025a3624031825105963654080875b05a2364c04882d71b320704808900d02c2362c098812f000e36741f386b1081208fa0afc25102e60b446c980910eb60b2c6ca8101025a362403182d71b32070480890030232007c0af8cfb20e6021a0b9c25105963654080812d1b120b5c6cc81c105a2364c048817284a305846c58131025e04b46c4875b023200cc0ed83471b4e17a41218251063240740e08bd11b310d1e0038d9d025a362408c8033068e33ec2028d0b0b7e0f9c3e78f6904920c649518e80868f05846c58131006a007c013802d006609241258bdb0baa1d246db423f8d2a17546d241b18af212820d0c033036236440d082d724de06840968d89038605846c5875b0232076c80e80911b7d06866cc80071b3a04640968d89047e06843a787d3200606c46c881c300c61d6c0ed901d1d1a487a11fc1b11b220c6409680070ab605846c5813100664d4c12641b1825a362411f831b0362366211fc0071b3a08fc6d385c9025a36240e1875b0232076c885901c836306c46ca80071b3a08fc6d385c9083601cc18c83471b2d106e0968d8902320b241668d931b320c6c2f081a085a748dc6cc8d97074a411211fc23f048705846c58035048508fe0ed823e836304b46c481c30eb6046408081b119f609bc6c68fe90122364c0b08d8b025a362408c835f1b320c6c0d090c922c506c6080812d1b12070c0038d9d02c2362c3ad803504b206c42e48da7047e090e0498d9f090e05fc225423f825a36243ad81c302323fa20d8d16b204a0fa20b0c12d1b12023c0038d9d0eb6076c2388fea819742146cf40819a860922003c0cb19f605842df8007025a36243ad8035004e00b40d88d910636366404080c7038606d40dd8da31b1a362c244812f02620d7c9038d931b2a082412c823f1fea1c5c03e83f90bba137420d8da4810304b46c48007036236446cb831b1b32032c67d808102c216fc18c875b00e6090c1698d95068f0e941ca42d3825a36240658cfb02c216fc3ad811902020964871877884870b341698d951b26040412c8d40836305840038319006617ac2ef903b0361032e0b083ef003e021a040c0cb01023662065c161000e04b46c4831b1b2217ac6e24081819633ec2368027005a01cc04080f305b63712040d067010211cc6d140cb819611b40b08007063200b40198073068e03741218da504ca09746ca90a11b210d1e1248d9104ba3694121c5d91b89032e12180cb01a205842df812d1b121d6c08c807d203e3da43bc8d910bd6177c6d38da525de106a121c0d1025a362408c906e82c305840968d89004e00b41218da3068e06d40e08d8d1b32481c6ca85ed8cce445c6d34347825a0d1c67d81db1b12046480f857d9ed21c742ba4347806a05841218da309ba36841fb83f9025a362408c826f084236346d28d9b036a1604331901f1b4e1d3c39787e90f5e36543e687388487076c01a816107ee12dc0968d890eb604642ad81c308e6090c67d826f0842107c6c68da51b4213dc2c88fe90afa1ab445885fd1311090e01a816107ee0fe40968d890eb6046480f8fe91ed2000c6e94161825a36243ad811908da12242418da31b3e070c04981db1fd1001e0968d890eb60464003846d0912120c6d18d9f0386024c0ed901c800f00d439983f70b7e1d6c0ed85ed1b4613746d0808119f61d2c0b084171b2a1d347b483471fb21c746c88077000e090a3a5c1611ed21c7423f45ed83b600d439983f70b7e12dc0968d890eb604640e18473203a023c8858d8b1b2204bc2f6473382c23da438e873319f61d2c6c883471b2a11fe0808574868f00cc1a382cb08fd1d2e3998cfb02c23da438e874d1fb20fe43ad86590aea365406583468e6705843a787e907f209bc20f8d8d1b3636842c08739125236541a3872f1b8917462e880788cb309641e885d1800e08f20b0c12d1b1204640b04347825a3624031875b0232174416682c91b32364c0e08091068e076c80845e18e96456a2e8c12d1b121d6c08c8035004e00b403980f31d3e03d408a8cfb1b1a06d40ae901d1ed2023c001871d1b1601dc097813107f210642ee8da488ff11d46d385eb049505ce3ad81190066407418c824c825b04b40b98da705aa04a416d812b06d5) (q (ReplayFast.packedGroup 6 0x365c0ed8d95019601bc098826f1b4a032467d806100e6364c04882bd20121ddc7ec825103ae03cc23684890e6e368c139cc9f255636220ebcd930136238c0eb8d9e84a3364c04881db019233ec03082cf059a369c6cc81991289075e2ec8da70c3e239a0e5c4091b29032e0658d9d026201cc0e58d9f04a2364c04c90a921423644139806b1b12032467d81d71f8a0b0c15141d7836a07040eb42519b3a04c40648cfb0396367c84287d11fb20a5c1558d91057a456c1288fc505eb0c646888d8885570a5c13580cb00e601b416591d723150a5e0e58d9f1b3a0a5c8208d90852f09ac09880c919f642143e5878504120af47e290771b2e369c0cc81d5059a41820e5cd9d08e2032467d840503b6032c0988061039609cc6c982fd1b2e0b346cc81991a0e3a32139c07325be42a20e5c0cb00e6026c8508d911b3a04c40e58da7059e03cc0358d8910d6094623880c919f6076c030826b1b2e0e946cc819906363a343bb915a839711c40648cfb080a076c0988061058a0a5c12a8d8f1b2e0ed41d28d8d1b3206dc2048d930c963a34806907d07c9032e6ce80f104a20bf484c846d0262032467d81cb1b2232a46c680ff04e6369c24684870196368c6cf900d01264834151cdf71b3109ce0648cfb058a0a5c12a8d8f1b2e0a4c1d28d93033209cc7e2833c852f032467d81db1a6d032e0648cfb090e032a0e5d0990dca1b841378da512a6176c6d380c919f6072c6d182731b260b44851425181e20aac17d80f1019233ec17a82fd052e0a8c6c98d8f04aa36446cb8f49074a36346cc82511b9a40ea17ac0f107110aae0988d9d019233ec155913120ee121c6cf90850fa61c840fe80411b1e0a8c17a42ab88da36740648cfb0262076c202870122ce03c46d388571b220aac6cf84851b4609cc6c992b107130bf417ad1391b2d0aae2368d9d0262032467d840503b6459c3808da710ae364421881cb091d07f6202807a83af075c6cc413182624e5409890771b4e0aac6c885c91b3a16fc0fe91c31b3e032467d8d931b36187c23d8043081e266c8e541fd87f20aac6c8826f1b4a04c483b8da7058a10746cd82f500e601bc8548d93019233ec02181db1b420aac6c8847503fa026c07982cd0c9601da0fec07312d615e42c081fd1b190bd624484831b46367c04984f082630aac6c885bf019233ec17a913105f6369c15982cd0592366c0218131019233ec20790ee8263032467d83f903b611d4325846502610bd61558d9104de36940648cfb00c201cc17a81db07120eac6ce806f1b36010c23f8d9301220af410484f11b46122407980970136362c6cf84ef08de0f1473d8d8889e3366c20e8da107f2032467d899309e111fe037807307da42a21d5c2ab1b2216fc1d543898556364417a85bf071236741d5c5c90ca6369a1c4c5bf0556364403991c3075612241c4848b1b4d0e266d18d9f08de024c0ed8397019233ec03082c51bee366437681c50e6e1eb41c482390c822c5a1d5c06f01e600c41fb42ab8b7e11fa137c0c919f609bc2df82ab075511fe06482db19f50aae137802500e6170c2e28da71b3a0b3c155426f9b2e09bc23f80e920b911fe0648cfb00da364412e806b03b63664161816087570b6c6c842a790a6092a137cd77004a01cc16780f3019233ec2438d9f0916367484287d30e4210640ed807701923a1c67d41d787563632064c1d70b7e17cc2ea80c91b29075e0eb8da50bd217846ce81d71b4a0a9c6c885c51afa03262f08d9d0192369c0eb8da5004a09bc6c6806900e60b3c23f80f31b3e076c2388403091a0f1c6d183e50afe4034383c7e523f21282153c0c91b4e075c6d282d9179217cc153866b1a9117ce0eb8da50bd3044c6be45e18192369c3978d950bab075c72345d1810a477c4cb441b9b2a363c204c2c90e0d0d1e17d827f03a90cf672d8d9e819303240ebc33d1b4e075c6ce84211e1e008c04341d784de36341a38d8903b6075c6ca8e4108e206d42048d73124910260eb8d951c820d1c6c4847104de36340da81db002235cc066433988e206d420083390022249219ec1d71b6d0ce6200833883af09bc6c68ed1067a075c6d3433d84de3634039872f08fe36742f98d9e83af1c2c6cd826f1b1a10846ce81d70be6368c19e8d9e868f09bc6c68073068e36540898ed1083611fc2048da71b46138424284ef1b420cf438a8f4b1b1d106e1378d8d1b3e17cc20d8d9c8813156c1a38d951b3609bc6c68ed1081201cc23f8da70ba210842728859079636842c88f1108162bb47c18d908ba30d1c6ca8d9b022609bc6c681d7011111fe24382cf1d3d106e1a38d9502263d3a1a3c00700e60d1c6ce8d97084202240b5808701be13ac19580230bb90d1e1a38d9a881309bc6c6857f0b0239dc6d1434787860fec2388d9704de3634003807302d63f5418c8d9907c61f3c3d59162867306d4066433188e20fec876423f9b3a364415b806703b611b43338da7090e12346cf8da301260f1c6b98ff3000e01cc0dc81c31b1a36241378cfb1d8e1f443e98fd90e4208fc2e843259b4e121c6cf848d1b4635cc1e3809300ce076c23682191b260ad47f991330386071419242c18582331a196c2db1b2a13bc5da8d8908fe1c5c3a2824d04960c6416b816303823662128cd97065a09446ca432d857e024419c80ff0632018416e832d04ca) (ReplayFast.packedGroup 6 0x1c5c38e871f03961dbc3c88d8d05e606d40f086350faa023c8e0417380f2032c07a80c919f601d40cc800302e5072e1d38d96834305746ca8079001e001c6c480c919f601cc0b981bb0386362c6d181990e2e3fd40d08d9d1a76369c84383191f9e36fa0d0c0071b12070c6d1800f0cd6199c0d085ec8333032c0038d890386368c07a80c919f601f46b984171ffa36720b9c15d1b2a001c6c480c9178a33ea0aec079001e01cc080c0071b12032c08a8d8d036a03d40648cfb00c24cba03cc00f000e362406580f5019233ec03082591b2a04546c681b500e61f5403c40738122023c69e400f800e362406580f5019233ec0308d990382003c6c8831b00e5003e0078d9502023664098c0c919f63f246c780410196001c6c481c101ea018481d90a30436364c746871b157d003e08080c919f6003c12f825902e6363c1088d90801f032c07a80c919f601840038d891b32070400790110eee400c0988d910636066400992a2826304040648cfb026201046c78211019603741244131800e36246cc81c1019233ec03080cb01ea3fec007c1011b32001c6c480cb01ba0244001800f1b2604c46c7821302e6057438b8ff503324ce46c84199863608f20b9c0cb01ba032467d8259049236420aec0cb01ea032403a8cfa826304040038d891b32032467d825f0262364418d88de82634ae4080c319000e36246cc81c1019603d40648cfb00c201ce3c180cb000e362407a80c919f600342be815c801314641aa40078262364400391ef00f2032c00481151b1a03d40648cfb00c2365c1978d99036e0b0c3ea80911b2601cc1cb810080e704c46c880c919f601cc12a8d8f0012057e14982f880e704c46c88007063201e47fa80cb001204546c680f5019233ec0308073110a1c6c6808d99036e46344a285bf21a2369a096c57f0ad504060988d91000e0c6403c87a70196002408a8d8d071636640db8dc0800f00240648cfb000e364416d86b10201001e0658009022a36340038d9d09de368c0dc847309ca36842c080c919f6105c8ac807901ea0184096817307de2bb45eb894b02bd05ce5858bff1162057e11a87d4825b032c00481151b1a001c6ce84e51b42160427791591b4601e407a80c919f601845db8d9f025a08dc11d8adc800f01e43e480cb001204546c680f5019233ec003840508e2484c76383e71b4e367c2df92c31b260af45d481b905a5040603c87c90196002406e80c919f60b6c2df875909d636748f7908280f31c5c06580f5019215d467d40738196002408a8d8d01ea032467d91031b4213942708d9d1b4611c40dc81010586365c32a8d98801300246ce84e51b42032467d8417001236742778da309ca36840648cfb1b2a04c46c88259019603d412187e508e615ec250866b23f2199c6cd8da51b3e369c0eb85d902e5002600487170f9235cc6ca81311b220adc0648cfb019609647fa8007022e11c41f18017047a0c640d34009800e01cc0b580c919f636540988d9104b2032c07a83190012368c2708da1080e3a1c03c4009856e032467d825908fa35cc0fe8659001245243be4101819603d40648cfb00c210140804131800e01cc6ab816a8203440400181fc8197057c6ce8209019612244c98da28197032467d80cb0262364412c807302be367403781cb1b3247ac6c981010b7e40247fa871703b504060e58d990412032c0808d89038617b46d141018332057c6ce81311b22032c08080c919f613942778da11b46105c2bd8bb704861c1c6cf41cb8412057c0e58d9c841308246c9809902be367403780cb00e608fc07982d51a0908fe065815f1b3a122c68242098332032c0988d91056e032467d82590202018404890110e36076e6cd81d78086103c03d41cb83820714699419988e6368c06581311b220adc08080c919f609640cc81611b32057c6ce806f08ea11bc6d38d9f01363d5a0ccd1e102bf0f8406581311b220adc0648cfb04b204040398d3b047e10142388da7256e16fc0af8d9301320b54079806b1b12066443b81ca833307040eb8d9882bf04c46c880c919f6032c12c82b708e2040420292b70b7e34ec6d383e1047e06640af41d78386445c6d141cb80c244020ccc1311b2208240488471019233ec20280cb056e09640808061220211c40648cfb080a032c0988d91056e09640cc823d0efa3fd438b83d1001245220ccc1c105e904c6065813105b23412098c0cb05ba04c46be8da48263032c09885db1a0904c60988d9d01960b740398db704960c9440041318bbe0b042ef807309162002065c0c919f636541378da5019604c46c885df05b504c66ca80cb00de01cc0eb813108ea11bc6d38d9f059e026c079413183ae365c6ca80cb00de01cc0988da7059e41dc07983a525ed04c66ca81310396364c15e81db019233ec0308199012240443bb915b0632075c065806f000e01cc1288d9f013603cc1668d990636455a128c1cb1b260af40ed80c919f601840cc80910e6e1e1c104861f04e906660e58d971b2a448c0cc41d78396364c10482bd019233ec6cb81db1b2a032c03080f108da1224241848b1b46367c6d381d7193e070c6c441d781221cdc3c383468397032467d81cb04aa106a0e5c1db1b2a032c037813100e6365c0eb90a9039611b424484830916363c6d18d9f1b4e080c04992c5058a3f641398fd083af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c1758ae691c7151437b88e299531bdca344ca38d4234aa650c69b02824d0a64fc6170d99105610584151f21326e30990d89917121c22245df897604ca2e8c4211e22177c01b85d101ba092a46dc09911b531d6047909298bb0db41b14abf957e3d52625c4b309ed31067838f3d1d6523ae475800498173dac874457381220ad4808456b8ae615aa604c85321563b1a43ac8752751300e319885a97b73ee434794bc97ab48ec7294bd18a2644725e2c49d13f92ede351933c976b1a5c9f34ba98d42181435d4ba583be4bf25c4c613263d2dae74a8ed704a63aba5b3c5a502b92cae3168e729647166c1cf4b178c5a3812576c02d029d2afe5f192e4957718b47b149938eda400c8744989948e05044fd497b949e26f40a08a0292d7382c68982651bfd254e348847e92971a6434d8aca928b18b463e4929816a11aa48ad3c5143924363168ab291cf18b450048e38ada163a15fc2c3057e3a6a46fc72f14bd222e24b8c8290ef18d443242438616090a16dc04305b50ce6083833890c3100c430486b8c5a2aea433c09123fd215e2a28fb48ee700cc3b9485388ee4c42400c4711b5915be2a2856e8fbb03dc88d47d1807a3aea3e6c51123551d6e018875a8f57151c8c442ab833e0aaa15ec19505791ea625591c88f4f1b44a2447918da252d23c3c06919351e0e1fd8e628efb0dc4625477b8d364eea3bcc3cb27a91dde34c94388ee7007c5d2475b803a31723acc5a721291d4e9a583568e971a5c34d8bb88e93016c7d54739995a054a16ac2d522ed1cce34592cc834306842008ce68343068420584171ae906860d08f0c85af153c7c6424f85ae093a397d42914491c7e00c863d1e7d1c562a3935e8b3f167c37f470f8496486c2d485b68e0f107478747018aaa4d7a32cc78d0521195633383a08bdf18fc5c442478b4a4b4c84b85ee8443091c110464b8df615442cb461fa3e21aea2f9c5511f3914b62528e530a5a04d448a45ed8b4a52f22f5c70f248517a662682b08bc31aac30886c6873719841cd45d58c7a07ba2bec635107d15d60b68c46851718d414545738c86191466e456b99c2190467144f1837206dc63a44db813e3cc4148448f89f2048427944678c02119a245c37102f6534223fc343068a0b5c153446d8d32464a20dc8531791102635183e78d2e40e21f2c6d116550f4e02483d92212028a1e8c64325010eae2388ca0871306d40f14347934a49e40b391fa867b0374897432d9372292c0a089fe864b043405f431b88d61524225846285eb1bec94a42f389f6109a16dc4111d1e408423242d9a14a3f7487e42d3823a0eba168d0c121ee0d8a160c12303010af609181c703010aae08682a380ae02ea14bd01703f239ba144cc890c6e2d82142c055010d09d68a885b884e70f4c224426f8c663e42128c69b1e8109261248ec31d3209546c34249911635441318e7e848751548eb838b025248841a4423f8c16490c17690508477169430985b8846f1b7423542358d3e296a115c5730cd9086e7858ee2843300d4011814e84132d9c24c8b4e83c33bbc525407580ea37646e182811ba9076e36d86e30771072e0e38dc8834b1bec1ba919e8343339c2078d7e83331abc37c93031f5e51fc1a183b91d8a136a0b9c1c703ed058614490db0621057e316890c82bb18ec2dd413186ee05dc1b482990349045e3cb8c6c82031b5434c897a81a71a443448340819722cc60140c988e607143ea408186ea0ef203cc053228101d603a8ec9050a3a4203ac28705063a12039c6dd1881003e083913e800f043c14a9200800b001418c81011b22001c6c4800f019605747e48d8f045642da002c0c900e6032c08b81011b22003c0038d89019600146cc80751b2608ac6c78211010101d60028d990202364403c80071b12032467d80cb01ea08641af8d8b211600ec0208d8f052608c2002c0cb0202364403c80071b12032467d800f01a6033c07a82c7000a369c03a871718124c62080cd970196003c15b8d95058636641d28b6b000e36240648cfb019603d40808d8f20da1c5c3a2800f019e4d52080c00f0586366415b8d95074a0af40af8d9280f3003c0648cfb00f2364415b82c3057a09546ca8d991b26363c6cb83a502bd01e600780d3019233ec03c8d9905723654168813080f3003c069810080e7003c06581151b2a0ae46cc82b51b260aec6d382b71b22034c0648cfb00e641a438b4073819604546ca80731b3a003c15c8d99056e36446fa8ff880e7003c15c8d99056a364c15d8da7056e36446a18f28801f001c06580f5019233ec007817300e60684239847500f2368c6d38d9102c2365c9318d9880e706646ca80c919f609640398d90834303240cc8117019501ce0cc8d95001e032467d80731a1906660b9800f08e2367406880071b12032c07a80df01ba035c0648cfb08ea369c23980791b4636446cb915d1b3244546bd8da50bb23d0a0b9c00f01a2001c6c480cb01ea032467d83191b364194651407988e236740648cfb08e611d46d18da70bd60cb2039c21101960374696824a801f003c03c8d9100e604066a180071b12032c07a80dd019233ec1278fcb1b1e097c1318d951b4a04542ef8d8d19423672039c00f00e604040aecd950196199c2ca8da680f301e400780071b12032c07a80c919f601846748ceb02ba36540d0839702e6) (ReplayFast.packedGroup 6 0x2b060a0846c928325044764abd8a8a1b9a55dc50315f9086e183838b0032086a4bfc3070716086ea2a91d727fa086a2e8c5d108510e4e1c8839301e525561b782ae929b14144fa44d38e92134a455c8ab01e525068be92e2927f0c1c1c593ff28a924e62b6946e89b718dc26d45df82f2177a497c37904d6331a495c6d11f7d226625a8898924717ac28d491b8f2a531481449198ab61534287858e81031bec0f880808c9707c432548dba7fa0d222eec3cd0bb9063e0c78530918f12ac44c41f581be03bc0fa48c19182114c2278dda91833bd422c8dde9177431415448b386062aea1d6c3ad135d22ae0f98596914b043c05f40098012318244fc00911b5226e0048ce68bc700242f145e5801217923a4c0090e9109d600482748b5700242d5489980122b021a3c009068d225600492ae911f002494c48838012454243ec00927251df6004877c90bb002461647b780122e0a389c009179517ae00493ce8bb700249f245b7801242a2258c00924091186004920688a3002473041eb801207aa1fac0091ead03ce00480f28073002401c43b7801212c21d6c14113e90ea60758e72855718f4a13428b8f1a0a2a152c12b1fa907b62818e7282ab1a841f340eb8da61b4463940e98c3216da073c371236103660ef8a2e81970bb42f540bd8b0a1edc43b406f808603fc8f2406d80124d9c8cd82790bb501ae31c81fe80d30aac0cf814f02a6049c7dc401b822a4e52004c01b00121be48e6889880570f0c1ec401b8036220a013c6750cfa1c4a00dc899005607b4459801b11560fe4447835111763354013889f114a348ca28887d0aae226c460916f08a2082a013ccd5003607b4013854b00d900ae0f688b300361b9436e86e111560024075802b19aa223c44f88bb0a06514443e85570a96226c22188a50daa129403583bb06f201a444a8f1f12fe21242cc879f07ea4b84309935680d303ac073857700d101ae45288ab0a06223ca28887d01d6039c0b2806f112a15dc035406f8a063c7c42587ed249e379a00dc01b03da336a036c8ab25ea13fc45d9297113e01b4a2288c6803707b400d80cb09fe21f445d889f00db5144447401b803607740f688ab1176227c460806d0ab615748c388a480db1a7c66b406b801201bc036806b00d21ad48d783a710b9009e037806b2885006e0f688ab07f2009c00d80bd02aa22ec44f88951a46230478f884b100600241ba81a902da43ec97188a4817b00241ba801b004e05540d781ed116602f406c829923ad03660048375035e0364152838b01010366004806d00d603641db83ad067d0366004806d00d634441d492d8817b00241ba801b004e05540d780ad116603a406c806f00da01ac17d80bd12320ef41a486db0d2646bc770846092330e2c00449038c6639ca457ce191a32095470941ed8a2a22ec8b288c10ab6501c0f688ae8d9b151c8da40098d9a002444c930706a91b3644c8d0d0d9923b61b8932291c311c41f145f58bfa17d246ec63b1d7d1cce2b6928483db01bc035916525ca156c0f646cd86aa00222fac6a10c5a190430f45ef86062eda063c3770c762e9a02fc0c700ed002644c8009113e017c1cac54d26bd017e004889f19b62262004c88f11320fe402f80090bde22cc45d8d230bea156c1ca869f11810e5635e88491e460e5446045f58d3201bc035806909fa4d1c44a84b328663c7c452822310961b5440e862b0b7517be28a85ee872b01b40358abd26e60de41ca45ef80de01b403588bb22ca4b942ad88c103da22bc2fe932906f20dec1cac33f112901a6037806d00d61ccc8d7405f80da01ac02f873319a252ba02fc6cd01d2039c1ca85ef001203ac06c85f505fa196ca12837b00be01a2366d44f0bdf03a406c82fd0012039c036806b072a1b342f7861501d203ac32d80d905fa238449188dd0c8a4be476e48e1801217bc30a80e901ce0e54075865b01b20bf41fc837b00d11b3649588ed05da392a034c06f00da01a476a8ef11dda359475382ed05ca0bc478a45ef8d9a03a407383950012017c037806d123625541bd85f50bde46444a64009925e00244708c9f127d23866898939001203a406c806d00d601a447082fd17522eb4425884904461e54791890312320cfc1bc93a91281240ea2f89029a27184c00480e901b201b403488e105fa22fa688c06d00d22eb22f7c06d00d63932004c0091281167e2ce859e801334442f78009125d17be037806b22ca4b942ad92f50bde35e2688c92f0a2a24bc037806b22ca4b942ad85ef127e343630b8c968bdf07b4a03893883db01bc0369357281617ec2f740ab83da02aa685c3610d29341e35086a315bd218687a88611b05341611191a48eef1ddc189867f0d0a46e228fc6170a3e1caa48fc467123e19b2681c61718fe185c3638d018d1216e267dc6890d16147c7c5458d8b1a155c371846a99d7198c3358ee899d34134386854f219d339e04b93a699c7027c0024ce186de0ac2492c5d10509033649280110199301e04680931b5d14d629a8485180d337698b901e8de3190c3784cc786de0d8a64dc46f08a6128482180a498c312c426945e589be31822f1c6950bb712ec25c80388ba301547a680dd242a08442e885db0bc6439a2e8cc9b0ba2179264dd08d00aa3d3406e8c9b2429179602a8f4d01ba485410885e521cd32ae31e81fe95cf)) (q (ReplayFast.packedGroup 6 0x1b445a04d5b879a13e26a7c4eb0689251e04d80951182251a6a3cda309ed345e5058239147d261e6a389869a2b345420b840b1ab534566a78d5e988b08e44dc4899988a226401c499b933647e471c42539a2a094c68b4da381de3f926d0c49d092e2bd26cfc4cd0dc216ea634c9d70a0e2742629cc53093231a2515ca2b093228ba6cec49d092e28f26a6c54d1ed917062e085c30b8a3bfa2e0ceab0b823ad26a3c4170816351a4c3cd4d081e3ae21ffcd4d1d720ffc75e42938526261a6cdc03f007a0012430c0ff03cd0bde17b8860881b366c20c840d1acd366e6b6840f1df1364e6c9930e9b3318e48944ceb99d63c5c3338ee69b2f2be42198b089b2b18449344d939de64d626c8ceff1d6a17147834d8f97ee0d126c6c51512712ede2a591be895f220c5db444ba8fa1aea004d2d702a2154c31c84af08d60164004928f0172037c2258f8e9b171a7c5024d898c662f926abc56d229a12cc6ab4d8585da2d526c1cbd30a0e2f826bfc099012a48e26bec3d701d535ee59e83e69af34b5c947822f001135de37e85d49aeb026404a82ae9ae74a846a244c58c2613126b2c59b0c9a0e7a6abd09d281935464a2881c9a931adc30c4d3d8da652aa59dc62d07cd284e31c931d2349198669e8a131a7a082c3518a250d76212442a8f230f7629b4a088b3b0cc23e4269ec20b1a7a18b46a1cf91142d35067c88bf29a7b082c369862d081134ee4fc850313f934de34b8d338c5a2f32696c5a50a35246e35186b91236212a695c7731a5305ec0564b2b8da62caa691c6d3081134860a6814b110534761ff8d6c867b0cf42284d19a8ce26a20bec02d02f92e0e2d28b8299f71a6c95d406da4b201b2055c3730155238e28b88e2825b11cc0964ca38c5a328a606c1071819079608381e4875703fc1d546058c5a18124c5c6131315174630985d081cf152c0734cdf8c2e33ea3b9c0350ee533562d3882c980f023c603453786be14da607c6d3246506661a58198912b018c607470f812a2252187c2cb0e1d04c6187813098b3041474e400f8372003a096c1b9025930362388fc083cb06e40f24b27a7c23d92302c6051f21223e974888e961728742828a18804f082c73980271c112b7e2828a5095a31b4c53645f9806a0fcc59345f187de1ac4255848f23550bfe85d928284170bfc2fe860b15a2134c56f85f10416134c2fd85f895a3082c56885fb05fe134c2f885f98bf20062262c5d1098a262a568c5fb041617f43058c5905fe134c58986d315a22c2c6064c598c5a2c4c5b98af685ff182c2fe820b0bf60bfc4e94c0d8d4617ec55d8c0d2866341466f4c0d9576533a565c6db0dbe0aa20bcc179188d0bfe28a8ab085430a8417f45f18be22b2c56845f18be2182c2fe820b09a617ec565911f16ba2c2a565c20b0be2497c370935f041517c62f88c0d0be2182c567850315953036500860b09a6316456245f18be230345b9820a981b17c4305820b09a617ec57b89c5181a13fc5584c0d981a304a585cadf16261b4c34b86d918260c0c3ce84ff16160c4262cc6a32515303636886d3167a528466c45f987de313c2d285f90ba121f60bb803882fb0dbc01a801f10fa176c13b817d01e52f2e252924096831b4c59e850319b12c9e25a84f29637016c01c4af1804602e2563c6d10da630322e8c6b124d5082e10585d092472f2c1544819828248f2105c819041617ec012863b18b216949498922903318240758697164e1b643ce881919aa088ca2f8ac69033182440c4aeb82da064217bc2f7080610346ba45f38a1e192a105c5a5041617ec563860901d639f411184d30d2e182c56b8af1264a517a105c20b0c12182c575420b841617cc3048b2709a603ac34b881d0f6628245c08a1905d62cec51b479782a600122f9c20b0a0a2c9c2fd8b1b10321e5c563944b0be51e5e28280eb0d2e1e5a40cc4d3103117ce98f86db09fe17cc00c4b1b8416134c2fd8ac70a0a1a5c5fe822316362c9e316863516812c6e0758ca10db246ec543420b99aa088c269860916362c9c5008b990c62082a593c22309a650cc40c4b1b964e50cc58d4d1383e20062688c10f054529e69108a78885710ac96949458c662512686c05900b606ba26fc0391106137a568c60b15a1337e2fe8b5c8be3182c2f84c2d896e30b2585c2231615336e2a886fb1f25335e18392089273453484e893896bb18b43198c9490af1b443698cde89a7182c2698cd68b2b14548a688570889134e26985fb0d66169466a8cdb0b2a2d72673c545237d091e98f86e10db6165c123859299b718244e444d38c16134c66b4ad18bfa2b42585c5b90b7a1a3c7c44abb8c1617f455d8b0a99af17f44e94c658d120d22577c03500463f0c31d8c6494f3092c16582a88be317f453c8b0a8ba3182457744d38ba2134a2cac0551e9a24942ca85f08ba3169435985fb07de4b4c2e885b889a7134c2fd8cd18b4a4382123c4dd048d134e2d286b319aa308c7e18cd1095600942fd85b50dc2134a668ccd50d6e30fc1118ac70b4a17ec66885b499ab17ec5fe421b902a086a668c62b0ef531869af85110a8e318427b4c73934618c481f4c65804a17ec44185b498c307640ac4c2d8d6a319257ec9b903be297253ccad114f2514c57e4bcba89a0ab25dbc71325212ea614285bc9707169c55f433385960cca215c9250855) (q (ReplayFast.packedGroup 6 0x1aec4258af7103a1b543698b0683db234c0f6801903da1c2427f864b0cc11c260f6855114e21ba40f6866106ea07c438488dd0416246a46ec6fb2432082c5008c2b15a91c2690c820b0d461ae442686970e123e1441f470983da278433046e98e1207b43748019064f237419388058aaa05746908ccc8e1307b433085f30dd31c2418186a303da1ba431d8a7f0cc22a04921884b19b605742cc85a5150a1a8c34b8503100a37cc5434a818dd205742d2859904161a8c35c8851104a212c4148a7f0c7607b41bb8f851502251457f8da904d6511c30f4a8184161a8c35c884b0d2e1c2418186e902ba166442085a514fe12945408c871bbe3212543ccbf1bbe32f2542c9451c1237f2540c6a3171d29fe37488d391a607b2538c63b1eda1982374c1ed0032198437484ff0c951ba60f6866113c24864384820b1ce21ba460949e1803207c42a883751a55234e2a5817b1f4e0572366c1410b074a249c586b8886719f473941ed8b06082c4f081ed0d9a2b1c5398661041629c453d8ac516ee28041058a7b08662c646648b7e88670dcc31d8e4716f210cc53f88d316f929fe31d8b89092e2dd253dc141176929c65638a7304161a5c5488a85151229c453d8a7f107e0f9c114949094f719841b9863b1c8e2a2c2198a7b11a62a3a53dc63b1712125c54341ed93c229cc2c181ed17da12645ee4a738c5a36220f6ca7313c2082c53d8b7b26fe07b253dc14128a62ed43698c0094e727845448499151927862c1820b0d2e1a8c35d884d13c2251459e883e93c3082c35186bb10961e543848d3914161c2410586a30d76212c3ca8d39109a1a5c4f094d514f52786384820b0d461aec42587951a7219844f086fb109a0c0c34b915314e62a0c1b9863b157a3a8c5534a738416348a4f0c20b0d46160c4f089451af5278610586a30d76212c3ca87091a722784505c62d0c662a7a4f0c70904161a8c35d884b0f2a34e44288825060627845398a9b153e454c2338a81153a18ec5c4849d15312786384820b0d461aec42587951a72213434b94d509322aaa384ca010c5a082c351937f07cd1b365ee86331a81160e2c1823b0f52082c3668ae90932282a366c6a30d9a1c2427f8cad04161aec425879513c22ad435186bb10961e5463692190dd20f9a4f0c6a309fe32b41058a0110d22cea366c70909fe160c11d87a90416341c35d884b15ea2784564879504161b3455ac15d0d1e34c2384c58304761ea410586b70e1218ec0ae85bd0d1e1a2479c8ab7161a0b7435f884b15b22b7455a8b2b09322f9255acab517c12b765be85f514012b666fa8ad91bbe126451f4ad98932290256bcb2b14012ade3d4820b0d7e212c57a89e1156e2b2656c8cfb15c12ade10587a90d7e212c57a89e11cc22cfc4ea49e189322b22384c20b0e12486434b86bf1096278455b8add165e33ec5944ab7963234f450049e1956e34f457047098f52082c35186b910961b3435186b9109648643848ad715ba12644f04b0d961a0d445b54b0d88460d445d647098d2e1c2456e8b6519f62d22384cb9f25762802366c7950d46486434b8709248e0f9c09a86d50da61b3257acacf161a2bd2574c69717c22ffc6008c250d752ad667d8c008b071ea41058bd30b06360c24c86331f2230122c1cbd309fe2ba43d48ab51cc6082c35186bb10961e5434b9247026a46dc2c14ab5956a18cc351849701d637f25e9c7a91d0231445f0849d17a531467408ae91d0a314424e8c5e98a312743168c509d0b1a8c74087a92516323a740c20b0f523a1c7428e809d0f18cc574849718bf03ac6094c258c5e317a574cc2515d13a16319849507512ba63d49390956b1ea41058da101d62ba43198ab4961b33ec58646598cb21e62740c49717ad39c63518fb118d92ffe35086a317fd2b76114877a95af4f8c73846cd8d9a2c1a55ace7308122b742838ad68e134dfc55a8709159139fe31d82b09cf70dcc8df4e779f22276273ac63b1a9939c69bf8e729cc718b43198c510a0e323a730c62d196718cc5204c5f979a212a2c1c583103922ee34b881d182e1b4c64e44c189822d1460b8c5e848b488412288ba95ff36a44a2862317e232cc1cf8afe9903236c9644c5f9902125c62f4e5b94d2328c5364e4d8a2a192a596d22116592b7e56f8a369c9718642dc4e478df62af2720d24d074a0d8a2cac6fb0b2938e631691e28ea7070c3a94b398c5a4daa573cb3915cd05560aa8e72843b087444180e30495384e44185e282ab05540f04e119fce430c1564e0394b210cc5214df794fa2be404f8ac29beb297c52e8ddf14212ce61768b3899a7180466942a180b20a82588cb11052137ce252884096730ba459c4ddfa38e51f423349b1893226c2004c6cd00111a1e2cd86410d0d180e31a86029bb718b43208c0e9bb3008405c4dd781ae02126d5cdab1be60012515cd9d145507f690c8e72808301040fe4dd591d638426e9c1551f2229a240bc81710b5373660b91791b8b1a8453446f38de64bca6e1ce731b83141c531495192a230ba6dfc0ed04fa0d8c0e883689b6f29ac3218a6e9b5f12445134da59b4a26f26d6c4b5272d36a66d4864327b100de01180370136178c2234da9a78632e26d3c6d120a92d6631a8b5898a73c646294da594c2077c51340d981b228626d1cbe31f2d357e8aa90eb06c92bf657e8a229683) (ReplayFast.packedGroup 6 0x212c3ca87ed103a2d149f18c7327ed160e287911c8ae327b4521815312f602fc67189bc8a6f20dc04e878b0521130631a86010c8a130226bc635098348ac30e44958d321a6c421447b8716135c359893e886724d452f442b800a23ac1438e2288130c2c63143a99c6e347a0ccc30707160db40cc4391829a46521acc431219d0d063228da6866715ac6f78ed305063baa0bec39302f90c96914802a859302d465542c58d26179214bc40917e5088654186cd16ad087e3de90e4815b143c05642038da220fa0fec94d13f107ce01a8c2c83db16b4110416599be147a0aac4ab18c104661ac853681d3184c215406980ae01a2069c10f0e1d02b639c91b680ff0ccc1a4406f86ea4b6a02ec377176d006e00d85a502ba0172032cd93128d017600d805d0b4a531c0f6405d803608ec074820b2432055490c82c90d7e212c3f684330981009e3198b508037009c074807f01a60ddc00d93df1009006e00d802701a60ddc31d807f01d207b410586b7132a0574122868903c21eac1aa816711e2220c2c183790162217c157826b1cb5006e06981ed132a009c35b80e900fe082c1bb863b015a0fe432986fd176e30547c2815d0b7a091434487ab06aa23c400d842302ce220c058859300b9006e0ae83770c763bdc74a8f011d5e3c141e28203012611ec03282c5003602c40b28fe7110639bc6b5811900dd006e74a804f055e0ac46f0835f0036115472f84a91cdd07ae0b3847e81a7009c03f8018815b1adc03f8027064a006203fc7a9004e01fc0fe84ff03e603a435b81ed0c7615440f7837724a61ad40ae868f048a0d543d580d302ce0e4444181eb01621624157835f015901fe0fe84ff03e6009c07481ed0d6e1d6c1b883070d6a0a5c347821f02ee220c34786b506e20d543d5896f072207ac2b884ef227a01fc21341eb8b2249e41f681ea852f1ad41b885510b761b6c1aa896f0722165c94e857103d509161228a7883fb03a4013875b03da07cc1fc857904161adc35a85151b1a07f413f863b182a05742d485a70f560d540b38e951e023bdc01c804f0162378407e8c9a848f1a7c1f341f3848e18ec0f94247804e2ccc074820b243207f40aacb6d16162b7c5b78b80804f21a40aa802704161a5c12382970f9a1c5409a8f85176a20744258b94852f13fc10591450a8e3e148d581351f22370c40c424783da1ad401384ab02aa13fc07486b7041618ac90c8b5d06de1a8435d88491e46367c34885a914f20d54123834082ab125401383a910d203a435b820b0d7e212c329851111762d740fc8355052e3c140aa8e6e892b009c1d4820b0e2a3e1448143a990d2082c1d486bf109622ec3168873191d0ea6434820b0c660ea446984951b99234e3688dcc90d31ea40134819976a2e6224ac6d3092a33623d5c35511a5091e1bc87aa804f07b41058e61004d055632688de804f009c0aa86750cfe1b4c500903d2679009e01384ff12722062013c0271b1a091a013c0271ce61b543698869278e382240ccf8507ce1a7c3508aaf178e29ec65a4247982e39cc33a867f0da64dfc59e824710322aca164ce730cea091e35c884b22f222ec6be8b3c81d307b407482c911b616943098e7d00321acc30981f1048d236e07488db0e020b2246ec68f1a42465246dc1ed071623744a9863b05920dd407481ed041633f48eb945524ae236c48d8cdb04d6001c89c815d0b7a067402e8e430842500c2ad897f03c2501c72d497f9f0a398473949538592237431d83750552492c15880b1123709e43be85a702b9237616480e91c9a0062164c1ed07160b22469c68f12a51a2e35d85cba0623712164c0e9059208ec0f688db04760c1c1b69455165a144465693fd06921a2c3448d9e89af475ca2a922109ad0b26074823b0591160e322864114d90b2616485831682082c2e545838592082c2c188d291b7475c9108d268b072514473858328a226c44db48ab8c8a2aca3d5cb5d0c5a18cc9d48c9c85930b2411d80e88593082c164863b06e6391c7c285cb9cc2374a164c1ed0f5613fc16480e90f5613fc10588ab0c760dcc15482b104d6413472d85bb206216644288427104a0f847c885cb16b922ae0f692190416475c1358f911cb51eae0f6838b03da03a43d583730c76391c5c4830723ae488435a8c8085930db467e91d728aa493416480330df6426c83c91f31155234e7398c1715a11eae07481ed041636340fecf8503f91c26316849a83e71adca1140e981d207cc13a8a2a8b2704d47398583928a160c47342758c76336a074c1f3003207cc0f680e90d6616940f885510df60c1c193869483e709d42d2815d03da07cc13a44d7a7fa0cfa13ac6b7064a03a607481ed0d6e475c92685a91c9503a607485a502ba09d407485a502ba07b407481f38b4a07ca193c59309ae165a110c309044107ce183881512fd03a60f980e9064e03a413ac1ed04ea0062074c6b7064a1adc0f680e903da07cc35a836d060e0e2c67e91d728aa2cb446d817f0a8e0c1ca6386b5228a220c1a4936f09c21eaa0f9c1f3145503a61b6838b12de076c34480e8864b18eca1141f383e607b413ac38b010107ce35b81ed0e12054c371863b0df60e2c67e83bd064a07cc30c8e4b01121a2402e824304e91cce2a287328e1335242de46e9860e20520f6c1ed041629cc6a141ed8dd207b4351820b0d2e)))) (q (q (ReplayFast.packedGroup 6 0x12a415c8b0c8baf10746e382d11d5600dc6a285d70bba3aa47338419078619943e888470e6b1cd4393484781ae037c06e84b11d420ba442347dd8fca1cd680688008ccb00f484f45dd883a25246e345d787c63512271c0f501b621e405188530bb1107601b82d11d56042c6a2810d1cce0f8e27083ab1c910cc60858d451d56106407a804300ee1c5c16ac7c910010b4626e803781be3ac401b857f0af6399c75781151d420a7475582b50577107427184d90bb90ad63358eb2853b3ac424c80db01ba037c2bf8e6708a2371c08a8ea1053a09fc14382831cf23a6c16a8b44853b036c06e80df0afe399c2288dc7022235144238727201a2004754404184fe0a1c1418e7922ee3a6a01bceb10cca3aac0208dc7006e399c0ebc1111a8a00f408a8ea103ae11cc20c80f51292128487887e3175a1c94423827f05062bfa01bc08d00ce11cc20c80f5006e003c5b6403783ae11cc14e8d4502263a8415c82b51d4e3a6c01b87e30e4a03d406e8949195e39e48bb827f06be2dbc0534037883203d406f84a10cd611342298eb3006e3ab214ec473083203d414c87e515b10a6620c871b0fb9075e75a86671d42044c08a806703ae11cc20c80f50c8e0cc475441d79a8a399c0468419001e1c5c3ee40418cca3aac75881d71d623ab41e3810d1cce06e40878ea100ce11cc20c80f500823a6c72b857280833ab4087810b01ba0a74020829922ed01066a28bad008239e214ec3c708e6106498241d7821e3a84239841901ea075c38b87210f921fa414e84a10cce0f042268c8b1d69075e0868e670372043c750806708e6106407a80df03ae12843358667089a3acc75a80371d3615cc15d900d053900de94d8c8b2586175c01b42bb87863aa214ec41908e60f8a0ebc10d1cce019c23984190fca1f8480681d725fe003a0ebc10f1d42042c6a280df05760ad475a8e9b03ae11149ae83c1053a213c2df82d083af043c75082b51d360aec75a810b03ae3512332c6650e69075e05782d51d522eb40eb46658cca1c9c38d80d51d42044c58c8d448ccb3ac44548af51d5a0f2c06b86651a8a044c0888ea11cce0aec15a8eb51d36322c2268f77195e21e42a48e791c36468c1098b1a8ccb2bd475680cf08e6106407a8b190e2e1c8440687e90cc92dbe0c38e5c963310643ee4af588e6106458c87e50fc61c6c3eb8b6f1d42043c0898af51b8d2dbe15c82b51d4e3a6c7548f5b0a4e0d7c72e4b19883203d42508ae9889e3aa2454c0c90e6b371c0878ea101ab199c3358eb516323aca064ceb108e6106407a808d0192392403181c301a903260468eb108e603d406f80dd01ae22a473381110e6a35140308b6f18ea032472e8ea71a8a00f4750841901ea1f7438c872512922ba25b7c41901ea2db63f08ad98942252622c8ea891533ac40dc808d08e6106407a88a901ab1f5406a87e10a4a1284226845315b122a60ee841900c235144a4841f0b2222a24a4c94909ca164220cc4191d5e2dae2058ea8967f2d1475045d99c362c2c75644198bb23acc20c8d45022619ac7504ad989f63ab22eccb2b07f2037c59f85d909ca137456c91c31c923ac4089810b0222230469280631d42371c7338b290e46003c15a90c11d352cfe75a8b3f1d512d260c58fef0b152d163338eb4967f103c6a281131677199c7504b2b9d560fec7544b29995e3dec73c4b1981be03748824b0da04e3a9a585c183030e39740918d5c95ff0b5474d4af58fba3512574c0a505062b861af8e9a95bb13847244ad99a8a103c75449b39492077c4d94ad58ca63c1a564c22d045e384a562c639269d2af62d28814875b0eb45164ab78492402c43d4ab58b36376a559c97b065a328c81f4aaf84f200e23bbc6990eed2a7e2a98d788cb318d41748c6d0452196254ec6d129652a6e07f90fe82671a3c3488132885710ac6ea4a99804244ea416c88310592a3e40c897b112631cc2698b54951b34341184a898d6e284c00d4a878aa23132542c6ab24a1187631a861c95071b64a4783e695030c04663486f8d56412241ec1f91c010c7e353831f10de20f2133c60105d208e41338c6c94ff12448ed8f3294f7082c7c84a7185da443224dc62d0416126a4f0c01d1bad271e117822d007127061a686af06a925fe6cd807680ff1a24348807f18ad01f607f807c846f1b6c11b425784ae37da4a9c6db205914ae4a9928d0a561b845d4496f835e06ac091904e92a71b8c5d445b78dbe1b6c17c90630b6e0aba4a6c6111cf9091e10582468c431bec46d43598c5a0d6431049478d364d0a49fc20b0d7524e64e6850313a113b627684e91ec10cc622c8f450661244e237844f1e4d11f63a287c908fa244c119493585d20bb44ee492381e2422248dcc451355240e6df818129a123ae36d86c30b79236e31c8f2c8a573f9c295808891a74f6c71348bba542413c80c8ba090e71b7c36e8073035a071c81948698dba489242fceab08fa3ac2421c4d310bd20664498645065917a64e082eb138d13f632883b7249107b613c81ec87ab12d41ea84fd090a15da1fec3770bd109c66d5827107fa33923d5c63b2442092c7eb80dd12451d6e9108bf706c51ce634785a703d71ad438981eb00711c3e31d822f2845194631d85a9045a16ea1dbc68f25260eda2d6c2192579164e950846288131ad420443478ca20d1a2c4c6970d7e) (ReplayFast.packedGroup 6 0x4c4c00c402b823235140158eaf009239245b584bd1d5232b481a87170e8a049c2c08156824f448481a41198232029e0008c92809300ac7578b6b00563abc08c80491d5613bc758857b145d01260158eaf097a100409781270b02399c0538048825f04bc255802b1d5e10041f081191c9213d427c855b0d6a05bc6a290191cce160419c8b9318d62f5c1c08303063d05be66183ab1ed2055e73390e9057a3972097c02b1959049e0158eaf080228bc08cc7010056049c08c8eab223e0fe425e8001054601266e38ea91002012422c83248233447c1fc84bd000210846a28ea9195a1c04021903509f60a8c38c8ead11821f0408c41278056447c7578ea9085e32b421284fb1d5a113c51e85810af6399c75881cd0e023722015c511005504968118d44805700ac289812480573aa403c84bd000228bc6498d45008640d438b87190e8a1f0401583d91d56005426e8a3709ca3ac42b0901f1c9101e600083fb081e3aac03c8d44824b3aa427f813508b2115c6e392a11a8a103c4fa93ad146904661e283d8821743a472e40cfa08e399a064c153029e049c26640a780ae416a052c2d50f7d02860008f4c80fb11641e940479d5213942118f7b1c863aac9508e791d42371c1438782806f3f9c6e340018002371c0858d45021e3a8408c8eb1014a399c20c80f5008e00dc74d404780c206e42bf847310ce15cc3b7871b03ce0bb403e40378002371c0858d4500c2043c75081191d62029473381b90afe11cc01b86910d1a1a4c07a8d0b06b63974753808f07323fb2000c1191d620294733857f08e6106407a808d129212843f187e10fce1c943b780a103ca028c0008047007a003c73c8d4521863a8417080a68143032470d80a51cce028406d8183030e1072064c1191d620294733857f08e6106407a818b05a23aa2052c1191d62037c06d80dd08a204546e38ea1014a386c0648755019e04bc72e81bf031204740b740cf81921c9c06d80dd01be11446e385e71d51032606d80dd01be11446e3811105323512052c0db01ba037c2288dc70222351401e80370d1a1a4c20c80d7024a032405282150e920f04118827f1d5211642f3910907b5029606d80dd01be11446e381111a8a00f408a8ea1083203d45d68e790fa20a1c38c872512920292064c1151d42036c06e80df08a2371c0888d450832016c5d68e791d521f4414390530bcd028608c80370d26149405080c91cba14f437086e50a92033c6e381870312399c70d8111022a3a840ab805b175a39e41588ea9050e116455c4157806e149405080c91cba033c6e381891c36049408c8e0d21f1033e08c80370a4a03247068e5d0142060c0868e67030a386c0928156819304647588473006e0d747538361038a3a6c0648dc70216043c0868d451d42399c433857f07321dbc43040c9806e0d7475383611d36046475881c508e603d40648ea10226351403082991d19032601b80a103060d8474d835d1d4e0afc08c8eb1038a0a0c0648d450222399c0c58e1b00a63de2064c1191d6211cc07a8061007a25243ba40a182323ac4239841901ea0b046e383311cce044408a8d451d4203242bd829d1d5e3aac06784e51c9202848b981d71cb9028601e8061011a1d543ab871b0e5242f43e882df0141075e08a8ea10222351420c812f10c5033e08c829d1d563ac42bd8eaf0386139472440c98662399c1608dc702323ac419a80cf0192075c755433581ea106408c8eb108e60b046e383311cce04446a281151d4215a401e8811101e1c6c39287d105d20282198c1191d6211cc07a857f037215a43d7877103c50b4622c898318510b0608c8eb108e600dc06d810f021a3a84733857f03720b041688ea7073207943b4880d0ad10b46095833502d50b0608c8eb1021a399c2bf810b1a8a03d472483890eda1c6c81a8ea8825f00dc348868d0d260a0c1684119806e3aa408c8d45206a1c5c38e87210f921d143de876f0fd2200475584dd09de3abc72482c121d23a9c72e9081038204bc70d83311cce0f8e15e85250a723d6c75643318b024dec489818326ee3ab208ccea9083203d4089810b02220cc47508dc71cce3aac26e84ef1d5e39242c081b51692199c70d8eb500a60464393872920061fec3b790e90a120e2472e84bd03064e3a08cc0370d1a30a42f38183030e09fc1418e5d02323a6a198cea90216371c024845910021f2c3eb872509510b466858e9a858300dc874835d1cb9035626e83e31d5501062c08cec806f3aa401b8dc7021e3a8406a8330806f252406b80df006e03741688e6709623a841608d45083201044c042d19d520b046a282d11d5e00f420c84650e421fa438c87250b0200dc06d84591852244c43c85d885830b447578037083203d406d810b0222371c73385811d5211642eb81830316061c70d8e5d16160b0410fcead0a4a11bc10f8f5a8baf042c6e38ea908b20b4475781111cce160420c80f518521ca4396876f0fd2128406890a489c713bc72444a98216371c0888e6710f2386c07a80db0146138c0c181870a4a10761608e5c85a300dc1688eab083a371c2eb8ea902263a845a2806708e211642ee8ea7083203d425492a50af219963ee84a08bbb044473381131d42023462c87230cd62ca475944a988b211c403384190a4a12a472e853918123ab2254c04908b2044473381131d42)) (q (ReplayFast.packedGroup 6 0x25fc38b87c90e8a4464068885f06ae2b72007c0cf1b8e01dc0528eb1001e3974757802b1c363aa4205857b097e14240158e1b023a1fe43fb8fdb0e8a43f479b8185024901de05280771d6102960158e1b001e397408e80cf1b8e3abc00080c308ba117c75480c5016e02946a28103075e061473381cd1ca102960618ea9089a3abc0158e1b020a029475541259c923eec73341058186033c6e380c5016a117c1e581050b7a108442c8f0f167d041606180cf1b8e031405b80012026405415a8ea0818b00ac70d8eaf019e371c0618ea9097e0134205844d001e397408e8001018a02e40c190fd0e861f1c1ef40c58056386c75784bf009a102c0288d45206a1c643e083de8187030c011899081873aa429a84850056386c0078e5d023a033c6e38eaf000202ec0c190fd0e761d440618e670346111c3b98fa70a4a05c40dd81bd1c923a9c19d81a6818700ac70d8eaf001e397408e81b305b102960528e82801f003c75880c30306058a061ceaf001e3ac4754802b1c36030c724811b21fa1cec3e48ecf1a6a3aaa061c00f1d62121404d8001025244d418383931ffd01063e187e51819003e0678dc71d5e00ac70d857b018603140cb8e670372041c0f1876d20063cdc72481cf1d52041c2bd81b903c61db43fd873f0ed2026c218802b1c36000420590fd001600340928041001d031606180cf1b8e01dc0288eaf0af6156c0158e1b209a11747548e07097e2a842c891a90b1e1bdc0ab8a93154a29d472482ed0c1605cc7508eb310b23aaa061c0cf1b8e01dc757857b08e600ac70d8183209a1134754804d097e102c06184a10fca1f0c1ef40c39d5e033c6e38183086201dc8268ea9081600ac70d804d089a1c342bd847302da031406181070212399c7508157052a404c7248e9b1cf208143a984a7031d01de6a2810300ed033e0158e1b019e04b473340cf8056386c0678e5d03120052067c0cf024e3ac429c8d451d5e04147558407090a03dc00a81830e7a3d9c0b78e48820b033c0938eb11a8a3abc0828d351cb9041607b802b1c3606241698ea8819f033c75484830056386c00a84590306062472e81571c92041469a8eb0820b03f42398104819f3aac06781879d5e00ac70d8ea92356221a067c3f9019d05ce79b8f6b1e69033e7558eaf0056386c00a80fd0306062472e81571c9205bc0b98eb10af6033a0b9c539090a3d9a0b7c02b1c3615e40678eb102c714e49bb80351ebd033e08d8471038611f466e80cf0fc21fdc250850d0bfa09ba0abc1c70e7a3d647a9812923e646a2097c02b1c3604b60c58014824f351407b80779d5e00ac70d8d45007e105c2bd80770e3a1ff48f48ea8824b20343e484730af63ab424184871d563ad43318d4b0b8e1914470850d0c8e1aec2b383c918ea3e7a08fc411023312fc516410ba16201da03ec4dd014e3ac200acea9002a0fec2058eab02163aba00acea90056386c00a8eaf00fa042c755407d8e6a30a200acc290e4e1cfc07e84bf21fa005403e410b89ba3ac405387470e4a30a475440a78056386c27280a6820b02340158e1b0002046c0e18fe906ae0acc3a3889b0e4a21e473340d5820a42d2067c11b268208ca053cf371c91028620f808880f340d483a8912805701e401587a902a5010e0218464810b10047574079805615e40c180791b8e015c0cf819b1cce39740d98ea9020e078c3b6871b206a02846a240799d5201e407b80f9019e351203cc183000201e472491371066351203cc18300f21ca46144079830600ac2bc8f690ede43a41c48e5d032a399a020c2b301e500ae75480a71d5e01e41fc800100563ac42bd8473010a399c0208e491066351481a82db0e42060c3f481271e4d01060dc810708e615ec020812d0ad2149406a8e5d023e43a4825874f03061fa409384a081ab048c06a8127030212840e887e5112a3a9c801838102c503560c1819b05a2371a020c10710261ebc3f38771094203541c4402b8056399c823800100f2029c0158e67008239246a290350e2e1d143de83e3021500ae0538079000200ac724804190664972015c0a71d5e1604083807907f20494093802b1cba048c0e99377043e0602015c079008235140538eaf0b020fe401590e902321d3c75587ff08420fbc2868abb1d6504960da80a71d5e060c852876b0e4a30a46e3819b13263972020c1b5014e3abc2c0810700f20fe40008043206a010438e8721072e1dbc3f483890306049c79389d108ea0bb475a90771d4103560c18126814f000405380d502490466605880081ab035408c41278002113422c82a31b8d035675490350e3a1dbc7338107030644dc6e3819b1cba06cc0f1857f01aa3ac2053cea9010b02148238d44810b00ac0a98183033e021203cc0011d52029c6498d4500f2399c81a87170f921d144008eab09ca39248748e5d032a05ca06cc0d9135d01e603c81198056054a03cc001014e324c6a28ea9030601e4042d1371b8d01e603c81830002015c0cd8e5d011e06cc0428107000235140308043206a33d438b871d072e1dbc0f184930faa0acc17282fd1d41029e01580a7187e3aba053c1190d6e3abc75480010d961be420580a71a8a40d438b871d0f921d143fe88010a1a3aac2c084ef1cce39240e690e903f6065472e4119800204646498d4482333ac4757857b1d5e3aa42088a2e8093) (q (ReplayFast.packedGroup 6 0x565e784671865003e0078519002a015421740158a321ab486a800f0dba147c64b8037002a03248f693130ee63dc4811842e802b435437c85191ede003c01b834d0db61ab436f83eb09d216d434884ed09de0fbc64b851f0dba00ac0ac8c6f1592177c00a4037801e13b4118402b81c2074c0998038802b1a440a98231002a0264910803906920d7c09940159c2210ba007cc7f21a9002e00583f9000235140078ead1d52040c22783c52619002e0008d451d52103c00a8eb11d5200046a2800b0056029c7b4871d206900ae754802b1c363abc8d58118802b3aa40008d45001600ac70d84dd09d23abc268811e80030004757800b001e3ab40158e1b1d5201341e2840b089e12fc1ec87c50ffa00542108eb30416142a00ac02b1c363aa40078ead089e000475784bf081600542c98c48802b000401591aa8003002c00080a080172cac01f800b1cce060c00a8dc7006e010c08180408087003c7568eab1d8e1f4c390803f0016399c0c180151b8e00dc0158e1b17b201067dd8d44807f00dc755800b1cce003c756802b1c3601047a98d4524e600fc081810a808300dc755800f1d5a15e40208ce91b8e03f4229914b07f2100c0c380471d6501066a2800f00ee3ab201bc041006e00ac70d8e490236003c7568eab078e11dc033800b1cce024c0288ec700861d1c3eb872510a610e4292804b1d62149c72e805f0306065c6e38045014603ec05487031d4209fc100826d249a3a6a02fc00b1cce071c1fc80830301012e755800f1d5a0f1c23b8e49006e01441f4804b0b7e194a025ceab001e3ab41e384771c9200dc02883e900861d1c3eb84390b36214c3a687ad1d8e0fe4020802b1c36046c0338093000233c46798eb524e2193c2e3861b0c9a42fc73c804b0e06081c02f85291cb9017e033800f1d5a024c0158e1b02360f1c02587030016399c0e6800106be3a9c0e0805f00c607ec2c3808480c700ac70d804b1fb61c940058e670306065c0a28dc7044e02a202fc397070d010e0078ead1d56392401b80511d8e0fe41e38477008200ac70d811b00ce024c000823321d242047588e5d1d4e42fc73c804b008610e43ec8705040a2b82021c001012e0fd4007804280a300ac70d811b001e3ab41e3847700021f2c3e787d71ed210e411990e921023ac472e8ea7012e0fd4021c35f24e101067248eab001e3ab40158e1b1a8a00fc9398ec70f9e1f4c7b4872100be0d5a01bc00f15d23ab2005cea9006e04bc6e3800b0afe003c75680791ae500de005857f020e003c75684790056386c1fc80371d563aa402683c5089e01e42508d450fca107c3e18e4f1d5d00de1fc8ea9001e3ab41e3800b0afe041c23c844f09421f9480688e08017003c756846f0015004e3e38742801700ac70d8eb100163ad400080411d4e041c0218013057e227c0e98e5d030a04740db80371d5e0b6475440439d62019c755806309c5004e758800b1d6a12340208ea7036e00dc757800f1d5a024c0158e1b00021f543b4812f1b8e025400981851cba074c07982cf1d420e642c081e6802706dc0078ead01261f543b490a480173aa40208ea7058e06dc01b8eaf001e3ab4049802b1c3612fc0218d450026018c0058e4900a2371c03e844f001e3ab41e2802b1c3601341ec87bf0f8a1ef43a08437028e14940c1818527fa3972028c4551b71004e0078ead012600dc75780411d4e06dc16380431a8a00ac70d801300fa371c07c845524621cc2009c0371d5e01047538107001e3ab404981b7058e010c6a283c50056386c25f804d20221cc48b4873f0f861e143b483d9089a11546e38051209a316c0c1827f01aa43f475080132416075474d404380c2104407f8fcd008501de03c8ea8808304bc6e380371d5e3ac40078ead0056386c03b8eab1d52113c020844f1d0501de000809507ea3ad40ec848901e60b3459d40379d62137403b8037025e49cc9508dc6806f3ac426e8eab001e3ab401580371c3501de26e8eab001e3ab40158e1b07f200de2708ec701863922007c0371cce003c0978dc6801f029401b8e67001e3ac42bf8473020e113475480770e2e1f8481a84a11a8a01f61fc92a0801f01f475584dd001d01f601b8e67014a11340158e1b1d52033472e808f0366033c06880c500fa026c00082b301e6076475382bf05723a8414a8dd904f903460158037019a029422e83710351033e1fd84710786019c083804d211d0336062807d1d520fec23880371cce041c007809b0002074c07982b309c239240da80cc818b029475483fb08e200dc7338107089a3ac42bf866480fb029475483fb08e200dc7338107089a00ac70d8485087a3ac403e81b90afe078c2508183030a1f8472e847d27fa3922052c0371cce3aa4007802b1c36029426e84e11d56392423883fb2232030e7b5858a814b00dc73381071d523ac40dc857f00fa078c0c1904d1a8a40d403b871680fb01dc3b440379d5201dc38b9035006e351203bcea9001e1f243a2880100fa3aaa01bc0371d5200ac70d8077014a3aac00a80fd08b2200423883fb030606248068e5d0fca06c40e540a580ee0004050800e80ef02740468ea9001e00ac70d80011a8a03dc00a81891cba01dc24183cb09ba139444d8eb11c920acc053811b03863da47f4871d0902104c75a87071d6501de6a28ea9001e00ac70d8eab24e6) (ReplayFast.packedGroup 6 0x1aec42a87bb09fe447c69d854f140a501c2ad91a90b22270c4f981dd25f9029e30485fd13ea2dcc4ff40a582821dda051ce0314d502861838c808133038c072865c812b18dc41f40859486443c4de4083871e4b7203ecb4d0c9a2d2a03dc6b5186d01e62e08c4080ef0dbc1588acb016a2aba03ac97b0f2d01ce1b68277071a0d9a033c549060e51548eb817f04f2137c031c6391251017e31c93130032336c3308307163a23b2029c23900150146350844b0b9900f6269803c809b153ca0a404b8c5a20ea023c22d008b08bc26f403d908640c442a87bb073500ee34d8116805b1904176891e80570b9c012c37b23a9005e316863516c9000601685d10056000400783f9063210240058025007a005c2698aef14ce1714025804d008e373c6848ddd1f9e01147fa80390e2e00ec03d404d802e00b4005800f0ba2134c53385c50b86000445f825d1ad235bc1f68f42809700b4204802b004a005c57789c70d6a3e044784047805a102401580250002174400b8aef138e134c0078ac30016299c2e285c3008e35a46aa8d6f07da0a0c7a18d58808f005c016800b001e17442698a670b860c641fc80470ca63b32022c6b5042a353c7b04017807a00b4005831900020fe46b6804b002e378c0238eca807b0004016802b004a102435a8059110643847e182310e263d840288344802f012c0008d6d005a1744015800b06320fe482c8de31df200f43e882931d821c5c38c8edb1e063fd43e082b7048208f400b83db089a42749618044809700b40158001117e0a4c02580010d6a00ac0268217042a3d84028c4e709d610b2026c025005a1744015804d045e1ce4870404d805a000445f91d705f1012e016800b000235b412c88bf0ba200ac35a800f199e0d1419f90e10612309c11891430dc21b8c02d8a8d26be2a3c7194047a1e61f42012c099004a026c0238e59116d011e07280e3005a174432d402d805a00041f78428805b00ac1088001001e0fe490d922126364854071804700960cdc0b384df00b2016c11787cd005a134c4eb404b80564c6c7e383072359011e015931b242a488402385b50dc652ea023c02b2636000490a80e30422488490d800f07f21ce402c805b045e1f3401684d30c02299a016cde31ada38cc93089a30306218a015d1a50036003c63c802b162a1b4c11d8a670b7a1b849af8b01005a365c93b8827238900b68d2801b001e00ac2de86e126be2c042dc85a90d224b5463c8fa502da122c00d8b150da637dc53e938715a500ae11d91a500360004007802b096615ac3298249005a4cc416586b5054d00fe43d841b005900ae8d2801b001e15ac000802b0ca600b2015d1a50036003c99d8a6725aa00ac000907921363d0c124933121420c3c16586b5022a1b6c37082a726be0c9c24a8601007d00b601680471b0e097c74c404784ca098469f402d9dd6358c1318e928057026404a802b0c762552015c025012a0264916807511fd0006000800f06aa00ac2de86e126be469496a8c5b001e006c11d86e30db616e42d486910002011c7a6902300960e9c1b1801f26de00b2025c35114ce06bc4bd80051bee012c17d82cf0ad6180471f404b87160ef2023c5a90b4e006c06e80df0226044413e844518b625bc0a9897b133610ac5a7402d9b7e344c481914d1b91000601591a50036003c00085b90b7a08ec96a85a917923adc5fb81db0059010e1b78e7e80033f9c01591a50036003c2e8800100863d342de92d50dc21b8c9af8053008e25bc0258e9713ad012e68982f8808f25ec0028e1504ae38ca021ca6701ba037c08986571d2e011c57c909d118100fe90c8845104e082426b8b151b2e49da015c02b00aa3d3406b88830b6a1b849af86db21c203748bb882d243224942e880df0cae42ec8618fe7001e012c0218597007e1a846758b411bfa24e2021c04b005601547a680d7110616d4370935f21c203748bb882d243224942e880df0cae42ec8618fe7001e13fc20f851523da013401fc209066600fc24c8042809b1a84105804d041616d437186e1035e206471d85c91c41013667c9178809700ac02a8f4d01ae220c2da86e126be1b8c36d90e101ba20b449285d101be195c85d90c31fce088c0078a67009613fc105885712de1622025c59703c233aa023c001008b3cf46c8404399a62c3a020c6450c862c4a01fc60115f100ae492802b081200d42e88055001e3f9c7a690c32176037406f8c2306de18ec156831b04d6111401f88690cae01049af8c4d0192010c2b5897b1c69010602a8f4d01ba037c32b90c32176249401f88691fce107c2888c4d02a60104021c20b156638ca020ca670ad6364201fcfe70cc2299c00088c115f208e45f3402d8ad62b9c76e402b806a00b44928055001e00ac35a81670e260d2401bc38b06a900ae1a8800f8a3243547b786ad0df2003c0158f9502ce0d32015c00f0a32435436d802b25ca16d2015c519192e3dbc356851f21aa1b6c015904f0dbe1be486e8fe700e616f402a8f4d01ae037406d888302d643841959057102a449a015c00f0a3210b2007c00f21aa1b7401584b30d5a14646259185025214fc1f58f6f11d61e1c217402b8a32435400783eb0dbe3dbc64b802b060e33f401f816702d20cbc1b28181006e23aa01fd0d50a321b6c7aa85b4806f271c00c402ba1aa1be428c834d1edd))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac6a3403583721be435686c725e23ebc8d580f522aa13ac277816b06de00d40c981b3074a0a546a940359f5e4bc437c86c702d6071c8aa91c30a8606fc019803502561a542d78197074a2c9a0dfc6f91f5e069c8df84630b2215620b5c6f9039605ac0d381be839700d461183f72136065a0e4c0db01be43340b541c7803e008c5df816a8367065c1de8fd50256441a0c9c3b50392069c086819703ee007c6118f2f017503d60dc91c303624bc47d780a7123603d41da819704460c5c3cd876503960774a3540f5a5e2029c7d781b90362246c01591c30df21ab41cb836d039e00c425a83f1079a13dc18083130f361d940e8809d15d6074c0c881930366071c1de81d50f6e15e407a81e71a2a1db412c900321d2343a0e3c36d074a071a0eac36d242e0ef20e9c02b0e6639146ce41d19f5e072a0e7cfaf25e21ab448d836d00560fdc5f18da301de13dc6258f2106d20d941d281971a2a416412c8cfe8397266c2318d16838f043c1b28d531b460a5457841c1882e00aa0d8c1c10362067c01541898312054a0d8c70b25424a341428e19000a06c41438e0e838307040e1c089010e037c4cb41c1930e00aa0dfd079010506f637c85e083770dd437c8d8083731fac37c83751b02192c51541b58da213020d8c0051c3e1e0c70e41a38bee18720cfd2fb07fd066e12793310771065e457825304be0964707419585d20bb459b418f84722f820c4c4ab091d061e4d389dd03be279a0c2c9b31439060694691aa816b02d40cb81f482e7127401541718a421bdc30b86c713821b3a01fc00917b6016c01f41698cf6055e26986ba81d70f5c01540d9909a24fa064cd370d3e082c9f7402d8c5a1804016403f81921352015c02b146500ee31a803a8057048c01f89df02e6036450480eb143200ac51b40eb81d617ec01f816913bd03ae06c8a0902e6048c01f89df0c3a20dc3ca8c6d014d03660b9817102ae1abc091803f13be0ba431680eb0bf64c0c50c80a70d3608a4a588f33107e0de4135830701b23e641b18a2f062e0dc428e83ac82e300fc4ef815701d6066450c80a70d36180a01fc157007e06640b841738c8628da0b8ca09014e1a6c316812302ae03ac0b78a31102e119a0b7c61119a100fe01f85fb02462864176862d02ae03ac3088a310c8219b441b94a9014d00fe0918a1905da18b40ab8cd1146218042cd86410cda20dc41c87951052208c311846704d6282435780a704560de431d8ba9007e088c5408310807f18ec73e8ab70d1e0c3c01f40d9824628644ef85790032036469e87f082d318c4091815701d64c0c053803b1411055e51a80eb02ae28da0b1cbdb0035055e316824682ab0bb424d4145975a048a07fc6d1103a21b43d9883f0f460dec54e839d05e203fa09fc90b0dba3eda091c123027e0e54287911d1392125c4e5413f828a275c105813f1ced05164e68699027e048c64b861113a6003c4e484971396153c65489d90ab61a941a0413f8c5a2752091c9d10246003c24e89c8824727444eb813f028a13fc63484ab223a272400d820b0f9a4d7c38a870100b61b944e789d90aba275c96082192652048c1bc85da828b275c09f80a7028e088c0a289cb0c661dea0a2c9d7027e029c0aa884b0f2a05120aac6bd0d7e1a8c26989c4828f006c8d285ed17b6144430c4145a666381c2889360827f275c49c813f1396006c111863313ae1dec053413f93b218e44eb893913a212744e48b7313a6501c2ae89cf0a921bcc4ea413997aa491a05ac1c7016900ae353802a8267169410e412f8b4a2532096c151153d04a61d88e40824f12d46ad41258f52055208fc3291659047631a9182823714442f840e981d208ea08cc61117f9045e34b8a82822b0dc4621887d29a1042e1b88362820f341465041058d3615f41148ed88207134c81840ff860650449b987911f0e12040dc8db081fb18b492240fb85da25d450040f981f62f0456780ff01fa2e1c1b680fb17821be407c8b21159e0ba450086310da619b441b8e05149205946cc939081fb03e45908acf01fa2ef430080bd0032346207ecacf01f62f0407e80ff8c1a003c5c940fd94022c8407c8acf01f62f04308839705f20ba43698cf709ad03e607c8a0081f72c84500863114f62f0a07cc643178503de1b7863b23fa1b9c6a68d750ca216eca1183b714f21a4434480f706a203963e684cb01c903de1c580a081cb31dc6af84f7187a0562071c9350bd1035e522849b1481030e1aa8d8e816b065c19e40a9a97a006a053c0a901aa280c05380b50185029e06a8a030152113405389f5093a1ea44fe40d5815205945e880d48153035c00789c3015227dc3198a050da24e7450140d7815203564fb849713e902a605480d513ea003e30b800e81ab02a48d38bc5140a280432186390da2153c64b85fb1386135c06a9414815311344fc8a050da2280c34f80a713ea02a4a00884b162e280206ac36f13b503461aa8000819f1b643dd83a103ba42e2066c54f0ba903161b78cd6818727dc24c89fc816b27dc319839513ea105450240a989fe44740fe40a793ee18e45b989ff0152029c3798a00814f223444886b707f227dc5b989ff014e1a8405486b9109620a42a985570a9227ec3f689f91ca6379c4d4813f02721a5c36a84a50b3e21045008ab324ee10d410786fe81532dcc4ff86a1014e) (ReplayFast.packedGroup 6 0x46c4c74037806e02dc0478093012201b44b4810d130901b6049849912b249fc4af403781ca01b405880b70a96022c3b98fa7006e12e4a578111093224c2088c111023712644b041118126024424c895f123a1a9c1bd93b880db152c07280b1016e024c0488937131e04440368fa7130a14d432191a1295e209c4908871282104460458541097612e401b40e582f6023c049809101ca26144c78969021b4684417880922da2cc452440e5816e039207bc62f1ca903d63bc844881cb1264049896112be49fc0bd895881870dc406140e1811a024408e86351e61030e3128ba680ff01fc06180d78a2e007a061c0c311ae266406b8965122218b4369808f011a4e1a06bc07f0c4a153417a40c39332030c03f86fb011e024c048805d017639544bb40c391fa266447489110c620234048822901861e2414740c38126024440f91a1134101fe061807f1342030c456807f12ee023c04991990aba266404991d880ff007c453807f0a26228203fc625011e024c048916d100e209c03f8a01122e18a49a788b080ff024c047801f09fe3e8c8cb86f9028221fc38f807e818701e437c80c30c4a01bc43f40c386da1be4312945d23fa152405388a1003e13fc047808d028246043b087ef098e01fe28c80eb113901e6488869b13421b4404980912732266200ec01d15d900c61d984ab257e4c4c2878b31007200c4629405b9b2600aa018c4ff04162b5c018814b0956016c1c88555000201e2018c20b09fe1afc4258795006218ec0a58135166212ac1c88039100a23742da82230c320c5418088c680f319841b785db006e451c31d83a280d3103c015405b966201a404b805b029a052c2d580010a36025c0a6814b0b561ac48aa817b02ea17ac2fc83f30a1e0f52034c05b00724a3401c802b00721864206806580020d4202dd313205200e4515405786de46fa01cc0570f9a00e402d8511195a1c0488f800109560864960812100ca13ec60c4065a6be1b7418687a90e021444656911f00c9015e288801f00f21c043e6803921be088c09a935f0dba000408d84ab195a447c1b78351033621a417f806905e610bc46085fb0b5e1a5434e8f8500fe1e7442a86bb00ae299a03fca4301320f9a03cc7cd00721c040008511195a447c16e90c31a2201e400f835105e601fa04cc31711cd01fe46080d7148501e63808511195a00e4861935f0dba00043d4911f061a0bcc032c35303f219840518da51cd900e69af86dd000201fc186800102364d7c370911f0f9a1c0403c8d1112aa3c7403f8511195a086403284fb1f36110c179803909e90196688801b00c901fe380935f0dba000408d8511003e03da03cc36f26be1b84380911f0dba000408d851105520ac478e904d028a01e400f8351028901e6186835280cb0d3c53388c100af2be40298be68073037c4194037807217ac7524001806e000431d810d2845000618392910b5e08bc01b8001095650c40868355050a015c3ac82f70055015e35a8242806f0c1c94884ab2862043435a836f0f9a1444924935f0e2a1c0436e8037200a056409289a501c2073403f83bd01e900de380871500020c1c94885a9095650c431d810d0d6a0dbc53c80370141000618392910b5212aca18810d0d6a0dbc032911f0f9a49249af87150e0211fc000827302ce3dd40a785af0f56015c07280c280cb0c1c94885a70b5212aca18810d0d6a11fc0b380790aa6019438781ea80cb00744f0875900c901e61b78307095650c494885a90b4e18ec086870f00f207ac8bd8d7e80f31ad418384ab286211fc0b392910b52169c08686190e1e07ac09987591146206c21d809900f1043628983070d6a12ac57d8b31235632b437086dd1f6e1b1c9488a990b5e16b435a836f2862340c53c8abf20be0282061c01b03f20d546d2800b1cd639946978e6d1b6a095422a8af88067059c18580330d6a030c4a740f58b4a16a411783550e71036e3098ab0817731e498992a6817308a44cf401f803e048a01ac0f50311007e0de87eb03723ebc01a813501b6007c14291ab065a0eb44f88239130d007e09a86f90d5a1b1c2fd812706de007c16e91ab065a057481f862d0c82224c3368837106a20a479186912411007e09a91ab02d6036c08881271f5e0cb41d689f102b61be435686c725e23f9c1b785fb1f5e08e4354801f077a0de47ea831d096e04ac3d28695104a16642e783e1033d007e1b7810d034e3d4400f80b901760a7c026416b824e18ec5c185ba824f04d47d791ab065a268c053826724d9044609a8faf022205ac0c991ab065a268c053812704d64bc41d28c5d06023e5c8a9855b0f263c8c9758892832705ac9788111074a0ec43568faf22aa0d9c1b28693025613cc0e4920082d704d48d591a7065a18ec4aa826b156a40fa088c043026a3ebc088826b2356049e4d180a704520a2c3cc8c6d24d904469788faf022245541b68369054a0d9a088c1350d5a46ac4d18c3b075a04443498f9709f22f8c0118087082e24ea088c6ad25e21be41b692a901060da40938abf0d2a12cc79040dba5e23ebc06d4035a5e23ebc01a80db9e3a4cac1278c5c817302e405d836f21ad00d60dc81b1006a3ebc356818901b606241d4802a81b74a84044808701b6044400f84f309663c840158271123500d635681b91f5e03d40e1803481eb08640a983f717c6)) (q (ReplayFast.packedGroup 6 0x25ea031c223014e3b6401bc0a714d618b434d820314dd00360068a590daa029c01b806314d618b40338f630cf60c04341869b108a209c40e886d14de21ac49791ce80cf4c4c09a812d12f5018e01b863b14d6003452c86d5014e1a6c52180a31806207c93b805f94ce125c92f8a34806f27b41758a6b0c5a003452c86d5014e0e5c34d805f0db236bc4a38f330f761e3c3ce837904d616141488311031600da02fc057014d00de4de8301021500365378397001a00dc37e805d003100de599800d872e00dc02f800d0a9235da006c545006e017c6db8a6b137a003436880a70d36211441380ad149e133c341835880bf00dc1b7800d0da2029c34d8a43180629ac791881f172e28541839209157a299a01bc9bd0da2029c34d89ed05d600dc52184db00af08a44eb403780ae20dc4f680a7137a1b440068037015a293c08385fb1b6e21da02bc9ed0da2003401b8e05015a293a01bc0a7072e1a6c6d28908802718041c1400d8c5a29aa001c003001a0e5c3308037133a040c425878b00ae02dc47d80130002258a02bc0571162000c01b895f001a267434f820b00da18cc30f82ed11c9015e00180370036257c00683970cc22674081884b060e1e2c426869701161acc2d280b70c6623ec117822d0bc63a8c4b84037800600341cb86610416023c01b882b105e2134404810302ae1afc33c86a109fe22c402b89611e5625f424c8d57131d015e27f800316e644744ab850512cd00de3698003001a0e5c33086970126024431686270cee40dc0ab400d8006003449f80030d3e230a006c00d006e212c02b8a011096018c3af808f011a18cc02f88d52302064409a8963025a257a031c84d00061a5c10188c280bf4c4c4af40578da618b44878002806f212c01b88290122024c8d087951202245c4778c6d125900de001884b0f2a1e2c0468091124e23ec31a8a01248e0a3c09a82230036004c96b89628027024c047880322da25c43af8003011a28048c0805f11a900464258697244d0036006884b0022212c401899d06da004c9a488fb006e261437d8e47018500de401808b011e024c24c919912be019c4b8401390961e2c04680910c6a0a3417488e4802320a440187950ebe000c045808f01260234048862d1946004431388b10d06245c477915312020c1c8eb838b04f248d41db8967230245b446c88ed12f900460018093012245d4081400d81260244006884b1052250c8d0893c801b000c006810312850036330800380fe225c0068003111100364428011001a029a008c229014d003634d82eb011a02440b0867f01c1000e0068037011e024c046800312fa2364008896722da202c3b38012802301e40088003131e1bdc02b4003802222b4006806300f21bdc9ad80b1105e202406187df10621d9c41380e5000603344ac40e5801a01e437b935b016220bc40480c3103e023c04985310ce618b442d40b180f21bdc0068093012202c48d080c3811e024c4b8916d0a5e24644b140b19f4201e437b863b01620dbc0f788db0a9a257c06189628163024c04891a080c7004401b80930122233c0318807104e468446a406380f21bdc0068037119a023c049916d1196015e2a68056802300dc03188d911aa00dc00680111199018e461800d26b6023c049806322e21d743b38fa12332241c34d86d90c5a25c2031c07f112d0046049927e801b003448b80b1001a01e403f894300221bdc4c7917103be1d943dc92fd11dd0046006836f00fe250c05880790022263c8b880630c4a1d844b381ef1f321fbc0a08549286e25841eb91cd12ad00461b7801100f102c6006803711b1018e31291fc8027460448b400d80f200dc1b7806301ca02c40068985002315143129414801b0dbc3688079006e024c04891a1106220bc41387670fbe227400188cf0dee339a001c62d00220034001808f0126023422d91c5237a064424b83dd00260522058c6d101ce18b424c80b11191039e24c895e8163024c04891710ec61d9c41380b081cb018c03f893100fe01e424c88e3126d018e368807f01260244031893d0c5a468441391bd1209018e25980e700c6156c03c854906de18f4a0a80370126024407783d12341018e03c8549006e0dbc31e94150a760394073806301df23544c281df22e21d743b28f230f72195437740e78d4a22c4562807881cb152401b836f00f218f4a0a809301ca1bac37888d5130a077c7d6917081cb152429d88b500c710fc2a4809301224ee41bc8063111d030e34c8c02806f22f403f80c3006e006205bc08d0122047449e40b18c4e19c436c406d8c8a19044ce4037a62602c405b8037011a03940588377011e024c03692b3035e36ec2aa80e7114e227445088b50c5e0402073c08f012602442bf895b12d203dc4c2406d806e02340498c07012237441af8de502ea02c403640e5816200dc049808d012203946e88c0706be05d46f280e700db023404980911ba241fc2bb8ded1bd61bb403640e7806e301c0ce8093011a02c415e80911ba20d7c0bb827704f20d8404580e70efa0534312892307f9039e04680930116008c6d685ab079e22c43298de90496372a072c0b1016f111c077848501e902c601b83770a9605ec0d592b316624c4c04580e702f6301c312941b1322152c1bb817b0356039c5cd853d23da1a4c1588461259100de05b803700db) (q (ReplayFast.packedGroup 6 0x1b4402f862d0c8624ac33d84cf011b000450e407580da01fc03a8b5b1982029c34d8a5b0da202841bc8cbf0c5a32445814075814e1a6c036807f14b61b4402f830703be042c086837906fe0df49648cc702da09ac0508973199618b43218d33181e063403a886d0cee16842d1813d026e0bc42af808c81430c1c96493fd0c760dbc35780a106864d3c08f410d8c76077c3688875215e18b4665934f1989042e0ef810b07421ecc6998b5e8217017c02b407f94b6029c36886350d3620743d9805f00fe161450f406d821602c4473802710961a5c699800100d9042e52d86d1004e212c34b92e71039017e02f810b0e9600340138a5b109a1b44086810f022215f45ad41118222042c006805f004e212c3a58d328237084c61189028223019c087810b001a296c368805f004e21343a58b5f012a321a087c10b001a296c368805f004e21343a5810f0df60334088805f021e475c085800d004e212c3ca8a5b0da21d2c00d822305360c5c6a6898914162072088d1b31739043e086810b0e96017c0068027109634cc65f410d821a15e40b9810b001a017c013884b0e9602c469986350c66017c087800115c9043e085806d00190436085800d14b61a7c368805f09a6239c1f3410b8332017a06ac62d14ad017e06a810b17722fec3a5805f16c218d45848c6d1f32080c52d405f94b60354085810d191218cc31d8bfb0e96080c4118b091996119c02f410d81aa042c5548bb9021e043452d410f826a05040968ca6821b1b4406a810b17f62ee44598cca8217029c52d869f0da203543a5810b021a182c57980d92365042e087810b14b63cbc105869f0da20f9c316806c821f042c52d869f0da2082c08681510aa604b494783b7026a133427f91790c5a029c2f78bf8821b006c11183e70c662e7492d8bde8217082c52d86d113ca18d406a874b2745042631a8633168d035652d801f0a261fac01584ff01aa26d45238a0f1312048c3688d3909461e643cd862b104a1fcc9a784c314aa1a043038645073d01462ce8050820f29244db80a68207102c01541018c8a219207fc23900a61b1471040038d360f9400140f986ea360207bcaab1a72300203dc37900f503d6013884b016f1a5c40e86d70da602dc50040ef9b42272200bc0170a062eea076c8e70c5a08a411040db8c66028a069c8e7286638e2023c04704d6036c0698599167a03b40778a0081db2cf44a28829103a188c34d8bab0c9a2ec2069c6e901d9011e0768307132a3dcc0bf8047198e0dbc31d82a9055e248c06940ef8d363542076c3071c12036c1b78a1d128a36a440e869b12962eac5008bb105da004a06dc0e701b605bc5d740db81ce1a6c06d822f025e25145e68cb681b70c1c06d85a5132a2262073c0db0b4a0c1c4ca80ed0bc90046008802681170424239808a81cb039c1c240e19ec61a1423640db845a07b2058c0271096134c34b881d1f221b5452d402781ca036c26986bf09fe160c0b1822301ca0004269903101622c9401380a28163055c6c581570cea1a5c058857c81b7039400084d30d7e13fc81880db16d2058c31a8223014603e206dc4d30d7e141c07780e50002134c35f84ff02ae19d48188697223a058c06d8c5504462d0c0708b9881df134c2e5815681db08bc658801a81d318ec92f40e78f5a022a072c4d30d7e13fc0ab86a10d3a40c456f8a6907de03a2070c0b10129030e7d984ae816f134c05140b19f3221340b48310815b088c051c1170cea19fc80d4003800603fa049c0031535024600190fe811f000c191408d80063fc2045c0030e6d021677c8d1d1df9020e4a9886e80ff287c0ef8a5280eb33044628c3480db32fc55394531949018e300861c80af09ec37a8b34809f050418b8235244500de1ba80ed071e05d404181a903561f6c7898d52801b00bc93e802f009200bc530800d0aa600fc2888172801b015c226803712f626f4006802f149e298453586d3014e22e431680030eee251c26783c5009e1a1410383051582140437f405794d6290c31780a7006e25ec52787771486113c006403780ae00bc00c400d801a09ac01b8a4f14d61b4c053869b0c5a015c9d889bc801b00bc530800d144e00dc031822314d618b41b9863b055e0274036931324f501b65278a6b0da6029c4de84cf270e0c040b68f7280c700dc5278a6b0da6029c02b89bd0c5a328202bd313148600bc24c8a60806f27b4053805714d627b431880a7005e1b4c34d801912f64d0a017c06300da01fc01780a3006e27b404287a912f6054c2b8807501ba037c060810f088e00847148e1704fa0a047124037801a289c73a802f00fe26f4031800d144e029c527897b0c7600dc7cc8d3906262854180838b28aa475c2dd8b6724424ff4632402f8a8a003451386fb1cf615d403f806d010a290c4de80a70d3629ac31786d30db21d9c9c38191149e04d4256802f00f101fe0368a43001a289c2a881f100fe1dcc04584ad249201e2045c00d144e0dd4694407f94b21ea4527806d014600345138a4314d632ec2ad8bcb23b229ba03cc497005501b60068a2700cf0db4310406380c63e6401b4063814e019c0318223001a289c1b6862100da16cc2d8831128be0c0450a838b23ae36cc5a9829304260204873812320b2021447b406d801a289c17a8cdb0a9a25ea033c063001a289c31d8cdb1a9a) (ReplayFast.packedGroup 6 0x55424d88f305de0b8c0724025812a158c2b2820b206221543dd88f9032a2cdc1d0837d00490256105903110923c8c34f91cf032a529c59b4091a626019c31c82d703fe3ddc7f393b280cf0244033866081230244049c63903fe15142b68c470a2a16448d480b481231adc0488a1280c301840494091896618e435a8f61046201640ff4085a23e0212045c6b7028d0216000800881034c4c31d81790ada4da44e394091b1a186203fc63900fe16ea03ac01701a501be037800280db1a5c40e8f9115a101ae31d836f060e08b413c93cd23ae0912024c3b7232900fe34d8b8a805f0684213802a805b1a3c162401d95121adc015828506a2103401786b715120024091802b0c1e0d44016801d014e198411185b3007e148c901403f8d9a336c92d89aa805f1adc5448009024600ac3078351005a007405386cd050a19841118d6d1ad616cc2918cdb286626aa00ec0a7001200ac0918a890446183c00e402d80562a243048009044614140fe801da4b62832004ca89050a1ea400e8009005a00ba00ec6b706a200240248a89005600fc30c8d93003a34b434984d109fe00ba00ec22d003a437c1db85d2807f082c0158d6d082e00ba004c04915121adc01586390aa6082c004803f21be13241a894310c32319c042402f9512088c053820b0d7e212c3ca9433005e2b1c53983e6809300c4053804924322a2410580ac809318e43308cdb0091017e5dd881c80af00ac2828b59052d013e2a48002805f19ec34f86a306222dfa016c6970056141c6e089e7147a1b4434f80d90129009624f8090802b1abc36440059dfa09746b44003802a287c0018005089a0094515400581ae0012001c005003e145c00180050df21c7c51d4015802a029a010c5ff0055005600a89e5004200140638002804300544f280250056000c989888b004a000c9898b8c802b00540104025801e0012010c27f0032000a00ac0050006154452d80150bf6184431a82eb0006048c52a82290c8a040405e81a3106e077409a878b06e22c4200acc970009001e11482e70d3629fa002c007000a000c0c186610416009c42888550f021eec00a93130036088c52d869f004230cc4b68c87160e18cc17692fd093208fc8158b5504d206dc16186490125008652d862d002a00140019313003608bc116800706ee18ec6bf8661004e2124791884b10520c64105869f0e122fac8e783790042055418392090efa263458240218572071449983850f5a022a00ac015000a001c3308027109634dc00280070cc2009c42a87bb10961e2c0018c3316be4c2478d8371060e476a00ac015000e015c0028a5b093631c45af4015800a001c5c28a01163e0bac24d8a5a800f001452d820b20622134003869725ce080a003c003262618ec66d800715e6126458140078c76000c66d800514b6000c989863b000e320c6438605190a497c5c64007800a296c31d8499197e181424b8cbd24be00aa002c00500060084644863b000e336c24c8cc0800f296c61a8ccb0c86001c5fd86a7002a0092003c007000a000c6658643186a02ec99d874b0c76207442d886d103e0314533931f161217ec5c54007800a000c6658643186a02ec5dc837712f2088c116822f0f422c245fd82ed060e004c53385a5113100165b0800314b64cec6658643005a00140038c3505d647543378490800f0e2c0034005805a296c6658bfb0d4e473c4368795000a2d82016c00326762d841bc802d000e2fec5dc803b1611001e00c81a50102344c1b8830723ae5154094800702ee17cc5b1402d86f2538c0018371060e0d8c7858b61186a0bac52d8ccb0c860084144802d14ce004c584402d8d6630da010c00301664c4c01086910b4e16a408a40218c7216d42fd85bb0446296c665864300064c4c5b086350032336c61a806b05d614dc43b400595462ee2001c0d5000600b4017800513ca18ec37b8021148e15340f7402180be029c001802d005e00144f2817100561bdc4da80a507ae013a002c02d000600bc0368a3b000a059403c4005936a01b451d809f00be287c0168003005e0bac13f81531312001445280bf28c6030406e80df0232295c010802304fa110c32b8e2c80db00b4001802f0a2e000c016802f0a9e017c50f82eb0c6a029c34d8f85019d013e0668a3a805b01d4013884b0d2e00b46998aa6805b00b4013804f10961a5c6998ca4809f134c036800328a2013c27f8223003602a416b868f0d12169c6de407f8d1e36f203ac05f0cc101b652d823500be2e140368b7906f6032c566406d91ce02c2016c0a70006153411a802d00da0544096928f076e082c09a8fb909fe1afc425933d1052296c52b86830c860d62036c01b044628ec10580da805b00b400d822304160424051402d8b06000a00ac2ed1611000e036807f0142000c581805f185e029c00a945f18da088c5ad812f197e00b465e401580be30bc3ca87b312a240aa001ca5b0da201d4050807f00da017c07d869b00062b8c01d8b3502de30c400a8c331a662082001d19d00061ec4791865f282103ee02f8b8501f62b32050c07500da017c5bc8bcf17ea2b6c34d8ba50f6634cc5fc407f80be1d2c03a806d0cc2332c5fd8c35198218b40ef87a714b501d6036805f152a29dc1768a8b154e25d452d406d936a296c02f806d00fe029c03a8c35166a02841bc8c330d36)))) (q (q (ReplayFast.packedGroup 6 0x1a4415d805a80a300346809266809306ec006404781ae0032022c60101fd00e6a2e800c806f1fac006402f80fa2d4200ec00d0d5600743644005801600bc0024035812e0112017c039006e35b2001c02d1322000a000c00d005e05943568513000212ac02392bf0069011e289801f00020d3409f402f8a26178400ec6110b4a2e8a000c00d02ca144c023861103e60004255818116622bec2d691ab0dc21b7400e814f005e3edc94f8be307ee1a445c18b9101e20cbc89293bf06d5011e00685130d6a1caa022c09b005900f6175836906ca09ac1bc8e68801335c401e80d7001100f600685170c9500ae1fd802a8073100c0154037880a00aa019c501005500c6306802a800714f4001402d8a82000a014c4410005009e0bd8002804b152c001401d8a8e000a00dc4b30005005e0f48036801300244bd400d80120032008d0a3049a093c01440098022005c00e802d0011005e00b801b0012004435b801900ca009200dc009002e000400b801b0116005c451800918463f0c061401b8012005c0008009003a0c1c8eb836d28aa0e2c23d8b5327fa0d24344811b0151002600b80090072009c79280170012447c00d8223243200f2013c0170012447c019801a802f029c01380170062011c31d80450446082c31680a2808f18ec0228223041653ac50086bb10961e54051925b062e2fc4539814126262a42022cb89151100c60138017002200c402385a50089011e5448a010446082c03a80a280631b4c00b85a5004e0044105862d019200c4022c0a90067131410885d080631adc5d98e72802f009c792820b002e00c4989801b044600f4539925b11cd00c610580110d16212c3ca8033004e048c34b8d33140203dc105868b10921e7c7928503288a514c0a1813b15222ab4455943304720c0c1128051011d005e01380110416048c345884b0032082c34b8031103a005c076807480631e543688030807b082c1f380a326fd00ce10586970d16212c0198b3d00bd00ce10580110d1621444128a49004e048c6d4803d00664c4c24c8c7b164631f201ecbf317de18145f8403384161a2c42888250ca636a4013820b02461adc0a983511c6a0cb481f88931aca27c2013c011003a009c016c3070b4a039c10d4027803a475c135830711a20e2ca2a836d005a048c35b922102a62acc63b8027003602a431c86890b4e090c1a493fd0a92463c89c8077032e1c3423540278d6e09ac559802710961e54111809901e900b6008801d00320c1c8eb945511a24c4c13c8177008a006a012c01d06ea004400c830700d61d6c63b401d8d6e004433086fd003a18ec0128033016215240f74025803a0044473802d0cc218b40128a971872514c046402d803a0044330802710aa1eec091862d25fa237c012c6330c5a1adc37e8661004e2124791805d2626000c64e8c8f0aba47dca03849d0c7e2d744c5802a803b2ce453d8661004e212c3ca81230d2e083401e4011803a160c0088025041a00740918697005a212c3ca803d903a00c633f86d316e2454c9bf402d8416009c34586bb0d7e2dcc33a8056804b00747978661004e212c105806d003a3cbc330802710961e54042801126261a5c48688e7005a34cc65c401d803a00f40738025003a004409180311b1a01e201ec01108d20074019c0271096006c11180b6803b00942a2866122f6006c7e186610b2a0072012c01b044600440918f85004a00f43198033248a2dfa019c633006500f65f480fd193900ce10581168063009c4258829193a32642fa815f05da09ac8eb8c20804b009c42580110d2e00946998c9c804b18cc0584011804a00c401980030cc22ce400840338066006c35b8a130066024c00d403380620094330803d006616bc6f88fc310b900f601985b3004a01640ff8066806700c433086b70066015406880310d6e00ac1aa840c806700c433080251be23f0c611871311062052018c0250d3e1b44105836d0c4248641f34025804a082c818884b0f2a18ec0188f2f0036088c6a6803d00663e4201ec20b128a3e42016c0e700d60c1c4ca863b04160504366809909fe0b2416b81ff04461ad401684df182202bc03f856f02f900c609180250cc2039c183836f00620214023862d00d61d6c51286b70cc201ec01e4047841640c442586d11c0a082c50e8da91b0900c63308995041640c442587950d3e1b4400d8223006200ac27e804707ce00ce04c88e70282282a018c66104161a7c368809519660f9a012c123004a024431d837704ea35fc019802b04ea19840c1820b2062212c2bc8049012a02042828031008d02560aa8605092e039c60e40818036088c1058081092e307a040d03110aa1eec42887810d3e0bb497e94a706fa2d54134847509e20182024c2750cc2006c1168377044615440c1820b206221543dd88510f02212c40187ed0f2a15e404c862d0c6604d460f804905da00f497e837d12822514134837f03ba018400185050ac614b2019c09104ea1984012801b0d6e03a431d837704ea35fc117822d0102145406885af0066271c19084b5068d02460128067824648649cf4025812200ac012863508290096048802b2626019c2c186390aa215e409182f50006060c105903110aa1eec4248f231096200c3f6802517d606545ab8b37074214140ee83710a59009604a86610632000c2b28563004a) (q (ReplayFast.packedGroup 6 0x285c091800b04520c1c1b88007001a00f2008c00113de0bac5318a510f6a00644df400d8daa009a002c001000a1b440538003234e048c05680450022060c00780310a56358400682510a662e2c0db837d0c9205cc030400d9672001600180050002469c52f800d1cc24c4c0a98067207e022c3348e0a801b1b44422871119a2048c53282ed23a1001600086d1234e190c3168123001e00c45c54003801a00141b7863b00ae011c091830700b2190c3168cd1001e000c027865300622ea4761801304b2361a002c001007218d402b86d1234e029c422878d024608a404d81b5020a002c148804f026a02741b8800500a900760b9807900d5006e03b80cc801b0c640064003823e000a00bc07b0005005601d8002800b00a42d290e1000a006400a4005804a001200ac005004a019a002c06f000a01f2008c06702a6002c05589a31c1637fc00882611bf10046705896b1bfe249412d8dfa801b00b4001400b814e09fc0058123001a0b9c0a9804519de0412006c00b0246029c02b86d10209002e017800312ba00b4005903f0da618c40538307000e1b8c00b400b92ba0cb48d381b5112500263208062800701440018095000b16940148ba28007000c00a800100fe001400492a11ef642fc93a90c3124a003486884090dba1b7c827896f02e6041c469400980160022002c00b000a002600a807f0ca635bc0b98432800b005403f8001001200140248022800b001400a8e4300fe4a840218018800b005403f92a10002000c00686dd0dbe001445d8096800b005403f800102a600140108e3310322b52005c015000601d400584d909ca0c1c23f400b802a01fc038805a800b019c19680af1c01000e0918051000a029c00180830446298c02e8a71142100160018173009a0072001c01500fe000c0288005006a004400540058246006c0018051002a1c7c0088037000a22fc66a80a107ed00d603c80ef02e6063c646401b801200547f3800300a2006c2118f090b1a28aa00dc0511fce000c00480970121002600a807f2519000e0008051006a0234024808d00620054039815309fe00247198003005202bc0538173142204e4029801b1e7100d6028815300ce25740448e00805f024c0534015811a01a401a80810db64a8400a828519c1005603c8099002a1b44040809f254208dc053869b243220743bf80710bf6194c058802f0172010201ac08d010201a405080a2802b027c01a80510029028e0898f4b2542028a058cf0502063bea034c0b11ad601a477b40b1820607046b3401582e6298a001c0030309003600a800c815f000c57e408381060032056c00301c502ae00181868153033c00640a3800616da050c0031245027e7b7800c8137000c49a4099950a003204bc00310e50256437800c8127000c48a4091a6020032047c0c70019023664f800c8117000c397408980062202043c00320150216001901681031b2c006407f8a32003203ec6c7001901ee361800c80ef1bdc00640758d5e0032039c6ad001901be355800c80db000c50e406b8006306a033c00303f101960018a1a80bf000c4d6405d8006288202cc0031449015e0018a28809f000c511404d8c2a0032023c003140d011600182f880771b1400640398006277201bc6c1001900d630b800c805b000c1a6402b992e0032014c6110019009628b800c801f003c006401f801a048c00780250c22007c03c800d234e29445258a39036a18e4026836f13c500960068c97003f05cc5244009801a000c92a883c8007000400180091472011c24c8a488013003431c802b0696000c0008a0d014e1a6c01c804f0daa00d4111945f0f3a1b643168a4c80070034015834b014e002436886d5003e00a409a812306ea00940138003035a02744f78659142d00a6004801f0da20004449401f801a19fc33e80a7247e007a004c0a7000200a40048141005a00dc4d88106806f00dc0148135001a18ec00f802b0d8a313c1b985bd0b6a08bc34885a71886220c3be83a70261000e00686f900de1b841b9802b004e000c0d481ad0d260a7c95440378052048c0048019006d00b6006802902461be401680f9006f0034000802b0696029c4f8803b134500b60068029014e0504155804f094a0034053802b0696000498989f10606048c34d816f207e246c4dc86010d521a1a014c00d00560d2c01486350c5a00b4597800d0c56007c05384ff027248640278038805b00340158001003e1b14315942709fe029c3168633005a04e40128153009e0d2c6278017049a32540228af6805b0034053801f09fe00b40278e530fea1e7418b8223006b0034015801f0d8a4692016c00d00560d2c5f24029801a007c27f80e1014d005e9a7800c8007003401280350df24c4c013801700e602ac0168003005203ca015c00d0fd600340008037003e145c015804982e6041a015c0370002054c02480231a3601a471740238112021c71780df004600ac1fb8e3080a3495400640499b2a003201bc00d009200dc0f883750df2185c6c08a2a80934bb40064037801a01441ba86f9077e0124150803706ea0004543405180a209d401bc037009228aa028c00d0df20dd41dd83bf059a3ef40284055a2c20062028c00d00a236541ba86f9077e00dc84d83bb1fa6000402a85bb0dc206bca0d83f700b50156006801f06ea1be41df909b006e) (ReplayFast.packedGroup 3 0xbb4004800d1c56021c71e864514d9003634d80030bf60bb40048a6d0002004434d801f000617ec1768009001e00cc52f86d10c8a00fc0668e60801318b4006400582460004004800b000617ec053869b013627bc00289ea8013004c4f780a70026048c11486350012029c3cc83110cfe46f2004c711001229b2009c1230022191436880a70d36004c00185fb11ea48645c54013800617ec32286d1014e1a6c26b80388023005c001400d8da6190441d40078ca638f2002c6d10c86012a001c02b000a000c3168a6c800700040018005000e469c09182ed15a214cc0429313148a003c03c40078002029c4f786350022))) (q (ReplayFast.packedGroup 2 0x72003c00d0002029c004806d0282000c00a8005001e16fc0a98011000e191402b401180020044036803306de017446d80650c6603ac052400d80be00260918005001a029c34d8011000617ec31d800f05da01e400481ef1376155c520400d8002029c09180050b7e1a6c0c1801f0282000c2fd801502a6) (q (ReplayFast.packedGroup 1 0x60028a690da2029c091804f05da000c00a869b13d218d400085510151001e0018029000a05cc52e40018002002a002c005000e4c4c0078009011e) (ReplayFast.packedGroup 0 0x1e001c0018029000a000403c801b147d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34902 : (runProg 6 (evenMask 217) (s34902,get4 s34902 0) p34902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z811,Z811⟩,⟨(R u40 Z1823 40),(R Z5490 u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 Z2673 56),(R Z7072 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3976 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,Z4926,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5716 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7501,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4251 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5155 u84 84),Z1235,Z1235⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3318,(R Z7755 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z647,Z4656,Z647,Z647⟩,⟨Z1571,(R Z5340 u90 90),Z1571,Z1571⟩,⟨(R u40 Z2472 40),Z6866,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z4831 u12 12) u76 76),Z859,Z859⟩,⟨Z1854,(R Z5607 u127 127),Z1854,Z1854⟩,⟨Z2740,Z7105,Z2740,Z2740⟩⟩,⟨⟨Z268,(R (R Z4011 u12 12) u76 76),Z268,Z268⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R u40 Z2052 40),Z5761,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4343,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5201 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,Z6741,Z2285,Z2285⟩,Z3359⟩,⟨⟨Z692,(R Z4731 u127 127),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6897,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R (R Z4855 u12 12) u76 76) u117 117),Z942,Z942⟩,⟨Z1908,(R Z5646 u127 127),Z1908,Z1908⟩,⟨(R u56 Z2826 56),Z7179,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z298,(R (R (R Z4046 u12 12) u76 76) u127 127),Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z5821,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3114,Z7622,Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4466 u127 127),Z459,Z459⟩,⟨Z1389,(R Z5254 u117 117),Z1389,Z1389⟩,⟨(R Z2346 u125 125),Z6806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3417⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨Z2619,Z6955,Z2619,Z2619⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,(R (R Z4887 u12 12) u76 76),Z983,Z983⟩,⟨(R (R Z1971 u98 98) u104 104),Z5680,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u56 Z2882 56),Z7367,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5098 u84 84) u117 117),Z1184,Z1184⟩,⟨(R u107 Z2222 107),(R Z5868 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3207 126),(R Z7705 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4551 u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u93 Z1490 93),Z5290,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2411,Z6837,Z2411,Z2411⟩,Z3454⟩,⟨⟨(R Z779 u12 12),(R (R Z4773 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨Z2651,(R Z6997 u28 28),Z2651,Z2651⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4801 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R Z5502 u127 127),Z1828,Z1828⟩,⟨(R u56 Z2683 56),Z7079,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3983 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),Z4955,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4286 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1276 121),(R Z5170 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6721 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3323,(R Z7769 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨Z1578,(R (R Z5348 u90 90) u117 117),Z1578,Z1578⟩,⟨Z2490,Z6884,Z2490,Z2490⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R (R (R Z4837 u12 12) u76 76) u127 127),Z875,Z875⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5613 u117 117),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2745,Z7122,Z2745,Z2745⟩⟩,⟨⟨Z272,(R (R Z4021 u12 12) u76 76),Z272,Z272⟩,⟨Z1124,Z5034,Z1124,Z1124⟩,⟨(R u57 Z2102 57),(R Z5767 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R (R Z7589 u28 28) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨Z2313,Z6768,Z2313,Z2313⟩,Z3376⟩,⟨⟨Z701,(R (R (R Z4735 u12 12) u76 76) u90 90),Z701,Z701⟩,⟨Z1639,(R Z5375 u90 90),Z1639,Z1639⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6920,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z4861 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),Z5653,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2833 56),(R Z7217 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4079,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z5831 u127 127),Z2166,Z2166⟩,⟨(R Z3119 u122 122),Z7641,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z464 u12 12),Z4485,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1393,Z5261,Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z6811,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6964,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z996 u28 28),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1975 u98 98),Z5691,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7434 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4183 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1195 56),(R Z5127 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2226 107),Z6029,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3228,Z7729,Z3228,Z3228⟩⟩,⟨⟨(R u107 Z538 107),Z4623,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5297 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2423 u43 43),(R Z6841 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3469⟩,⟨⟨Z787,(R (R Z4779 u12 12) u76 76),Z787,Z787⟩,⟨(R Z1791 u43 43),(R Z5463 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,Z7016,Z2657,Z2657⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4806 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5587,Z1833,Z1833⟩,⟨(R u114 Z2694 114),Z7083,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R Z4962 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5736,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u121 Z2962 121),Z7520,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4307 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5177 u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),Z6732,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3335,(R Z7801 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4672 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1590 93),(R Z5355 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2502 u104 104),Z6888,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4844 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5627,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z7130 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z290,(R (R Z4031 u12 12) u76 76),Z290,Z290⟩,⟨Z1128,(R Z5052 u117 117),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z5773 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5221 u127 127),Z1375,Z1375⟩,⟨(R Z2320 u46 46),Z6786,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3384⟩,⟨⟨Z705,(R (R Z4740 u12 12) u76 76),Z705,Z705⟩,⟨Z1643,(R (R Z5381 u90 90) u127 127),Z1643,Z1643⟩,⟨(R u114 Z2593 114),Z6928,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R (R Z4867 u12 12) u76 76) u127 127),Z969,Z969⟩,⟨(R u40 Z1927 40),(R Z5659 u117 117),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2839,(R Z7265 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z5843 u117 117),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7672,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4506,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5267 u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6817,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3441⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5436,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z6976,Z2640,Z2640⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1046,(R Z4906 u84 84),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5703 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2935 57),(R Z7461 u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4191 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),(R (R Z5134 u84 84) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2235 107),(R Z6409 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3233 u64 64),(R Z7740 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z621,(R Z4635 u117 117),Z621,Z621⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5309 u117 117) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u107 Z2432 107),Z6849,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3475⟩,⟨⟨Z800,(R (R (R Z4784 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨(R u107 Z1802 107),(R Z5469 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2661,Z7056,Z2661,Z2661⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4826 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1837 40),Z5600,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7096,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4002 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z4991,Z1108,Z1108⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5746 u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7566,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4318,Z387,Z387⟩,⟨Z1341,(R Z5193 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2276 107),Z6737,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3352⟩,⟨⟨Z681,(R Z4715 u117 117),Z681,Z681⟩,⟨Z1614,(R (R Z5362 u90 90) u127 127),Z1614,Z1614⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4849 u12 12) u76 76),Z926,Z926⟩,⟨Z1894,(R Z5634 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7146 u98 98),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z294,(R (R Z4041 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5062 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R Z7608 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z447,Z4450,Z447,Z447⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u7 Z714 7),(R (R Z4746 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5395 u90 90),Z1654,Z1654⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),Z6939,(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R (R Z4881 u12 12) u76 76),Z976,Z976⟩,⟨(R u40 Z1937 40),Z5665,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7303,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4119 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5091 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2217 107),(R (R Z5849 u117 117) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7694 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4523,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1481 93),(R Z5276 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2396,(R Z6829 u28 28),Z2396,Z2396⟩,Z3447⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5450 u117 117),Z1734,Z1734⟩,⟨Z2645,Z6990,Z2645,Z2645⟩,Z3665⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,⟨(R u93 Z1054 93),(R Z4916 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4237 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2239 107),Z6711,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3303 126),(R (R Z7746 u28 28) u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,Z4644,Z632,Z632⟩,⟨Z1553,(R Z5319 u90 90),Z1553,Z1553⟩,⟨Z2454,(R Z6860 u98 98),Z2454,Z2454⟩,Z3503⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,(R Z5484 u117 117),Z1818,Z1818⟩,⟨Z2665,Z7068,Z2665,Z2665⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1824 40),Z5492,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2674,(R Z7074 u98 98),Z2674,Z2674⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,(R Z4933 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4262 u90 90),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1239 57),(R Z5165 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6718,Z2254,Z2254⟩,⟨Z3319,(R Z7757 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z652,(R Z4658 u117 117),Z652,Z652⟩,⟨Z1572,(R Z5341 u90 90),Z1572,Z1572⟩,⟨(R (R Z2477 u46 46) u64 64),Z6867,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z4833 u12 12) u76 76),Z864,Z864⟩,⟨Z1864,Z5609,Z1864,Z1864⟩,⟨Z2741,Z7107,Z2741,Z2741⟩⟩,⟨⟨Z269,(R (R Z4012 u12 12) u76 76),Z269,Z269⟩,⟨Z1115,(R Z5017 u117 117),Z1115,Z1115⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7581,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R Z5204 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2294 u76 76),(R Z6756 u98 98),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3372⟩,⟨⟨Z693,(R Z4732 u127 127),Z693,Z693⟩,⟨Z1635,(R Z5371 u90 90),Z1635,Z1635⟩,⟨(R u57 Z2525 57),Z6898,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z4857 u12 12) u76 76),Z943,Z943⟩,⟨Z1919,(R Z5648 u117 117),Z1919,Z1919⟩,⟨(R u56 Z2827 56),Z7181,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5071 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u46 46),(R Z5822 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3115,Z7632,Z3115,Z3115⟩⟩,⟨⟨Z460,(R Z4467 u127 127),Z460,Z460⟩,⟨Z1390,(R Z5257 u127 127),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z6807,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3420⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6957,Z2620,Z2620⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R (R (R Z4888 u12 12) u76 76) u127 127),Z986,Z986⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5683 u117 117),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7370 u98 98),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),(R Z5119 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2223 107),(R (R Z5871 u117 117) u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3208 126),(R Z7708 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4575 u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5293,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2415,Z6838,Z2415,Z2415⟩,Z3455⟩,⟨⟨(R Z780 u12 12),(R (R Z4774 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1787 u43 43),Z5459,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,(R Z6999 u28 28),Z2652,Z2652⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R (R Z4802 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1829 40),(R Z5504 u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2684 56),Z7080,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z194,(R (R Z3984 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1098 u30 30),Z4958,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5731 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z7515,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4288 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6724,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3326,Z7776,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4669 u127 127),Z663,Z663⟩,⟨(R u93 Z1580 93),(R (R Z5351 u90 90) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2493,Z6885,Z2493,Z2493⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u50 50),(R (R Z4838 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1868 u98 98),Z5615,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2772,Z7124,Z2772,Z2772⟩⟩,⟨⟨Z287,(R (R Z4022 u12 12) u76 76),Z287,Z287⟩,⟨Z1125,(R Z5038 u117 117),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5769,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7590 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5214,Z1370,Z1370⟩,⟨(R Z2316 u46 46),Z6772,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3378⟩,⟨⟨Z702,(R (R Z4736 u12 12) u76 76),Z702,Z702⟩,⟨Z1640,(R Z5377 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R Z6924 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z4863 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),Z5655,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2834 56),(R Z7238 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4083,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R Z5833 u117 117),Z2175,Z2175⟩,⟨(R Z3120 u122 122),(R Z7650 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z473,Z4487,Z473,Z473⟩,⟨Z1427,Z5263,Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z6812,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6965,Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1023,Z1023⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5692 u127 127),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7445 u28 28) u98 98),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R Z5128 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2230 107),Z6031,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3230,Z7732,Z3230,Z3230⟩⟩,⟨⟨(R Z540 u76 76),Z4632,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5303 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2426 u43 43),(R Z6844 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3470⟩,⟨⟨Z788,(R (R (R Z4780 u12 12) u76 76) u117 117),Z788,Z788⟩,⟨(R u107 Z1793 107),Z5465,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R Z5594 u117 117),Z1834,Z1834⟩,⟨(R u114 Z2695 114),Z7084,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4981,Z1103,Z1103⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5737 u127 127),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u121 Z2963 121),Z7521,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5183 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2271 107),Z6733,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3337,(R Z7812 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4696 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),(R Z5356 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2504 u104 104),Z6889,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,(R (R (R Z4845 u12 12) u76 76) u117 117),Z919,Z919⟩,⟨Z1879,(R Z5628 u117 117),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7135 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z291,(R (R (R Z4034 u12 12) u76 76) u117 117),Z291,Z291⟩,⟨Z1129,(R (R Z5053 u117 117) u127 127),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5779 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7595 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4437,Z436,Z436⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2326,Z6793,Z2326,Z2326⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R Z4741 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,(R Z5390 u90 90),Z1644,Z1644⟩,⟨(R u114 Z2599 114),Z6934,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R Z4876 u12 12) u76 76),Z971,Z971⟩,⟨(R u40 Z1928 40),Z5661,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7295,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4106 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u98 98) u122 122),Z5845,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7687,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4508,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5269,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),Z6818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5443,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6978,Z2642,Z2642⟩,Z3651⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨(R Z1047 u29 29),(R Z4910 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5704 u117 117) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2936 57),(R Z7464 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4201,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5140 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2236 107),(R Z6411 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3234 u64 64),(R (R Z7741 u28 28) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4641,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1541 126),(R Z5312 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2438 107),Z6855,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3489⟩,⟨⟨Z804,(R (R (R Z4786 u12 12) u76 76) u90 90),Z804,Z804⟩,⟨(R u107 Z1805 107),(R Z5472 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2662,(R Z7060 u98 98),Z2662,Z2662⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z4827 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,Z5601,Z1838,Z1838⟩,⟨Z2722,(R Z7097 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4006 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,Z5005,Z1109,Z1109⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z5748 u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5196 u90 90),Z1358,Z1358⟩,⟨Z2279,(R Z6738 u28 28),Z2279,Z2279⟩,Z3353⟩,⟨⟨Z683,(R Z4716 u117 117),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6893 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z935,(R (R Z4851 u12 12) u76 76),Z935,Z935⟩,⟨Z1898,Z5636,Z1898,Z1898⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7156,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z295,(R (R Z4042 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5063 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z5788 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7612,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,Z4452,Z450,Z450⟩,⟨Z1386,Z5247,Z1386,Z1386⟩,⟨(R Z2342 u125 125),Z6799,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3412⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R (R Z5396 u90 90) u127 127),Z1655,Z1655⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),Z6940,(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R (R Z4882 u12 12) u76 76) u127 127),Z977,Z977⟩,⟨(R Z1949 u46 46),Z5667,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7309,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4127 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5094 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2219 107),(R Z5852 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3201 126),(R Z7695 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4527,Z493,Z493⟩,⟨(R u93 Z1484 93),Z5285,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2401,(R Z6831 u98 98),Z2401,Z2401⟩,Z3449⟩,⟨⟨Z754,(R (R (R Z4768 u12 12) u76 76) u90 90),Z754,Z754⟩,⟨(R Z1735 u50 50),(R Z5453 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2646,(R (R Z6993 u28 28) u98 98),Z2646,Z2646⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3947,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1060 93),(R (R Z4917 u84 84) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),Z5712,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4239 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5150 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2240 107),Z6713,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3306 126),(R (R Z7747 u28 28) u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4646 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5320 u90 90),Z1560,Z1560⟩,⟨(R u40 Z2459 40),(R Z6861 u98 98),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3505⟩,⟨⟨Z808,(R (R (R Z4791 u12 12) u76 76) u90 90),Z808,Z808⟩,⟨(R u40 Z1819 40),Z5486,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2666,Z7069,Z2666,Z2666⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1825 40),(R Z5493 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2675,Z7075,Z2675,Z2675⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z4937 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7510,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4263 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5167 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨Z3321,(R Z7765 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z653,(R Z4659 u117 117),Z653,Z653⟩,⟨(R Z1574 u29 29),(R Z5344 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2486,Z6868,Z2486,Z2486⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z866,(R (R (R Z4834 u12 12) u76 76) u117 117),Z866,Z866⟩,⟨(R (R Z1865 u98 98) u104 104),Z5610,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2743,Z7112,Z2743,Z2743⟩⟩,⟨⟨Z270,(R (R Z4018 u12 12) u76 76),Z270,Z270⟩,⟨Z1118,Z5019,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5764 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7586,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4352,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R Z5207 u90 90) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,Z3373⟩,⟨⟨Z699,(R (R (R Z4733 u12 12) u76 76) u84 84),Z699,Z699⟩,⟨Z1637,(R (R Z5372 u90 90) u127 127),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6899,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R (R (R Z4858 u12 12) u76 76) u127 127),Z954,Z954⟩,⟨(R Z1920 u117 117),(R (R Z5649 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2830 56),Z7185,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z303 7),Z4056,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z5828 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3117,Z7636,Z3117,Z3117⟩⟩,⟨⟨(R Z461 u12 12),Z4469,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,Z5258,Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R Z6808 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6960,Z2623,Z2623⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R (R (R Z4894 u12 12) u76 76) u117 117),Z989,Z989⟩,⟨(R (R Z1973 u98 98) u104 104),Z5685,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u56 Z2885 56),(R Z7401 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4175 u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R Z5120 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 Z2224 107),Z5977,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3209 126),Z7712,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4583,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5294 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2417,(R Z6839 u28 28),Z2417,Z2417⟩,Z3456⟩,⟨⟨Z782,(R (R Z4776 u12 12) u76 76),Z782,Z782⟩,⟨Z1788,(R Z5460 u117 117),Z1788,Z1788⟩,⟨Z2655,Z7003,Z2655,Z2655⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4803 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1830 40),(R (R Z5505 u117 117) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u56 Z2685 56),Z7081,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),Z4959,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),Z5733,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7516,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4299 u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5174 u84 84) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6729,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3328,(R Z7799 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4670 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1581 93),(R Z5352 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2499,Z6886,Z2499,Z2499⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R (R Z4839 u12 12) u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1869 u104 104),(R Z5616 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7127,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z288,(R (R Z4023 u12 12) u76 76),Z288,Z288⟩,⟨Z1126,(R Z5047 u117 117),Z1126,Z1126⟩,⟨(R u121 Z2115 121),(R Z5770 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4367 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨(R Z2318 u46 46),Z6782,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3380⟩,⟨⟨Z703,(R (R Z4738 u12 12) u76 76),Z703,Z703⟩,⟨Z1641,(R (R Z5378 u90 90) u117 117),Z1641,Z1641⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨Z2836,(R Z7255 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),Z4091,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z5834 u117 117) u127 127),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R Z3121 u122 122),(R Z7651 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z484,Z4494,Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5264 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6814,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6969,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1030,Z1030⟩,⟨Z1977,(R Z5698 u117 117),Z1977,Z1977⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7447 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4186 u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1200 56),(R Z5131 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2232 107),Z6111,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3231,(R Z7734 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4633 u117 117),Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5306 u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u107 Z2428 107),(R Z6846 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3471⟩,⟨⟨Z798,(R (R Z4782 u12 12) u76 76),Z798,Z798⟩,⟨(R u107 Z1796 107),Z5466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2659,Z7026,Z2659,Z2659⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4811 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1835 40),(R Z5597 u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,(R Z7085 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3990 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4983,Z1105,Z1105⟩,⟨(R u40 Z2041 40),(R Z5743 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7527 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4310 u90 90) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2273 107),Z6734,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3341,Z7822,Z3341,Z3341⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨(R Z1604 u127 127),(R (R Z5359 u90 90) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2505 u104 104),Z6890,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4847 u12 12) u76 76),Z922,Z922⟩,⟨Z1888,Z5630,Z1888,Z1888⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7136 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z292,(R (R (R Z4035 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5782 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z440,Z4442,Z440,Z440⟩,⟨Z1379,Z5239,Z1379,Z1379⟩,⟨Z2332,Z6794,Z2332,Z2332⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R (R Z4743 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z5392 u90 90),Z1649,Z1649⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),(R Z6936 u28 28),(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z4878 u12 12) u76 76),Z973,Z973⟩,⟨Z1931,(R Z5662 u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7299 u98 98),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4107 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z5846 u127 127),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4510 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5270,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6819 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3445⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),Z5446,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2643,Z6980,Z2643,Z2643⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1049 u29 29),(R Z4911 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5707 u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2938 57),(R Z7465 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4225,Z334,Z334⟩,⟨Z1210,(R Z5141 u84 84),Z1210,Z1210⟩,⟨(R u107 Z2237 107),Z6519,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3235 u64 64),(R (R Z7742 u28 28) u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4642,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1542 126),(R Z5315 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2440 107),(R Z6856 u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3498⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 Z1808 107),Z5481,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2663,Z7061,Z2663,Z2663⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4828 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨Z2731,(R Z7099 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4007 u12 12) u76 76),Z247,Z247⟩,⟨Z1110,Z5007,Z1110,Z1110⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5749 u117 117) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3018,Z7571,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4327,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1362 u28 28),(R Z5197 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,Z6739,Z2280,Z2280⟩,Z3355⟩,⟨⟨Z685,(R (R Z4719 u117 117) u127 127),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6894,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z4852 u12 12) u76 76),Z938,Z938⟩,⟨Z1899,(R Z5637 u127 127),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z7169,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R (R Z4043 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5065 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z7614,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z457,(R Z4455 u117 117),Z457,Z457⟩,⟨Z1387,Z5250,Z1387,Z1387⟩,⟨(R Z2344 u125 125),Z6804,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u7 Z719 7),(R (R Z4749 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5398 u90 90),Z1656,Z1656⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),Z6942,(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3874,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z980,(R (R Z4884 u12 12) u76 76),Z980,Z980⟩,⟨Z1959,(R Z5668 u117 117),Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7322 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4130 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5095 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2220 107),(R Z5864 u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4536,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1485 93),Z5287,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2404,Z6832,Z2404,Z2404⟩,Z3451⟩,⟨⟨Z758,(R (R Z4771 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1736 u50 50),Z5454,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2647,(R Z6994 u28 28),Z2647,Z2647⟩,Z3670⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3974 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1072 u117 117),(R Z4919 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5713 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7499,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4247,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5152 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2241 107),Z6715,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7752 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4647 u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1562,(R Z5322 u90 90),Z1562,Z1562⟩,⟨Z2461,Z6863,Z2461,Z2461⟩,Z3506⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1820,(R Z5487 u127 127),Z1820,Z1820⟩,⟨(R u56 Z2671 56),Z7070,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R (R Z4800 u12 12) u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1827,(R Z5499 u117 117),Z1827,Z1827⟩,⟨Z2676,Z7078,Z2676,Z2676⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z4954,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5728 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),(R Z7512 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4283 u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5168 u84 84) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2259,Z6720,Z2259,Z2259⟩,⟨Z3322,(R Z7768 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z654,Z4665,Z654,Z654⟩,⟨(R Z1577 u29 29),(R Z5345 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2487,Z6883,Z2487,Z2487⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,(R (R Z4836 u12 12) u76 76),Z869,Z869⟩,⟨(R (R Z1866 u98 98) u104 104),Z5612,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2744,(R Z7118 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z271,(R (R Z4019 u12 12) u76 76),Z271,Z271⟩,⟨Z1123,(R Z5032 u117 117),Z1123,Z1123⟩,⟨(R u57 Z2100 57),Z5766,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),(R Z7588 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4355 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,Z3375⟩,⟨⟨Z700,(R (R Z4734 u12 12) u76 76),Z700,Z700⟩,⟨Z1638,(R Z5374 u90 90),Z1638,Z1638⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6900,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z4860 u12 12) u76 76),Z958,Z958⟩,⟨(R Z1921 u117 117),(R Z5652 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2832 56),Z7204,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4058 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),Z5830,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3118 u122 122),Z7639,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z462 u12 12),Z4472,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,Z5260,Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z6810 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3424⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z6961 u28 28),Z2630,Z2630⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z4896 u12 12) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1974 u104 104),(R Z5689 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7413 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4176 u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5125 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2225 107),Z6001,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7728,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4587 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5296,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2422 u43 43),(R (R Z6840 u28 28) u98 98),(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3458⟩,⟨⟨(R Z783 u12 12),(R (R Z4777 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1790 u43 43),Z5462,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2656,(R Z7009 u98 98),Z2656,Z2656⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R (R Z4805 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1831 40),(R Z5508 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2686,Z7082,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z4961,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2024 u104 104),(R Z5734 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z7518,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4306 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5176 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2269 107),Z6731,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3333,(R Z7800 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4671 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1582 93),(R Z5353 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2501 u104 104),Z6887,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z909 114),(R (R Z4842 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5625,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u62 Z2780 62),(R (R Z7129 u28 28) u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z289,(R (R Z4030 u12 12) u76 76),Z289,Z289⟩,⟨Z1127,(R Z5050 u127 127),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7593 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5218 u117 117),Z1373,Z1373⟩,⟨(R Z2319 u46 46),(R Z6783 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3382⟩,⟨⟨Z704,(R (R Z4739 u12 12) u76 76),Z704,Z704⟩,⟨Z1642,(R Z5380 u90 90),Z1642,Z1642⟩,⟨(R u114 Z2590 114),Z6926,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z4866 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1925 40),Z5658,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2838,Z7262,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),Z4095,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u122 122),(R Z5837 u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3123 u122 122),Z7667,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4496,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5266,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6816,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z6972 u28 28),Z2637,Z2637⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5701 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2933 57),(R Z7449 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4187 u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1201 56),(R Z5133 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u107 Z2233 107),Z6127,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3232 u64 64),(R Z7739 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4634 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5308 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2429,(R Z6847 u28 28),Z2429,Z2429⟩,Z3472⟩,⟨⟨Z799,(R (R (R Z4783 u12 12) u76 76) u127 127),Z799,Z799⟩,⟨(R u107 Z1799 107),Z5468,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2660,Z7036,Z2660,Z2660⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1836 40),Z5598,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u114 Z2706 114),Z7089,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3999 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R Z4987 u117 117),Z1106,Z1106⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5745,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4311 u90 90) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z6735,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3351,Z7851,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4708 u127 127),Z680,Z680⟩,⟨Z1606,(R Z5361 u90 90),Z1606,Z1606⟩,⟨(R Z2506 u104 104),(R Z6891 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R (R Z4848 u12 12) u76 76) u127 127),Z924,Z924⟩,⟨Z1893,Z5633,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z7145 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,(R (R (R Z4036 u12 12) u76 76) u117 117),Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5058 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5784 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z7605 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z446,Z4443,Z446,Z446⟩,⟨Z1381,(R Z5243 u117 117),Z1381,Z1381⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R (R Z4744 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R (R Z5393 u90 90) u117 117),Z1650,Z1650⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6938 u98 98),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R (R (R Z4879 u12 12) u76 76) u117 117),Z974,Z974⟩,⟨(R u40 Z1936 40),Z5664,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7300,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5090 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2216 107),(R Z5848 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3181 62),(R Z7693 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4511 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1476 93),(R Z5273 u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2394 126),Z6822,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5447,Z1723,Z1723⟩,⟨Z2644,Z6988,Z2644,Z2644⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3903 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1051 93),(R Z4913 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R Z5144 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2238 107),Z6525,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3302 126),(R (R Z7744 u28 28) u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4643,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1546 126),(R Z5316 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R Z6859 u98 98),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨Z2664,Z7064,Z2664,Z2664⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4830 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z5604 u117 117),Z1853,Z1853⟩,⟨Z2735,Z7100,Z2735,Z2735⟩⟩,⟨⟨Z267,(R (R Z4010 u12 12) u76 76),Z267,Z267⟩,⟨Z1112,(R Z5008 u117 117),Z1112,Z1112⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5752 u127 127),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u57 Z3019 57),Z7577,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5200 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,(R Z6740 u98 98),Z2282,Z2282⟩,Z3357⟩,⟨⟨Z689,(R Z4730 u127 127),Z689,Z689⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5366 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z4854 u12 12) u76 76),Z940,Z940⟩,⟨Z1902,(R Z5643 u117 117),Z1902,Z1902⟩,⟨Z2825,Z7172,Z2825,Z2825⟩⟩,⟨⟨Z297,(R (R Z4044 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5066 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z5819 u117 117),Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),Z7617,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z458,Z4462,Z458,Z458⟩,⟨Z1388,Z5251,Z1388,Z1388⟩,⟨(R Z2345 u125 125),Z6805,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,(R (R Z5399 u90 90) u117 117),Z1658,Z1658⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z982,(R (R (R Z4885 u12 12) u76 76) u117 117),Z982,Z982⟩,⟨Z1960,(R Z5671 u127 127),Z1960,Z1960⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7358 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4131 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5097 u84 84),Z1183,Z1183⟩,⟨(R u107 Z2221 107),(R (R Z5865 u117 117) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),Z7698,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4539 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u93 Z1487 93),(R Z5288 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,Z6835,Z2409,Z2409⟩,Z3452⟩,⟨⟨Z774,(R (R Z4772 u12 12) u76 76),Z774,Z774⟩,⟨(R Z1738 u50 50),Z5456,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2649,(R Z6995 u28 28),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨Z180,(R (R Z3975 u12 12) u76 76),Z180,Z180⟩,⟨Z1076,Z4922,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7500,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5153 u84 84) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z644 93),Z4654,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1563,(R (R Z5326 u90 90) u127 127),Z1563,Z1563⟩,⟨(R u40 Z2463 40),Z6865,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3509⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1822,Z5489,Z1822,Z1822⟩,⟨(R u56 Z2672 56),Z7071,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34902 ok34902)
