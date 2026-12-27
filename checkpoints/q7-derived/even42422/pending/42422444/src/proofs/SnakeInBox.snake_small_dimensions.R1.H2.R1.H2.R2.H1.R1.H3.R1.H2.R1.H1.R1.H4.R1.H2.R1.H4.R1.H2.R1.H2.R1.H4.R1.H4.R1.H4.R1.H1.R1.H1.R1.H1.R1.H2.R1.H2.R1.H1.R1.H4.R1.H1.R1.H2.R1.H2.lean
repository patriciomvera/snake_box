import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s12086 : Store4 := (node (node (node (node (node (lf 155653) (lf 990909030104334484) (lf 1130512371275055172) (lf 155653)) (node (lf 12416360585) (lf 140754200477880) (lf 12416360585) (lf 12416360585)) (node (lf 3154468903) (lf 3539321) (lf 3154468903) (lf 3154468903)) (node (lf 1468216364308684866) (lf 1130507970409906202) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 11074084997) (lf 1843297) (lf 16846274648) (lf 11074084997)) (node (lf 8117414157133615939724) (lf 3227907) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 57729796874249) (lf 1130517866417356832) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 1433745) (lf 15570862244) (lf 1433745) (lf 1433745)) (node (lf 11208532131) (lf 3195163) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 8265123235300205346880) (lf 4362592315) (lf 4362592315)) (node (lf 120959836651660) (lf 138004682555430) (lf 120959836651660) (lf 120959836651660))) (node (node (lf 14026940557) (lf 16040706222) (lf 14026940557) (lf 14026940557)) (node (lf 1342104577880973346) (lf 3547567) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 9445602264933327044768) (lf 138004682309640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14966972615) (lf 1130517867491098672) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 548883) (lf 52232909840411) (lf 138004682801220) (lf 548883)) (node (lf 50031738724379) (lf 2056413) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879702695) (lf 3359103) (lf 11879702695) (lf 11879702695)) (node (lf 13893181639) (lf 1130517866014703642) (lf 13893181639) (lf 13893181639))) (node (node (lf 1188989885118226436) (lf 9445746397716005126304) (lf 130854232883212) (lf 1188989885118226436)) (node (lf 4228128799) (lf 3178761) (lf 4228128799) (lf 4228128799)) (node (lf 2523156) (lf 1736788) (lf 2523156) (lf 2523156)) (node (lf 128106595131529) (lf 1130514568150859812) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 1187857) (lf 131407277777063) (lf 1187857) (lf 1187857)) (node (lf 15235113123) (lf 3162407) (lf 15235113123) (lf 15235113123)) (node (lf 105565935583406) (lf 1130491476527284232) (lf 105565935583406) (lf 105565935583406)) (node (lf 5436465223) (lf 1130511270018580522) (lf 5436465223) (lf 5436465223))) (node (node (lf 14027071633) (lf 2023651) (lf 14027071633) (lf 14027071633)) (node (lf 11879669925) (lf 3293511) (lf 11879669925) (lf 11879669925)) (node (lf 5033730115) (lf 1130507969470382092) (lf 5033730115) (lf 5033730115)) (node (lf 1712209) (lf 138002266783818) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1597573) (lf 15101304989) (lf 1130531063107223622) (lf 1597573)) (node (lf 120409073885339) (lf 3129406) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226795) (lf 1277980) (lf 12819226795) (lf 12819226795)) (node (lf 40136939708425) (lf 138004682457114) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1206980094371930116) (lf 1859747) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1318945) (lf 3244301) (lf 1318945) (lf 1318945)) (node (lf 34638576050203) (lf 8265006138411358617658) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698504387) (lf 1130500274633703462) (lf 14698504387) (lf 14698504387))) (node (node (lf 3288473609) (lf 9076870067985174806694) (lf 3288473609) (lf 3288473609)) (node (lf 1324114368627269666) (lf 3195179) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 106115691389105) (lf 1130500272620437512) (lf 106115691389105) (lf 106115691389105)) (node (lf 6375989319) (lf 138000118513706) (lf 6375989319) (lf 6375989319))) (node (node (lf 5704491029) (lf 2056403) (lf 5704491029) (lf 5704491029)) (node (lf 103365905563812) (lf 3277151) (lf 103365905563812) (lf 103365905563812)) (node (lf 13624729795) (lf 138004682342412) (lf 13624729795) (lf 13624729795)) (node (lf 15101206729) (lf 1130511271360757822) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 2483101701) (lf 6510338139) (lf 1130525565817438282) (lf 2483101701)) (node (lf 18143888236565) (lf 141303889002688) (lf 18143888236565) (lf 18143888236565)) (node (lf 16040583343) (lf 8043681221830785957916) (lf 16040583343) (lf 16040583343)) (node (lf 57729259986953) (lf 138001058627616) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 1187981) (lf 15637979301) (lf 1187981) (lf 1187981)) (node (lf 15100813469) (lf 3244303) (lf 15100813469) (lf 15100813469)) (node (lf 1581245) (lf 8265123232001670463546) (lf 1581245) (lf 1581245)) (node (lf 13624713357) (lf 1130512369261789222) (lf 13624713357) (lf 13624713357))) (node (node (lf 5436219409) (lf 16712016073) (lf 5436219409) (lf 5436219409)) (node (lf 15436464295) (lf 3391797) (lf 15436464295) (lf 15436464295)) (node (lf 7121298999747529801888) (lf 1130514566271811592) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040730831) (lf 138001058758704) (lf 16040730831) (lf 16040730831))) (node (node (lf 1319049) (lf 2023655) (lf 1319049) (lf 1319049)) (node (lf 1433647) (lf 3375481) (lf 1433647) (lf 1433647)) (node (lf 1745093) (lf 1130494776270176282) (lf 1745093) (lf 1745093)) (node (lf 1745107) (lf 138001460691006) (lf 1745107) (lf 1745107))))) (node (node (node (node (lf 286725) (lf 1827015) (lf 1130517868833275972) (lf 286725)) (node (lf 12416458889) (lf 2056411) (lf 12416458889) (lf 12416458889)) (node (lf 4228243499) (lf 3187075) (lf 4228243499) (lf 4228243499)) (node (lf 12027736546106405347394) (lf 1130511268944838682) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 13221568645) (lf 53332689952801) (lf 138004683014238) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 3252619) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953460881) (lf 1572928) (lf 12953460881) (lf 12953460881)) (node (lf 114912455614661) (lf 1130525562998865952) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 1695889) (lf 1892455) (lf 1695889) (lf 1695889)) (node (lf 11476967587) (lf 3178785) (lf 11476967587) (lf 11476967587)) (node (lf 532543) (lf 123159932829786) (lf 532543) (lf 532543)) (node (lf 120960239304844) (lf 1130500274902138922) (lf 120960239304844) (lf 120960239304844))) (node (node (lf 11879456905) (lf 131407076245678) (lf 11879456905) (lf 11879456905)) (node (lf 12550791339) (lf 3162439) (lf 12550791339) (lf 12550791339)) (node (lf 9445602263833815416992) (lf 1130494775330652172) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040714439) (lf 1130525564072607792) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 548899) (lf 120410684874907) (lf 1130514570432561222) (lf 548899)) (node (lf 50031738740763) (lf 2056381) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (node (lf 1035941177416278210) (lf 137999044771866) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 145140366835721) (lf 1153045214430625952) (lf 145140366835721) (lf 145140366835721)) (node (lf 4228112411) (lf 3227913) (lf 4228112411) (lf 4228112411)) (node (lf 2539582) (lf 1884262) (lf 2539582) (lf 2539582)) (node (lf 128107132035209) (lf 1130525563267301412) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 1140957193) (lf 131407143297191) (lf 1140957193) (lf 1140957193)) (node (lf 1351717) (lf 3227943) (lf 1351717) (lf 1351717)) (node (lf 12819316910) (lf 1130493675550572552) (lf 12819316910) (lf 12819316910)) (node (lf 6376005711) (lf 1130512369530224682) (lf 6376005711) (lf 6376005711))) (node (node (lf 14027202705) (lf 2023635) (lf 14027202705) (lf 14027202705)) (node (lf 11879669901) (lf 3342663) (lf 11879669901) (lf 11879669901)) (node (lf 5033746499) (lf 1130512367516958732) (lf 5033746499) (lf 5033746499)) (node (lf 5436465225) (lf 138002669437008) (lf 5436465225) (lf 5436465225)))) (node (node (node (lf 1597603) (lf 1810645) (lf 138004682817606) (lf 1597603)) (node (lf 119859250954395) (lf 17249018081) (lf 119859250954395) (lf 119859250954395)) (node (lf 16040452267) (lf 7379535384781250838556) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874311) (lf 1130494776672829472) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 1206980094371930116) (lf 15504007363) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 10625612834976808796176) (lf 3326221) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (node (lf 119860593516738) (lf 138001058676774) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 5435957257) (lf 8121032807) (lf 5435957257) (lf 5435957257)) (node (lf 11678310562) (lf 3244331) (lf 11678310562) (lf 11678310562)) (node (lf 106115691389089) (lf 138001058430984) (lf 106115691389089) (lf 106115691389089)) (node (lf 14027448523) (lf 1130525563669954602) (lf 14027448523) (lf 14027448523))) (node (node (lf 10537312389) (lf 1859795) (lf 10537312389) (lf 10537312389)) (node (lf 103365905563788) (lf 3318163) (lf 103365905563788) (lf 103365905563788)) (node (lf 15235375299) (lf 1130517865612050452) (lf 15235375299) (lf 15235375299)) (node (lf 14027399313) (lf 1130512370872401982) (lf 14027399313) (lf 14027399313)))) (node (node (node (lf 4630585349) (lf 6376087631) (lf 138004682850378) (lf 4630585349)) (node (lf 18143888236557) (lf 3162371) (lf 18143888236557) (lf 18143888236557)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535120437257) (lf 1130507970812559392) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 10537246853) (lf 15571108036) (lf 10537246853) (lf 10537246853)) (node (lf 1335331) (lf 3260687) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 8486484160886587736122) (lf 12953559197) (lf 12953559197)) (node (lf 14027366541) (lf 1130514568285077542) (lf 14027366541) (lf 14027366541))) (node (node (lf 9731940489) (lf 136355080093896) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 3522869) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545776) (lf 1130517864806744072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13893198023) (lf 1130507971886301232) (lf 13893198023) (lf 13893198023))) (node (node (lf 1515681) (lf 25233924200) (lf 1515681) (lf 1515681)) (node (lf 3288719403) (lf 3408249) (lf 3288719403) (lf 3288719403)) (node (lf 1613957) (lf 1130496975293464602) (lf 1613957) (lf 1613957)) (node (lf 1794259) (lf 1130525565012131902) (lf 1794259) (lf 1794259))))) (node (node (node (node (lf 548869) (lf 135254830104774) (lf 138001863344196) (lf 548869)) (node (lf 1269787) (lf 2056379) (lf 1269787) (lf 1269787)) (node (lf 4228243495) (lf 3219847) (lf 4228243495) (lf 4228243495)) (node (lf 1468229558850879559) (lf 1130512368456482842) (lf 1468229558850879559) (lf 1468229558850879559))) (node (node (lf 145136608681988) (lf 123710025113761) (lf 138004683096168) (lf 145136608681988)) (node (lf 8117414157133615890572) (lf 3318163) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105564995960976) (lf 1638472) (lf 105564995960976) (lf 105564995960976)) (node (lf 110514274869385) (lf 138004682506272) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 1695919) (lf 57731273252903) (lf 1695919) (lf 1695919)) (node (lf 11476983971) (lf 3244321) (lf 11476983971) (lf 11476983971)) (node (lf 516155) (lf 1130480481410842632) (lf 516155) (lf 516155)) (node (lf 1695823) (lf 138001058709546) (lf 1695823) (lf 1695823))) (node (node (lf 14026940553) (lf 7047094321) (lf 14026940553) (lf 14026940553)) (node (lf 12550758563) (lf 3211591) (lf 12550758563) (lf 12550758563)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 16040845519) (lf 138004682637360) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1161964990027153412) (lf 1810651) (lf 1130517868967493702) (lf 1161964990027153412)) (node (lf 50031738707987) (lf 2105533) (lf 50031738707987) (lf 50031738707987)) (node (lf 16040468655) (lf 3441023) (lf 16040468655) (lf 16040468655)) (node (lf 1646665) (lf 1130525562596212762) (lf 1646665) (lf 1646665))) (node (node (lf 109960827576452) (lf 1892579) (lf 109960827576452) (lf 109960827576452)) (node (lf 6375596059) (lf 3178765) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 2031736) (lf 16711688377) (lf 16711688377)) (node (lf 1663051) (lf 138004682539044) (lf 1663051) (lf 1663051))) (node (node (lf 5435957261) (lf 9076870068535266394310) (lf 5435957261) (lf 5435957261)) (node (lf 1351843) (lf 3309863) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727))) (node (node (lf 1812111379) (lf 2023603) (lf 1812111379) (lf 1812111379)) (node (lf 11476967565) (lf 3195211) (lf 11476967565) (lf 11476967565)) (node (lf 13356277955) (lf 1130517865075179532) (lf 13356277955) (lf 13356277955)) (node (lf 12396644407632502259728) (lf 138003608961118) (lf 12396644407632502259728) (lf 12396644407632502259728)))) (node (node (node (lf 13020446852) (lf 1810589) (lf 1130517869235929162) (lf 13020446852)) (node (lf 14631256219) (lf 17249018049) (lf 14631256219) (lf 14631256219)) (node (lf 12819226791) (lf 8043618171436002656284) (lf 12819226791) (lf 12819226791)) (node (lf 44535120453641) (lf 1130496975696117792) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 147335631970308) (lf 15504007331) (lf 147335631970308) (lf 147335631970308)) (node (lf 10625756967207516225552) (lf 3162383) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9224227824150620029098) (lf 9150449853951027707962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14027415749) (lf 1130507971215212582) (lf 14027415749) (lf 14027415749))) (node (node (lf 3288604689) (lf 8121032777) (lf 3288604689) (lf 3288604689)) (node (lf 126455515504802) (lf 3309867) (lf 126455515504802) (lf 126455515504802)) (node (lf 106115691323553) (lf 1130507969201946632) (lf 106115691323553) (lf 106115691323553)) (node (lf 14027448519) (lf 1130531061228175402) (lf 14027448519) (lf 14027448519))) (node (node (lf 1220745) (lf 1126035161941164210) (lf 1220745) (lf 1220745)) (node (lf 103365502861452) (lf 3285391) (lf 103365502861452) (lf 103365502861452)) (node (lf 1614019) (lf 138004682407956) (lf 1614019) (lf 1614019)) (node (lf 15101206673) (lf 1130514569895690302) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 2483134469) (lf 12913153249393756454942) (lf 1130525566220091472) (lf 2483134469)) (node (lf 88521223397517) (lf 3187075) (lf 88521223397517) (lf 88521223397517)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 48933166948361) (lf 1130512368859136032) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 1286285) (lf 15571108004) (lf 1286285) (lf 1286285)) (node (lf 2617548835) (lf 3293455) (lf 2617548835) (lf 2617548835)) (node (lf 1548445) (lf 119859250413626) (lf 1548445) (lf 1548445)) (node (lf 120960239354052) (lf 1130517866820010022) (lf 120960239354052) (lf 120960239354052))) (node (node (lf 10805715085) (lf 16040902862) (lf 10805715085) (lf 10805715085)) (node (lf 32438747488291) (lf 3424567) (lf 32438747488291) (lf 32438747488291)) (node (lf 9445602264933595545760) (lf 1130525561388253192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14966972619) (lf 1130512369932877872) (lf 14966972619) (lf 14966972619))) (node (node (lf 1515657) (lf 25233924184) (lf 1515657) (lf 1515657)) (node (lf 3288719399) (lf 3424633) (lf 3288719399) (lf 3288719399)) (node (lf 1630279) (lf 1130500273828397082) (lf 1630279) (lf 1630279)) (node (lf 1728707) (lf 1130531062570352702) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 286739) (lf 66526963769429) (lf 1130525565414785092) (lf 286739)) (node (lf 32437539397651) (lf 2105595) (lf 32437539397651) (lf 32437539397651)) (node (lf 11879702699) (lf 3416479) (lf 11879702699) (lf 11879702699)) (node (lf 1468229558850871362) (lf 1130514567479771162) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 1188989885118226436) (lf 1153045214564941984) (lf 130854232850440) (lf 1188989885118226436)) (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 2523172) (lf 123159530176596) (lf 2523172) (lf 2523172)) (node (lf 114912455614601) (lf 1130507971080994852) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 13825851536) (lf 131407277777095) (lf 13825851536) (lf 13825851536)) (node (lf 12013887651) (lf 3277089) (lf 12013887651) (lf 12013887651)) (node (lf 12886466746) (lf 1130488177992351752) (lf 12886466746) (lf 12886466746)) (node (lf 5436465227) (lf 1130507971483648042) (lf 5436465227) (lf 5436465227))) (node (node (lf 11879587985) (lf 2056439) (lf 11879587985) (lf 11879587985)) (node (lf 102266259726498) (lf 3227975) (lf 102266259726498) (lf 102266259726498)) (node (lf 4765294659) (lf 1130500272888872972) (lf 4765294659) (lf 4765294659)) (node (lf 8781650092566125297862) (lf 138001461477438) (lf 8781650092566125297862) (lf 8781650092566125297862)))) (node (node (node (lf 1335429) (lf 1843421) (lf 1130525565549002822) (lf 1335429)) (node (lf 10404369013426501148690) (lf 140754267373756) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 44535120453701) (lf 1130531060154433562) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1155085) (lf 1859779) (lf 1155085) (lf 1155085)) (node (lf 6375858207) (lf 3195149) (lf 6375858207) (lf 6375858207)) (node (lf 16644571321) (lf 8043645209526441345082) (lf 16644571321) (lf 16644571321)) (node (lf 1486237360290619458) (lf 1130496976098770982) (lf 1486237360290619458) (lf 1486237360290619458))) (node (node (lf 2214731785) (lf 9076843046387410583718) (lf 2214731785) (lf 2214731785)) (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 35738356162593) (lf 1130496974085505032) (lf 35738356162593) (lf 35738356162593)) (node (lf 6375989323) (lf 1130517867088445482) (lf 6375989323) (lf 6375989323))) (node (node (lf 1220629) (lf 2056419) (lf 1220629) (lf 1220629)) (node (lf 11879620749) (lf 3178833) (lf 11879620749) (lf 11879620749)) (node (lf 13624713411) (lf 1130525561656688652) (lf 13624713411) (lf 13624713411)) (node (lf 15101206735) (lf 16846274744) (lf 15101206735) (lf 15101206735)))) (node (node (node (lf 872488965) (lf 1826911) (lf 138002265997386) (lf 872488965)) (node (lf 1286173) (lf 17248821441) (lf 1286173) (lf 1286173)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 48933166964745) (lf 1130500274231050272) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 10537279629) (lf 15235326117) (lf 10537279629) (lf 10537279629)) (node (lf 12953329821) (lf 3211535) (lf 12953329821) (lf 12953329821)) (node (lf 1548475) (lf 8043681238323460374586) (lf 1548475) (lf 1548475)) (node (lf 14027415693) (lf 1130511269750145062) (lf 14027415693) (lf 14027415693))) (node (node (lf 5436088337) (lf 15638257865) (lf 5436088337) (lf 5436088337)) (node (lf 15436406946) (lf 3178801) (lf 15436406946) (lf 15436406946)) (node (lf 106115288670369) (lf 1130512367248523272) (lf 106115288670369) (lf 106115288670369)) (node (lf 14966989007) (lf 138004682588202) (lf 14966989007) (lf 14966989007))) (node (node (lf 1515669) (lf 2040055) (lf 1515669) (lf 1515669)) (node (lf 103365905514636) (lf 3252619) (lf 103365905514636) (lf 103365905514636)) (node (lf 1646789) (lf 1130491477735243802) (lf 1646789) (lf 1646789)) (node (lf 1008921229322158224) (lf 1130517868430622782) (lf 1008921229322158224) (lf 1008921229322158224)))) (node (node (node (lf 9463472261) (lf 123160269373646) (lf 138004682899536) (lf 9463472261)) (node (lf 8117414157133615939732) (lf 3195139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1369129474381430800) (lf 1523770) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48933703852041) (lf 1130514567882424352) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 1216014783430770704) (lf 15168209060) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 2886000675) (lf 3326223) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 120960239353996) (lf 1130525563401519142) (lf 120960239353996) (lf 120960239353996))) (node (node (lf 11879456909) (lf 16040902830) (lf 11879456909) (lf 11879456909)) (node (lf 1342104577880973346) (lf 3350935) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 9445602264933595480224) (lf 1130531058946473992) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040714443) (lf 1130514568956166192) (lf 16040714443) (lf 16040714443))) (node (node (lf 12416458901) (lf 141303956300009) (lf 12416458901) (lf 12416458901)) (node (lf 4228259887) (lf 3449251) (lf 4228259887) (lf 4228259887)) (node (lf 56630151028807) (lf 138001058578458) (lf 56630151028807) (lf 56630151028807)) (node (lf 120960574963908) (lf 138004682752062) (lf 120960574963908) (lf 120960574963908))))))
set_option maxRecDepth 524288 in
private def p12086 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x824056841500a6072c01f82b905ee0b9c165808d04c6090c14f840b0496063c1dd429f839606540c2408d8412105402980ad039600fc15c82f705ce0adc18282d103c6102c0ca808d01bd03760048180811b02ec00580bf0306119c1dd4089841202b404484a3011710b424982a681130a1420a83cd039609c407383a901761282019c08d011600cc044844907f50226142813107a609c408984a301ce0efc20c80bb018604141d580190112113420e408980a6071c152803f04860adc131830503c60a7c221840e8067120c0198485023212a2019c48304120234044808b0506074424a84ab03d20764227847b07ea012c00b81b302ca00cc15882af05ee0c1415082b7001a037401f44ab8412120c1448283094a077c0d9816502de070c01784a901f204640f5847a8953082425284a783be0982252c44907e9125624a84a308920f1a24ac3cd07ea04440bf44838412022c1428131092a120c138811301ce02ec251840b09420754130406180c203da251c2850226039c009828303be06ca250c40b082a0eec0f1805303960414131849f84860a9224ac1310112022c0e882a7092607a403481d90936123c0258017008e00cc07c809e89270744104828905060ea40ef81b3002605940b781c3092a01740f5804702260f3a1d4c285079a1054138811300a60ea2153c1d1092607a40ec849b072a123c0278017054e127607c82608937076424cc11304c1124e0e8820905120a0c142849303be06cc009816502de070c017849503d6123c24bc11301cd07ae029819503d5125614280f901fe011c073805f0785124e142839f079a1054027827102260ea607381950776030c08283a9023f00fc00c811e89230dc40db841e88f70fec1fb8369041211ea247c3d306ca0f3c10481b707991236098808e8917001401344898846082421c448789020ffa21cc2830871121614183f307f605c410483f4890710b410483d28903040c1eb447f80360644013431381360c4a070c1030262002c07041998332053223ec413039a106a23dc1b707e911e623480ff078d11de05f82a482c70a0c0e781d102c511d6098833888e70a0c0e781d107ea05c41f94471878204141ff416982d21062152c2a501a111be1418285028a0cba0cec19d07f1009600c802488db090c131446b87ae03a41d64469820603ec1ed424b8496098a233c24301a911960e7803e85ab0bcc16a4463872204c41eb4461821a098204fc09f007d0b7e1e1813107b500c60258031004e0ace15582b084e30a14062410f85be0aca062c0c5021e039a102c26704e2081222fc03f023f047c013445d821a113222dc10908691166115821e85fb0bfc17e42bd857a00fa18fc285063e0514225845785020e0222ac0e105a60bdc1658453831e1146121825c889f0464226c1d904c1112e22480808347068c1a34449823205fa223c1e504c111160ec8046888705ac006443f8232098221bc1c504c10b6600f82d8885b0a0c1e6817107950b1616282ab85ee0aaa1bac28306b205c41ab42e3877605c41dc42d7850605c41b581b708190b3e02a805106910afe206820308390a9e053809b007e00cc04fc2b506060ab203ac28b051201e403a809e85470bac01f82a7057d0a7615182b9007d053601f82b505720a7415182a905ce0534014418f817e03420b4c171081d058e1c28171070d054e010842c829b00140c1414780b201441ad411f887e0aa208ac11502fd020614582850102021c08a82e301e20314073411d8486061a043c08105160a140438443074a05540788111029502ce085814a810f021c1f28099821605fa043c08107820a2c08e80f1022202640438055074a054c1f74099822210dc0e28046810f03f41428441029a051a040c285010204540a5408187de020422283a48103063c07783e501020d8402880ed07ae0f0405f80b3012e024c1c880fb050a110c0a3814d023e10f416b841f053a06ec0db829b059e102420d80df003605a4043800c810302cc04b809307220fbc0418081074a02641ba409d813a024a059c0b3088e0e92059c0b306c202c403e81628167063c07683d702fe04541e080bf01de0f9407d8285028e053405942e382160a142248148831f063c0858285029211240c7c28b050a03cc07b8111031d0b0e07b818f8186039a0b3c28302e206e40db84130812107c0e48167031e07ac21181dd043e088417141eb839202b401f82b905460b9c0c04155850a042c0aa814881270a14141809282c70a2c1438285028e052c085816282a70a140a9814882ff0a140a540b380aa110c05982c3058a0a7415182b505920aac01f80d100560094121817f03d6006c209841f02da1022224c15107dd0a96166803f054a0af2223c3ef088b0a140a9814688870a1414180a7012a0e42220c11f007e0b5c21fc303056910f61418059023e0b5c14e82b5007e071c0e4843888770a0c0e881cf0873104c0b8841a886f0a14020814a886b0304069430784de0084011823e85b3016c0164281850a0a0c04a4037806e070a13bc30705b1076e14a8277025a0a020b8c1db02e206ca219c139051d10c60f28046885f083c0e1442d835600b2215c06300590c2e0d4802c82af055c09242e3830207b4171830305dd068e1ac820906b905b60ea81a302da062a112c22503ae087a184c30b0611) (ReplayFast.packedGroup 6 0x1b41fa43f9858a00bc2008197087e0fe2200c2e9058a1004202c03f056a0ae418182f705520b9c201c48b0301100601780190506029c130811905e70fdc112839a85d30b1401782e9076e0a9a174c2c5005e0a9c07cc1950392098407c811902260f1c1da80bf059a06040b2816b05ae0fd2166c2e905e60b3422880d087d70a14053814b07350e76162802f06e711841534313850608940aa83f685af0a0c0d942c5805e0064159c1e5054d0a6e01f82b905ee0b9c0ca811b82d60602017c019005e013c02980510336046c14d42ab8212011a14dc28308c2107c11283a483370a0c1cb822507c1059e1eb80eb06e1046e017805305a60062017c0190566040c09882c5035a077408d802f076e10e2017c283003207740d9816f02e2100406d828b0772059c230819b05ae00bc079419b817e006c0cd82aa82cf06b421c411b8236006416281dd056604c408181c902ce0edc006c28303ba06cc0b7816501b60a2c230800d00db06dc079400d877a100c05f801b032200a4154830305360034036837300ee0faa0b3c283003207740d9816f043e02141458289050a10240b38491083e064411281f1074a0284189405f850606cc0b78109055e011c02f842e86cb065c0c88404858b006408d802b058a119a125c11704950b1600c82b3023600ac09881c7038a0b14230840e858b080c09f828b05060a1c142840d07ba08941ce815f029e0cca015c283038a087c11080ab02fa07340e4847d06ca1054112844d073e04341ef814f00560b1405a411b8236006420b840f076e110a22fc10904c1110e00c84170566040c055845f017e0234207441783c207942094365832e105a08dc36502350f4620d83bb83ca0eda1b2c2b3020602ac01f82b905ee0b9c15b830505a2038422181170775046e1e882b3020602ac01f82b905ee0b9c15b830505a2036c09f801901c211ac1698365023611440c344438566040c055803f05720bdc17382b7060a0b4400c80e108d60d921e8c2b3020602ac01f82b905ee0b9c15b830505a20064070846b06ca04341dd436585a606040c381970486098c21042d383ae079420f42b3815600641418443035a07740d9816f05a60c5c2518439050605c40e4840909220ac400d82b300690c5e14181dd036605bc10f81ad027e02141458289050e10b41e481c903220f5c1e781b7094e08940f88365014204341ca815f01360f0c0a7831685a70a0c0ee81b302de05c409f83d104e2128c23882d287a30a0c0ee81b302ca06b421683d105ce0bdc15c803f01f2129c240447784e205ac1e8c181032e0f42235c1950301119e101840a88bf080c1dc445585120a0c14381e1043e011c03580670455110e00c81ed0836110c101847c88870f5c138813f08e202ac01f82b905ee0b9c203840f8406104a203c16b077706040cb8420804b0ad418182a9004a11aa0f6c1e503da0ede08b826083db00cc1d581ed04060eb420583cb038e126c20643ad839a07241e6849b08290eae07f8105076107b60f280ab007e0ae417b82e7059607b410183cb05de0ea6089846c85df0a141dc83cb0226039c05d80d083db0794045816b030e0604121819704c6044c1e8408b879a126c1d4403383ca118200cc03308460064019808b054e02b41d5843b020600fc15a830305de0ab41418171082607b415084908757012c029849086df00fc1b3c2b7060a0b4406f42af83a601ac02341ed832a08640f6401980660064153c08107fd00660458019008a03e4157810706ce014402982a7036e0f821b3c0330506022c0b881b302de10ec05682d3807e0ad418182a90563104c23f8408855f00cc1eb4019811600cc157801904e20f5a157c04900a2012c029848f008e074c1f080eb06d90066019813f08e2022c21d80ad007e0ad418182ad00310a8600b803480330a141eb80e701860eb40b38019006a0dc2045c2090066106a044c043024900ce14180330112022c0b881df094606cc20783d302de101c00d8191054210740db836f0096129c07c8117077e02fc155c0df00520aac16942a180a6072413080f902320fec055845e81170224019808b03b20a8407c811702260efc1e980bf08a90a86226808b8112106420e8053038e022c02280f9022e046408983bf07f60f4c05f80ab0119022e0458260853b071c0b5821b832a060a045c08908321074045817f07f5022e04481e3081e06540b581c700a602ac04583d3020607ae01f82b905ee0b9c0c1814d8486097a045c28504e2039c1df80c3020a047c1d54089811607a40448113022e043407c8045041202b414181eb02e206dc0da81b302ca086c153825d04860a740a683b8853b074414e82a0854f0144025836685430b9c16581830322063c1db421b841202b4247842d0792012c00b81d1054d07ae0898117021a03e402283cd07be0eec028814d817e0974121821b0549022e044811901f201141048283011612141fa83f7036605940f5408b8112045c08680f9008a0824056828301160a840b881b302ca05bc228814c854f064422f414d815a0a9c1f0840d080601440e8819102990a9e0568053039607ac23b83b8854310541dd805303960a7e05f808d88a20a92045c08902260824056808a81130984044820903be1292044c44d01110186145828501ce011c0618060811300cc0448103094e)) (q (ReplayFast.packedGroup 6 0x6ba059c1430881017e21c81cb07ad00261428009004f04640a54009800200641418285001209c41db81e304350026000800901560e740ab40098002009c02f8009076a1264043c0fd053e0f1a004c001004e03fc01f82b7060a0bb4160805f00320a0c12e80870262023c0048007093e06bc17140878002017c12e824304c2044c01f82b905ee0b2c1778003048e06841ea405f808a07940f1815707720fcc082803f05720bdc165814d0772063c1774027804a0f6c1ee80ab03c6126412583c307620eac14f4001804e020401382b3004e017c138800080bf009c02f8471010e0acc01f408785720bdc173810e804f017c21f805f076e009c05580f8804f0654012802708d21012013c025004e021c1d580fd0769021e02f8195007e000c251811308da02ca001c3af08a2000a013c02507b60f0c251802680bf017c159808704e2017c08a8001890e000202fc045050a07940a48045050a052c0ef802500be11a401f82b905ee0b9c0ca819b02360fd202fc1df010e09c40ca805e810f047c159811f010e054406d8001832a00fc15b830505820ad418182a9003202140148001054e118c0474087810e11c20a8c28b004a0114142811f07ae039c06180f7007e0ad415c830305ee0aa41738151080e106a0a8c17d03720ac208fc045050a079408f81498296055a08fc11f008a05fa08fc1df008a065401282850292054407380c3004e0ed41ed83a701fa047a013c195004a0eac013414983be01140128469029200fa0a8c1df00bf00941e183c701fe009e0cd803e804b009c0848025038a017c130843b08461154209405f82a20714084817d039a074402f82af08c211f202fc283083a105402f821e82a3071414181c9038e05a421c821f0496017c2054025804e04240a8802501560fac0aa831302ad07760ee818583b2078c2064025804e0424142814b0049059601f8165056d0096013810902a20094130804700d6107a012c151004e09c400c8185090e0094153418585060a140ec83f7030e0f3a0a8c027021205440c280ab05420faa0c2c185004e04240bf418582a2009c0c281e1076e103c211418582a2009c138819503c20614243803f054e0ae417b82e7056e0c14160802700320a0c211821f00be0604156800909190786013827103c2121c01f82a702a2009c08482170543019c0234217842e0a820f0c151030b117c0134151804e0424142814b030a0544055815703c20fca0a8c151054e009c1388151090e00fc162818582a20614159c0ab054d0616013827102a2121c0c242ad85720bdc173827108ee0f320c2c195004e00fc15c82f705ce042406c824303090546013827100320a0c14281e503c6055c0a8821b87e6061c1e54157815602b41fd415182ae00fc0a8821b02060f9a10dc02704e205441e240b183d20a2414380b1044608a410d415782a2077c0ca819b07cd05460ef81e50086009c0848271055a054401f81570736040c1ca42ad83d2009c138801905120a1c058822902a200fc10d822307f6040c1e9421b85060d0a0a8c027021205260a680b385720bdc17382b7060a0b0414e821b005e0fd2013c2850166009a06ec10b050a05240a881550731009e06e8373004e03741fb81d9054d037601380dd038a0ab4230840f0506071410f8019010a0a140be847d083e0abc0da81f1020e0d942318336855b0ab421d8422855b071423040dd8156037423084710049072e07081ae81bb037423881ca83bb104c0ea841e839702ac012c03f00320a0c1428025030f04c419e40dd808a02ac01381df03b2078c20a83bd081a05ac082803f05720bdc173814d030d009e06e802705660dca0b2c30505d9037606e81c50392071c230843881bb009c06e846108e2080c23080ab007e0ae417b82e70826043e0ca816481bb009c0f2847101ba065420b40dd815600fc15b830505da0ad418182a903ca07840ee801901ba102c24581ae81bb02ac01f82b905ee0b9c15b830505820064087813101ba023a087c0ab004a00fa013c10f055a05a4013837282d30a0c0e581c702d1009e156846108e202ac01f8027033f067c2104027856e0c1416082b506060aa40558019004a04c40478001004d000e01f82b506060aa4014800305490ab608782ad07e6078c15342ad821e006415681c5015611c401f82c5856e0c14168802501c20adc18282ed038a00640d78438855b02ac0e281df03c6102c1dc8105007e0ad415b8303060a0ab416882ed035e001407083cb01d600d41b5410f83920654087846108e20b941fd80ad05890b96087846108e206540e480ab058b00fc15c82f705ce0592150c1e9050e0a24114801905060a1421183a5004a088c23a4165830205940b582d70835043e08782a7008a072400c81df07ea05ac150814d05390a86172830505da06ba087c1c90156043c238803f05720bdc17382b506060aa40ca81c90805043e0ef80ab032a07240cd803f0206041404583af02d603ac0c0836305d6043c150419b856e0ae418282f705820b9c0c0802f81560064004816b011e04c40454019803200bc1628049009e014402982f30336042c0aa83a107f3075c02342e9887e0a9a162c02f054e0b1421f82e9003200bc1cec20307e50ba601782e9054d0bce14182f285d30b141ce82e9093a0fe40e6802f0516098408c811307ee) (ReplayFast.packedGroup 6 0x71c01f805900ae0e5a014c287051208a414183c3072a0f4c1e7801d829e08241118340801f0eac0558001069a0d6c1a7835100b2071c09880bf06dd002e0f28458801308240304003800600041a3807d06fd000e00182a7000601440048285020e039c005800f00c6011c0c4802c801702ac001847d0012041c07580e9040a0074005802780fa0fba00ec06b07f1000e0048003020e0982005c001069a0d6c1a58345020a0074026809f00690026004800b05660e42005c027070200cc00540278066055a004c04f00a201e4004804f0722009c0298051054e0e44098820302fa0a0c14283a5091201840d3807500520c5404d837080c3108c14482870109014e028807900a20a9c20d813100c60a24141828700c2087c115805304ce09bc12882850782104c2128245067d0186133826f04a2018c14482870826108c104806100a602161148085083d009e027802700db01e40284027809e0024028806d03ae009c153841f026207141e083a5017e015c1b7406d80da05f40ea841b050e0a24114842304120774153808585060a14098833904460e92036c04303ce07a4029841b0846099c137825104120774153806185060a14098833b07820914212405383560c1c016405180020d82027c00308c1012e000834900ae0d6a004c00907ad00a600f842a80130434000834f00c60022013c027020604041da4027809e0f1a012c20907d90036104800584460872000c28100020a14013800c800300040028456803307140e6824b07e5001601280050032006e0ef83b6800b001401282810756003414181710002077c25182d702de0a041c1837d070a0de41bd801b0322014401482a906060b242294025803200941db804b004a001414083ab00020e141bc8203000212641bd80bf06fa0144005838d02c60232025c281004a00041c383b702d60734002800106fa03fc1bc826102260dec05f838b032e0b340c0404988d211e41e14025800a0a0400081e50016076402481e3038a0df41c38389070a03fc14d4005800a0066140800d80020e42002c00105060a14002809507010016086826108ba0004006800505020e22006c1e30049001600081df001a0a0400c82710002079400581c508ba0124086837b0206001200cc1df00320a0c14280950095013e08283ae809700040f2800b038a1174024810d06f2041400240498002013c025805307420db404e8388804b00041418285012a0e1200cc001001b0a0c1428095070d002e0578281071900160a682a305390006000804900a2014c002800b07c2020408c844480170014000804f01b9001600282a7050a0a0c00c81870002014400283e50002012c0b380058002014c028801905060a1400581d908c200140c383da80170004029805100920f840868009808e000e0f281e30409000600080810002000c0e2843e8003000c012801905160a0c14382850012000421d83e5001600340988423044a057c1d2802b829e0cba006c3ff0003000c0008117086d00060018001001a11cc1ce83fa801b0024098828500320a0c18d400180c2002400181c500020064042828b05120a0c0e681d1001a0fec1fa821f05e608940db81b503e202841b4836501360c62006c00303a20734000802500da0034015406d81b60a2c036841880c300240018001050601842068171082a073c15f4061800607141db8001039a074420a800d083900be0a1846e8013000c0128019001210ec1f2802f0015017e0a7846e805f0a2c1418287054e108c112815f074a053c190400b8002107a004c003000e0f1c004842d035a073c0f683d2801307441d6831707a5001e0e28498800b0f841e1811300c1000e00180810892000e00382a7001600040048005004a000c138847900bd002e001827107ae001e0008009000a0094001827108f200fc15b830505a20b0408b800b000e0fdc0ec82630496090c12483f303320ff2005c11704e20f3c0ec82630496090c12483cb03320f52001c08b000200240018471007e0ad418182a900320a0c01783f707e60ed40b883f5001605b41f8801b033a00a2005c03f056e0c14176800a81170004001800908e20064000841f02fa00fc15b830505da0ad418182a9056206d420d816b035d00be0008003001211c4059800480070004004802500060614017846900be0a7c1da405f807e0adc18282d10582001e00c8006805f00040048003030a00bc24c83c6805f00040048003030a001407f8499085a0ebc01f82b7060a0bb4000818500320974005c49f001606ba004c0ab014e0bcc0ab4003800600240128469003200fc15b830505820b4401783b5000f04c4047800701bd00be15c82f7059607642294009800200641418285030e0fda001c0190012076424d849d078e02ac01f8003056e064418283c905820bb40da802f035e022a004c00500020ef41fb8105015602ca002c02507ca001409f8001004a0f840ec82e8800b00941f28001004a0f840ec801905060a1424c82df0679000600081c50392071c0b48439087e080c0e481c7087205a400c8283050a0fcc20584a3030e0c5a000c009010200240028271090e006400082a7015600fc15b830505da0b4402f40058012000420980050406055a002c00908e200fc15a83030552000421c8005033e00a2002c03f056e0c141768019000a))) (q (q (ReplayFast.packedGroup 6 0x2c618480ae80bf084c0bc80b100bd021604281268127024c00c40db807a036a07cc1230242011a074c231019a08f2070c28f01bf0a0405040dd8286051419a40a3812a028a043c03d010d0136026830c81a3084406840db842a070206bc1df008d02ee0fa81ef008d029613c8275046602ea03dc0bf00bb03ec03d403b80760292008c215002200ec0bd80d7038101560bc8054806f085401b4049848208f40bd805c8087081c038804880270104021801281b305bc00a40d78366074c0e140658272019206ac177013d0346149828e8193077c089801381ce004c0d9408b82ee022a034c06903ed030e0bd80cf047d00c60838124802f005c018409f842a027a05ec0c101ad02ee11a8014813b091c04e40b584f20932059c25d008a097a052c215014901ee06f82d500f502c61398200815f050c14840a9815209ea003c00700550156109805481530bec13b8128813f00f40e1406d827a01b204ec1e30315026e0fe817304e9026614b8432811f020408c825e811708b4045408d827a00f4079408b84ae08ea043c215037d01260948049060209f2042c049060209ea03ec0c7019209d203dc0fb057901e610481ae80eb0444023406d842a00f40524065852a0a3a030c1430255017e0bc823e80bb08c400a405b846208bc00a405780c6008c185405583f207fa029c06b0249013e08c8430809b0bfc16e404985c20b6a01fc2850269001e0d68006800300041ba403580ca054a019c00106b900be000835a805700041ac402980020d5a013c00106a10096000834e803f00041a6401d80020d2200cc001068d003e0008354801b00041af400982c20a340ac40078132000a002c00106a5000e1408003000a0e1c1c8801d070a07340b58009000e09c41c08377015200741c2837b02060df402a803f05720bdc1738117001a030408e80d4801b09c414580f0801300141c3800304e20e4400e838502d6073408b838106f6040c000834708ba003c1c4838f032600241bb808306fd0026054805703d5001600683e7001a0014004400d801201e4006813100060a0c1428051063600041dd81a2801f0424124825e801b000c004800104e20d3c04183c48013000c004800f07ea0a9c08b844d00320e6c05383db00aa09c4024803f05760bd417883f7076e079400683fa801f0a1c145800902be000c138800f07be0e7c1e6814f02620f4401a400f80060024143828b02be003c0138003022e1134001811700120a1c145815f001e02ac1388049076e010c0f2802b0052018400f8033056e0ae418282f705a20b9c070825f003a090c1248025031a00b2012c025030610341328410801f09c400783bb00a10026001800900a2018c084828b050e049403e815c801300240018109088d00960e681c70819002600483f507f6082415383fb0736117405883f68013000c004802508350026001802f00a209c4145845b001203d4031810904de099c00f802d0356069c12680d88013108c00483d6805f000c012c205003b078c125400786fe0004041834680070c7c003800307ce0016000808306a9000e003800307ea0a9c1ed839b076a00041aa8005004a013400e81cd07390076000835500ca00bc1d380bd03ca015405380fd054a0ea41e38055014e03f400e803e809b0794027402f804200b200ec2b905ee0b2c0f2801c804b07941448283050e1162002c39b014e0fec0e78005093607641ed8055010d007607e8452800b0e6c05383db00aa03f41fd81cf007e0aec17a82f1041200141fb4007800e01b4003841b0006001c03a801d004a0e64000807d069100961d58055029e02ac1418025043e00bc16382f5057600fc0e6840e805f088405a4025887a0b4a00ec003000e0074143828b02be00bc1d1401d850e0a2c0af84230412017a005c28b050a0b0a003c001003a001c03d8358800f0a2c001800b02260a1407380c301ee007402e83ab0156001c02381d903ca014c02d8083004a013202dc147016500760058003075602ac00e83df073e053c02a800708810076001800b0516044c14280e7018603dc05d83ab01560004003801d03ca011c02d808506a10076143828b02be0eac055828905060184042805b008e0764114808b077a0e4c00e83be811702ac1d5803305720bdc165814d01a102160008349059e053c220406180020a241418287050a0d441cb83e300b6082402381d904520f84111834102820ce2005c0030002002c1ac806100f7020c1f44061879a04c4000835907be0a2c1448283050e057c1cf814f0056016c00f803503ca087c115802d009f09bc13381a70356018201ac283050a0cbc14482870832086411383308017000c005803500f6013c14182250412020c1f6407b850608940018001034601ec026405380020d4402983e2806b0a1c145800302be00d40988143050a0cca03ac00106a201f41ec4035850e0a2c0af828507860e540a78145066500be104802e80570a2c079400f80020a0c142834f06a20d240d181310055002e001800f006a002c04183b2801700d41d7813100060ec4145828905060a1c142815f0726053c197820900160efa01ac003001e01e401a4061849e0972029c209009f020c026c28b050e056c017403580060eac145828905060a1c0af800b015600a409880bf06ce00ce01983e10742107402a84648067) (ReplayFast.packedGroup 5 0x5c00c8012802f0a2c00280ef00720024008815f051208e40de81ad002a006400b802680330a1416c808b04b202c405980dd054d005e0498025001e00bc0258001003e04c40e4807a802b006c010805080230a2411c81bd00220202009c0190039004608c80d6801306dc01a8003089e0142002c13d007a00140538009007a025c0088067011a033c066808901b2034c22e8035002603fc0c68259025e005a009c009050e00440468067008a033c06680d900d6004c02d808902ea036c01e80e708ba05c412880d301aa02d412d401180260a1c002813d014200f4008808902ea039c06d809b02660252008c005027a0284018801100b608fc0ba801501ca0252018c0bd020e04f400280a100260a1c0048091010e018a009c28704d609b413480c30026012411f827f02ee029412d4013800a04f4050803d0112039c04a808901a609fc01e80e70026002405d8298802709a4061826d000a04f40508009007a019c04680cd011203640738053007e0252002c005013e05d401b40058012004c05c8009007a085409e80d302ea08bc07380db047e074c01a800500e600c414c4017884e005c2144005850a028c03f80048063002412c8069020600c201bc009002702240184009816e00ec09e80e10472027c06d81d3042a00240968065052a03e40844009807a00ec04480e7019e0334070823901b6027c0e98013006e03e4036808d00ea01dc004401381b604f4050809f03a6096c07c808d050201f40098133018100ee0708215007a04f403380b7014200ec02d823f02ee05d406f801500ca0394063825b01f6025205dc0e301ca004405d80d88113033c0668014808b0114044403f821600fa070c0d301d200540678048814f08540704073842a0a3a01dc13b016e00ea01bc1f3006d00ee039803a810f014c10580868033029c14080188183030400a41098896056a06ac1f101a902c6191810104f602c417c410585b2015c07b41038472027a018c0bd0062019a06cc09f01b2021a024c0d30091037e14480de81a708bc06940fb850603ea080c10104a60caa080c08b04aa0c9207dc1fb0149034e0ba823a81a3112c00140c183fa0292050c03d042a0282033c13d007a03d2018c067006101ae03582aa817b04f401e80f6816b04f406840218042030405a80d2807f04dc01f40b5816a040407d80bc8203095c05e40fb845a08ea05ac1a901f602f40d28237016903fe029804501fd034e069802c81ff01ac0fb40df8516037a07dc1170869039e10681b102ea070203cc1cf00f1011e08c804681a70104069407d80fa02640fb407d841e07da031c07d01cd008e03180230059)) (q (ReplayFast.packedGroup 3 0x3ca001c28301a206cc0ef805080030a2414280010006033411c80ed092e00240e14003850a0004002828b050609bc11f817702ea0414049800301ee001c064805080070a14062801f037200e40dd80eb000600ac0178027038e016407e8051013a013c014803302d601e40568164800309bc145800101ea08fc07881b900ae001a000c28b051208e400080f303861174004c03500a1000600081b70006113c0404001801200e400280ef051208e414581bd002a000416c80830116023c0ad8018800306b40498025004e00bc0008147003e01440e480bf03be011c007813101560172004c03901de0a2c004801102be) (q (ReplayFast.packedGroup 2 0xa140074011800a0c42006c0710019003e1078098801b040405440038202000a005c0af009a0182001c085000602a2000c20f00020262004c2fd020209ea003c1450521000e065806f00bd0006143826f01860004069823d047605dc00180ef03760b64013802f04ca0032001c28b000600b401180410016) (ReplayFast.packedGroup 1 0x2c19181db065a000402a8328800300040218010800302c40008003063a0024186800680070014058800f061e000c0068326801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12086 : (runProg 5 (evenMask 217) (s12086,get4 s12086 0) p12086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h84 h90 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4173 u20 20) u53 53) u84 84) u117 117)
  have u5 := (R (R (R (R Z4175 u20 20) u53 53) u84 84) u117 117)
  have u69 := (R (R (R (R Z4176 u20 20) u53 53) u84 84) u117 117)
  have u86 := (R (R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84) u117 117)
  have u26 := (R (R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90) u117 117)
  have u27 := (R (R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91) u117 117)
  have u102 := (R (R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84) u117 117)
  have u114 := (R (R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have good : Claims4 f s12086 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2187 u122 122),Z6604,(R u1 Z5 1)⟩,⟨(R u76 Z586 76),(R (R Z3120 u108 108) u122 122),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u7 Z1141 7),Z3864,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6260,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩⟩,⟨⟨(R u65 Z64 65),Z2454,(R (R Z6700 u55 55) u108 108),(R u65 Z64 65)⟩,⟨Z702,Z3321,Z702,Z702⟩,⟨(R u86 Z1210 86),(R (R Z5119 u20 20) u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1837,Z6332,Z1837,Z1837⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u114 Z2612 114) u118 118) u122 122),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z840 65),Z3443,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u63 Z1557 63),Z5625,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6448 u55 55),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z2875 u117 117) u120 120) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1049 u5 5) u53 53),Z3620,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1657,(R Z6028 u55 55),Z1657,Z1657⟩,⟨(R u71 Z2021 71),Z6516,(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2310,(R Z6628 u55 55),(R u1 Z16 1)⟩,⟨Z609,(R u126 Z3198 126),Z609,Z609⟩,⟨(R u71 Z1161 71),Z3880,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z1796 107),Z6276,(R u107 Z1796 107),(R u107 Z1796 107)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z2504,(R (R Z7000 u28 28) u55 55),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z713 7),Z3351,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5153 u20 20) u53 53) u84 84) u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1860,Z6380,Z1860,Z1860⟩⟩,⟨⟨Z334,Z2646,Z334,Z334⟩,⟨(R u65 Z856 65),Z3498,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5972,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u7 Z1984 7),Z6464,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z2955 121),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u86 Z1103 86),Z3649,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u1 Z1666 1),Z6068,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2030,(R Z6548 u28 28),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z2390 126),Z6648,(R u65 Z23 65)⟩,⟨Z635,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z635,Z635⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4917 u20 20) u53 53) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1822,(R Z6292 u55 55),Z1822,Z1822⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R u121 (R u114 Z2542 114) 121),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,⟨Z758,Z3375,Z758,Z758⟩,⟨Z1461,Z5514,Z1461,Z1461⟩,⟨(R u102 Z1902 102),Z6408,(R u102 Z1902 102),(R u102 Z1902 102)⟩⟩,⟨⟨(R u7 Z340 7),Z2665,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z3519,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1637,Z5988,Z1637,Z1637⟩,⟨(R u7 Z1995 7),(R Z6480 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨(R u26 Z459 26),(R u121 Z2959 121),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R u86 Z1124 86) u118 118),Z3754,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u65 Z1698 65),(R Z6100 u55 55),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u102 Z2067 102),Z6572,(R u102 Z2067 102),(R u102 Z2067 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z2404 63),Z6664,(R u1 Z38 1)⟩,⟨Z653,(R (R Z3315 u120 120) u127 127),Z653,Z653⟩,⟨(R u71 Z1175 71),Z4994,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1828,(R Z6312 u28 28),Z1828,Z1828⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R u114 Z2602 114),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u76 Z797 76),Z3385,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5559,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u102 Z1957 102),Z6424,(R u102 Z1957 102),(R u102 Z1957 102)⟩⟩,⟨⟨(R u7 Z344 7),(R u114 Z2706 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z3564,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1653,Z6008,Z1653,Z1653⟩,⟨(R u71 Z2013 71),(R Z6496 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R u121 (R u107 Z3058 107) 121),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1129,Z3858,Z1129,Z1129⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6244,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6588 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u107 (R u75 Z2233 75) 107),Z6612,(R u1 Z6 1)⟩,⟨(R u76 Z589 76),(R u126 (R u121 Z3156 121) 126),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u7 Z1143 7),Z3866,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1788 u3 3),Z6264,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u65 Z65 65),Z2463,(R Z6708 u55 55),(R u65 Z65 65)⟩,⟨Z703,Z3322,Z703,Z703⟩,⟨(R u86 Z1222 86),(R (R (R (R Z5123 u20 20) u53 53) u84 84) u117 117),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1845,Z6340,Z1845,Z1845⟩⟩,⟨⟨(R u71 Z322 71),Z2613,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z843 65),Z3469,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5819 u53 53) u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6452,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2877 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u86 Z1051 86),Z3642,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1658,Z6052,Z1658,Z1658⟩,⟨(R u71 Z2022 71),Z6524,(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2339,Z6632,(R u1 Z17 1)⟩,⟨Z615,(R u126 Z3199 126),Z615,Z615⟩,⟨(R u71 Z1163 71),Z3881,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1814 u67 67),(R Z6280 u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z2506 u108 108),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z719 7),Z3353,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R (R (R (R Z5183 u20 20) u53 53) u84 84) u117 117),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨Z1863,Z6392,Z1863,Z1863⟩⟩,⟨⟨(R u7 Z335 7),Z2658,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z864,Z3501,Z864,Z864⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z5976,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u7 Z1986 7),Z6468,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2956 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u86 Z1105 86),Z3651,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u1 Z1672 1),Z6076,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2036 56),(R Z6552 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 (R u102 Z2391 102) 126),(R Z6652 u55 55),(R u65 Z33 65)⟩,⟨(R (R Z649 u69 69) u79 79),(R u126 Z3302 126),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u71 Z1171 71),Z4967,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1824,Z6300,Z1824,Z1824⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u121 Z2547 121),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R Z779 u12 12),Z3380,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1490,(R (R Z5517 u53 53) u117 117),Z1490,Z1490⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6412 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z2671 56),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z3521,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1638,(R Z5992 u28 28),Z1638,Z1638⟩,⟨(R u71 Z2007 71),Z6484,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u76 Z477 76),(R u121 Z2961 121),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u86 Z1126 86) u118 118),Z3756,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u65 Z1704 65),Z6152,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u102 Z2069 102),Z6576,(R u102 Z2069 102),(R u102 Z2069 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z2415 63),(R Z6672 u55 55),(R u1 Z39 1)⟩,⟨Z654,Z3317,Z654,Z654⟩,⟨Z1177,(R (R Z5107 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1831,Z6316,Z1831,Z1831⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R u114 Z2607 114) u118 118) u122 122),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z811,Z3386,Z811,Z811⟩,⟨(R u126 Z1542 126),Z5561,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u102 Z1963 102),Z6428,(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2717 u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,Z3570,Z1023,Z1023⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R u71 Z2016 71),Z6500,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R u7 Z1132 7),Z3859,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z6248,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6592,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u107 Z2236 107) u108 108),(R Z6616 u108 108),(R u1 Z7 1)⟩,⟨Z599,(R u126 (R u121 Z3157 121) 126),Z599,Z599⟩,⟨(R u7 Z1146 7),Z3868,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6268,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z2489,(R Z6712 u55 55),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z704,Z3326,Z704,Z704⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1848,(R Z6348 u55 55),Z1848,Z1848⟩⟩,⟨⟨(R u71 Z332 71),Z2623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z849 65),Z3471,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5956,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z1977,(R Z6456 u28 28),Z1977,Z1977⟩⟩,⟨⟨(R u71 Z367 71),(R u56 Z2897 56),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u86 Z1054 86),Z3644,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨(R u71 Z2023 71),(R Z6532 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u126 (R u102 Z2382 102) 126),Z6636,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z618,(R u126 Z3203 126),Z618,Z618⟩,⟨(R u71 Z1165 71),Z3883,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1818,Z6284,Z1818,Z1818⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u121 (R u114 Z2535 114) 121),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z720 7),Z3372,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u76 Z1439 76),(R (R (R (R Z5188 u20 20) u53 53) u84 84) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z1871,(R Z6400 u55 55),Z1871,Z1871⟩⟩,⟨⟨(R u7 Z338 7),Z2660,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u114 (R u86 Z897 86) 114),Z3505,(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨(R u1 Z392 1),(R u121 Z2957 121),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 Z1108 86),Z3663,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u65 Z1689 65),Z6084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2052 u38 38),(R Z6560 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u126 (R u102 Z2394 102) 126),Z6656,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u126 Z3303 126),(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R u71 Z1172 71),Z4971,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1825,Z6304,Z1825,Z1825⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R u121 Z2548 121),(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨(R Z783 u12 12),Z3382,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1495,Z5519,Z1495,Z1495⟩,⟨(R u102 Z1951 102),Z6416,(R u102 Z1951 102),(R u102 Z1951 102)⟩⟩,⟨⟨(R u7 Z342 7),(R u56 Z2683 56),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z966 u67 67) u84 84),Z3524,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1640,Z5996,Z1640,Z1640⟩,⟨(R u71 Z2010 71),Z6488,(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R u121 Z2964 121) u122 122),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R (R u86 Z1127 86) u118 118),Z3823,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z6168 u55 55),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨(R u102 Z2071 102),Z6580,(R u102 Z2071 102),(R u102 Z2071 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2423 u43 43),Z6680,(R u1 Z41 1)⟩,⟨Z680,Z3318,Z680,Z680⟩,⟨Z1182,(R (R Z5108 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1833,Z6324,Z1833,Z1833⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R u114 Z2608 114) u118 118) u122 122),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u1 Z814 1),Z3388,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5562 u53 53) u117 117),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6432,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z2872 u117 117) u120 120) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1034,Z3575,Z1034,Z1034⟩,⟨Z1655,Z6020,Z1655,Z1655⟩,⟨(R u71 Z2018 71),Z6508,(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨(R u7 Z1135 7),Z3860,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6596,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2254,Z6620,(R u1 Z15 1)⟩,⟨Z605,(R u126 Z3195 126),Z605,Z605⟩,⟨(R u71 Z1158 71),Z3875,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6272,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R Z2503 u108 108),(R (R Z6847 u28 28) u55 55),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z707 7),Z3328,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5150 u20 20) u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1851,Z6368,Z1851,Z1851⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z2645,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u65 Z854 65),Z3472,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z5968,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u7 Z1981 7),Z6460,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z2954 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z3645,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u1 Z1663 1),Z6060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2024,(R Z6536 u28 28),Z2024,Z2024⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 (R u102 Z2388 102) 126),Z6644,(R u65 Z22 65)⟩,⟨(R Z625 u5 5),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u71 Z1167 71),(R (R Z4914 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1819,Z6288,Z1819,Z1819⟩⟩,⟨⟨Z247,(R u121 (R u114 Z2541 114) 121),Z247,Z247⟩,⟨(R u7 Z725 7),Z3373,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5513,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6404,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩⟩,⟨⟨(R u7 Z339 7),Z2663,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u114 (R u86 Z909 86) 114),Z3517,(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨Z1614,Z5984,Z1614,Z1614⟩,⟨(R u7 Z1992 7),Z6476,(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨Z440,(R u121 Z2958 121),Z440,Z440⟩,⟨(R u86 Z1114 86),Z3689,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u65 Z1692 65),Z6092,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u102 Z2058 102),(R (R Z6568 u28 28) u55 55),(R u102 Z2058 102),(R u102 Z2058 102)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2401,(R Z6660 u108 108),(R u1 Z36 1)⟩,⟨Z652,(R u126 Z3306 126),Z652,Z652⟩,⟨(R u71 Z1174 71),Z4979,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1827,Z6308,Z1827,Z1827⟩⟩,⟨⟨(R u102 Z288 102),(R u114 Z2596 114),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u76 Z796 76),Z3384,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5524,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u102 Z1954 102),Z6420,(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩,⟨⟨(R u7 Z343 7),(R u114 Z2695 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z3545,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1649,Z6004,Z1649,Z1649⟩,⟨(R u71 Z2012 71),(R Z6492 u55 55),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R u121 (R u107 Z3047 107) 121),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R (R u86 Z1128 86) u118 118),Z3854,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6236,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R Z2081 u120 120),Z6584,(R Z2081 u120 120),(R Z2081 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2451 u79 79) u127 127),(R Z6688 u55 55),(R u65 Z62 65)⟩,⟨Z701,Z3319,Z701,Z701⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R (R Z5111 u20 20) u53 53) u84 84) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1836,Z6328,Z1836,Z1836⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R u114 Z2611 114) u118 118) u122 122),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u1 Z823 1),Z3390,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R (R Z5577 u53 53) u117 117),Z1553,Z1553⟩,⟨(R (R u102 Z1974 102) u118 118),Z6440,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z2873 u117 117) u120 120) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1044 u5 5) u22 22),Z3613,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,⟨Z1656,Z6024,Z1656,Z1656⟩,⟨(R u71 Z2019 71),Z6512,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u76 Z584 76),Z3102,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u7 Z1137 7),Z3861,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1771,(R Z6256 u28 28),Z1771,Z1771⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6600 u55 55),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12086 ok12086)
