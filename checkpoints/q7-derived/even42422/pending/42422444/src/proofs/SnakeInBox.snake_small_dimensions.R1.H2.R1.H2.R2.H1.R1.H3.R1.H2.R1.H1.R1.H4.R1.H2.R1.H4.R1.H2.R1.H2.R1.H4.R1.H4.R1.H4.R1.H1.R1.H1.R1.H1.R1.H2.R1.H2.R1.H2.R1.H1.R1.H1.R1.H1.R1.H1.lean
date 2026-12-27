import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 6494019610548032061466) (lf 57349)) (node (lf 4228112407) (lf 85766202163224) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 8265042159511796252716) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430625952) (lf 1103496267847827476) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 109960827576454) (lf 3514795) (lf 7674638259462424887334) (lf 109960827576454)) (node (lf 1026915284114751620) (lf 1117004865827602456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 1053954470104891444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545428901930) (lf 630578719186059272) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 954848888546885643) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8412616103305648078876) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8486403096093294919738) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 102258876825611) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 16643981376) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 8265096220299510841420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 7453205263087864905748) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3260741) (lf 8191264180520473935898) (lf 1335429)) (node (lf 53330676293663) (lf 15033171992) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115943859833552900) (lf 8265123224305089069100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442787) (lf 134701180977188) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136196747268) (lf 3457393) (lf 127554757885994) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 1117021358502264856) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 7822257256844736544822) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726093) (lf 675614716802023432) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 981896874993221696) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 7674539165976971395084) (lf 2007229) (lf 2007229))) (node (node (lf 102814874558611) (lf 125351036977163) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 123159530176596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 8412724220483030745172) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 909808493555908628) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 101165807730720) (lf 4630585349)) (node (lf 1008894837821505680) (lf 116553870114840) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 918834384642424884) (lf 1646665) (lf 1646665)) (node (lf 65428391780423) (lf 101166881873968) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385041) (lf 3391869) (lf 15570763844) (lf 385041)) (node (lf 6862972516324592599178) (lf 8264916049926136627228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 8265060179407863906358) (lf 5436465223) (lf 5436465223)) (node (lf 7449747505) (lf 828759097586614280) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004497941) (lf 954857684640038923) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 134155184283796) (lf 1035953265466703936) (lf 134155184283796) (lf 134155184283796)) (node (lf 17249018081) (lf 7453250294686092181516) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635340) (lf 1117002666804314123) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107373) (lf 136355146301546) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 8486529217773582450784) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 6493974572352735019030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3359067) (lf 1071944679627096096) (lf 581639)) (node (lf 15235113123) (lf 1116994970222805016) (lf 15235113123) (lf 15235113123)) (node (lf 114362699792520) (lf 125351036977204) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071984270166769830) (lf 134703462531140) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1433739) (lf 9328558104) (lf 127556636950596) (lf 1433739)) (node (lf 103915728511147) (lf 8486322014807327686684) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972615) (lf 8486529194683838267446) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1044943974328483848) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 126453166161972) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 126456051843126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7453160227091591118868) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 1053962166686400523) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 8486322023603420708908) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 134705744773128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 855766398478565398) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 7453250302382673575962) (lf 548869)) (node (lf 10805829783) (lf 1008892084880637976) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 9150485875051465343020) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806339) (lf 1103475377529241626) (lf 6778806339) (lf 6778806339))) (node (node (lf 352267) (lf 3457381) (lf 909828290939273254) (lf 352267)) (node (lf 10846928735012479320070) (lf 1035944469373550616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 1026937269984591924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245291) (lf 5534689829625983565832) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9731940489) (lf 1053928081825431563) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8412634117704157593628) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8043735281518988918842) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307144792) (lf 7674512144379207122956) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10330573015638421454868) (lf 1026922976333217803) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 828762948696850582) (lf 123158724870216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066907) (lf 8265123241897275113548) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6493992585651732906004) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3227975) (lf 6493992592248802672672) (lf 1597575)) (node (lf 35736342700049) (lf 16643981336) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630151028807) (lf 9150566939844758159404) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603345245797105732) (lf 101166210785318) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293049477) (lf 3424627) (lf 936849889374634032) (lf 95118293049477)) (node (lf 58827831861283) (lf 10469507100) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 1035927976698970166) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 6051252706886319079432) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1026937269984591936) (lf 14698569923) (lf 14698569923)) (node (lf 1153055660864929980) (lf 828750301761896460) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6862900449933387776138) (lf 136348770959424) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832803997) (lf 8486529211176512684116) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 101165807894560) (lf 2483200005)) (node (lf 2617548835) (lf 126450682724376) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1035927976698888244) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 1103490772168654896) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647179) (lf 3506557) (lf 936859785516154954) (lf 647179)) (node (lf 8633913991695749628042) (lf 819740897712701468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 8265096208204882935862) (lf 6375989323) (lf 6375989323)) (node (lf 24696717360) (lf 101164197117960) (lf 24696717360) (lf 24696717360))) (node (node (lf 46732801122309) (lf 1035922481624170540) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 13690830900) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 8043699260418551283784) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 101164465553420) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1117004865827602439) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 918828887084269612) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 9150621011627589025888) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 7674566193072293806102) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3490139) (lf 7305676355290286866468) (lf 1630343)) (node (lf 55528894275619) (lf 125351036977176) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 918844280247222324) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1103496271203270726) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 116553869885451) (lf 999913472794427460) (lf 1695879)) (node (lf 103915728511141) (lf 7379535384781250838556) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 9150639002936354357302) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 936823495189987336) (lf 1728691) (lf 1728691))) (node (node (lf 10256632912558071889926) (lf 100059853537291) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210304249880) (lf 9150566955237920948296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 6272586620770541846548) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 1026943867054456843) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028256) (lf 8486340038001930223660) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 765688910319009804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309873) (lf 6051252716781923729434) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7453277323980437848090) (lf 548875)) (node (lf 12819095707) (lf 11543085080) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 8633995055385167888428) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504023779) (lf 101165808132128) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 3359083) (lf 127555698212902) (lf 1400971)) (node (lf 100617059360931) (lf 1026940568519524376) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 1008926169741606964) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7453151213295266594824) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 11543863340) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8265096193911231774748) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 954873077803057216) (lf 6107603027) (lf 6107603027)) (node (lf 136905574121656) (lf 8781316788803793485836) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 50031738724379) (lf 109960491499584) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513974) (lf 136352864600136) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867162) (lf 9150593979034708475980) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 6494019607249497178132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3162443) (lf 7674584212968361459744) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 918828887084204056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106405347334) (lf 9150593961442522431532) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425509) (lf 1103496269055787046) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 891809487940780080) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 123155772080156) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472298815690) (lf 7822320307239519846454) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449927727) (lf 7010483398720960593928) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 112161729380396) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 1026940568519524416) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040845503) (lf 7674566187574735667212) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539877081226) (lf 954873077803057163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 128657491050586) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 9150639019429028773972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 8191291198819703324692) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 87966836359200) (lf 10000343173)) (node (lf 11208532131) (lf 981884780365135896) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 981886979388424244) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 134705745100848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647215) (lf 1105931) (lf 15570763864) (lf 647215)) (node (lf 24741897609229) (lf 954848888547082268) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150539923744552026166) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 127555697967112) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 1116987274916986924) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 15301640244) (lf 12550856883) (lf 12550856883)) (node (lf 14899789974) (lf 8633995070778330677320) (lf 14899789974) (lf 14899789974)) (node (lf 3350935) (lf 1071957875780075532) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1008922871206674443) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893667069982) (lf 1035922479140732972) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 1103458883646619656) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 738672808166719510) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 3244383) (lf 7305703376888051138596) (lf 79791760533807327459983364)) (node (lf 10773132750418740527108) (lf 981894675969933336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 1026930672914726964) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108541542600) (lf 134705745313866) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7600842271574581133446) (lf 128649974185995) (lf 936857580050448454) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 954848888547180572) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 981886979388473402) (lf 5436448785) (lf 5436448785)) (node (lf 958549) (lf 5534689831825006821388) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 954863182198259719) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 13422362688) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 9150593976835685220424) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7674539170375017906196) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1117015860944044043) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 954857684640202796) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 936825696159399948) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 720660607338283034) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 13422362648) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150469) (lf 8412670155297269645356) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772475619) (lf 1103478676735262756) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 8191291208715307974694) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 1035951066443415576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1053965465221333044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 6051207670890045292552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 524299) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 9150539909450900865052) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1035937872303685696) (lf 6107586579) (lf 6107586579)) (node (lf 2105565) (lf 828747003226963980) (lf 2105565) (lf 2105565))) (node (node (lf 85232590831888008332066826) (lf 119852807749643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 8265123246295321624660) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 792714904183635988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3391821) (lf 747685504979615776) (lf 1089541)) (node (lf 123705863938193) (lf 1026915279751708696) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794375) (lf 9150638997438796218412) (lf 15503794375) (lf 15503794375)) (node (lf 1099005867797004452) (lf 909820591069544490) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 108863999754308) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 774704901304713244) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464460) (lf 8486403093894271664182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 720650713075810312) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 837764092583575563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879694508) (lf 125355869110316) (lf 11879694508) (lf 11879694508)) (node (lf 12544308436063486509076) (lf 1026943867054456896) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140753462083774) (lf 828753600296828940) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 15944730714125) (lf 1026930672914726919) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 128657893703776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576312652513886238) (lf 9150593986731289870426) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3326241) (lf 7010456384819777716246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3211609) (lf 7674755349754201849888) (lf 11074183301)) (node (lf 11476983971) (lf 1116992771199516696) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 112155286831156) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 134704134553680) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 1105944) (lf 127556100063294) (lf 1302673)) (node (lf 1351106279510458380) (lf 1035913683047710748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 9150566945342316298294) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 936823494653018120) (lf 811059) (lf 811059))) (node (node (lf 116558702747794) (lf 116553870114827) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824083) (lf 112162400469046) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 8412670170690432434248) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 8191291194421656813580) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 1117009263874179083) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 7527091331768779194412) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 134702523547656) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 7674638250666331865110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79174032212100) (lf 3375457) (lf 936838888352776228) (lf 79174032212100)) (node (lf 94569074278532) (lf 1117002666804314136) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 981896874993221684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 134706148212846) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 85771235524636) (lf 999910174259609674) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 1116978477548437532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 7822320309438543102010) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 1008906378532012043) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 15033172032) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 8634112164368642523208) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1117021359777448042) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1116987273641459756) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 1103472078591655956) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 7453223280784909303834) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 828755800259641370) (lf 90117)) (node (lf 6375596055) (lf 900805692213133336) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064261315) (lf 8412616112101741101100) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1859683) (lf 134705744871444) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3375461) (lf 855785095410728998) (lf 1138699)) (node (lf 125355869642884) (lf 981901273039798296) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206509461699) (lf 1117004865827602484) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630361895557480490) (lf 7453115184498247565320) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8486403079600620503068) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 8633977048683239768122) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 666609715228344332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233365) (lf 900822189384204346) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 112163608428616) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439131) (lf 8486457149184428113996) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3342661) (lf 8191291202118238208026) (lf 1597573)) (node (lf 35736342732825) (lf 15301640216) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943860034904068) (lf 8412697176895033917484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8634112179769926238370) (lf 134705745002532) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3482023) (lf 7674755355251759988778) (lf 95118293082253)) (node (lf 58826892337187) (lf 94568469331996) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510062301387) (lf 918834384642506806) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726061) (lf 5903651732698609958920) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 14227767307) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8634103132980131954716) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1117004865827602496) (lf 1794259) (lf 1794259)) (node (lf 1941725) (lf 8781343810401557757964) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 126453166161984) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 125358553464916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 8486511196778003169364) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 936830091722784788) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 891813892027105312) (lf 1409392645)) (node (lf 123156108132496) (lf 119852807651352) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120453701) (lf 954863182198259764) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3416479) (lf 130854232637508) (lf 647185)) (node (lf 8633859947400709554314) (lf 8486276978811053899804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 8633995060882726027318) (lf 6376005711) (lf 6376005711)) (node (lf 24696963152) (lf 792708305771692040) (lf 24696963152) (lf 24696963152))) (node (node (lf 46731190542357) (lf 981879282806915083) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 12482723892) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 1053967664244621376) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 765688908372852748) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1117002668079775816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 819749693805723692) (lf 12685107357) (lf 12685107357)) (node (lf 15101321435) (lf 8634103170363527299168) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 828750302432985110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3391835) (lf 828753601907441700) (lf 1122439)) (node (lf 8338730055520019054755) (lf 109955995140120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747592) (lf 126450682822708) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071983720075411622) (lf 134704133701700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695883) (lf 100064886702104) (lf 111056580591684) (lf 1695883)) (node (lf 97318390292621) (lf 8633895967397272535068) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8634103147273783115830) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 7674755336560062316552) (lf 2007219) (lf 2007219))) (node (node (lf 30238650343447) (lf 136347495333895) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387172460461588500) (lf 136351656640566) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287234073) (lf 8412697192288196706376) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 1117012562409111559) (lf 121506572181645) (lf 121506572181645)) (node (lf 860289795624386718) (lf 8633895976193365557292) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 1103512759717183496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 909809594007109654) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 7674611231267590848538) (lf 155655)) (node (lf 12819112095) (lf 1026906483658555416) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 7822338316140471222316) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 909811794976522266) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3506533) (lf 936849888703545382) (lf 614411)) (node (lf 10847144907794593103878) (lf 1053958868151468056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 1035944469373550644) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900137643) (lf 5682263782215928414216) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715085) (lf 1116978477548142603) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8633995046589074866204) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 8265096210403906191418) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 666609716570521612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573015638421438472) (lf 1035930178205564986) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 855784546461073558) (lf 125357748158536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 8486484170782192386124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7674584206371291693076) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3260743) (lf 7010501426313609642016) (lf 1204363)) (node (lf 53330676293657) (lf 94561490010136) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027628456416746422278) (lf 8412724198492798189612) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603345245797105700) (lf 134702523793446) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 112710479093893) (lf 3252619) (lf 101166881636400) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 109961632350236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1053942375476887606) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1035944469373550656) (lf 14698569875) (lf 14698569875)) (node (lf 17248936159) (lf 720652910756888588) (lf 17248936159) (lf 17248936159))) (node (node (lf 8043492070650799079562) (lf 918844280247222279) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 8634103163766457532500) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 909808494495481876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 127555698163744) (lf 4630683653)) (node (lf 2885984291) (lf 136347495333912) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1053942375476805684) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 909823889604427824) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385031) (lf 3539325) (lf 127556906319946) (lf 385031)) (node (lf 1417261) (lf 85766202359836) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 974965) (lf 891813890416492552) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 1053936877918584839) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 14227767348) (lf 3959873587) (lf 3959873587)) (node (lf 14899888326) (lf 8265060189303468556360) (lf 14899888326) (lf 14899888326)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638235) (lf 1117004867103031372) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 954857684640104492) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 9150639026026098540640) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 720658409657204758) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3539291) (lf 7674611236765148987428) (lf 1122313)) (node (lf 29140078338053) (lf 136347495432216) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 954873077803057204) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 134705745281094) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433759) (lf 116557561364504) (lf 127557308121156) (lf 1433759)) (node (lf 97318390243469) (lf 8043618171436002656284) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 900822184887844922) (lf 53331750395977) (lf 53331750395977)) (node (lf 134155586912434) (lf 8191291192222633558024) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10256632915856673923078) (lf 900819985864507399) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 65425170161703) (lf 119859250413626) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900403601361141784) (lf 8412724213885960978504) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 828747003763834900) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1035951068926492768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441187619047604256) (lf 9150422824656682041388) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 1103478675124649996) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 6272613645666841002010) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 127555698114586) (lf 286739)) (node (lf 14966579355) (lf 426008) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9150503889449974857772) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 134702523744288) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 3391851) (lf 1071957877524906022) (lf 1663115)) (node (lf 127005875298467) (lf 1053962166686400536) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1035947767908483124) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 7674512142180183867400) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 425995) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8412670146501176623132) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 981894675969933376) (lf 5704933443) (lf 5704933443)) (node (lf 3113076) (lf 6272568601973985820684) (lf 3113076) (lf 3113076))) (node (node (lf 50031738740763) (lf 112155286831115) (lf 50031738740763) (lf 50031738740763)) (node (lf 16644513974) (lf 116561923440716) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253801626) (lf 9150611993433217990732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 7674611227969055965204) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3195211) (lf 738678305724858400) (lf 1597587)) (node (lf 87046201075363972919820304) (lf 954857684640038936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106338197510) (lf 8486529189186280128556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307766132901) (lf 134705745018918) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 96762929381424) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 125354795368476) (lf 129204361732267) (lf 129204361732267)) (node (lf 990906280989769868) (lf 8043681236124437119030) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503516619794991923246) (lf 720650711733633032) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 15436177510) (lf 14161207443) (lf 14161207443)) (node (lf 4362477585) (lf 116559775957036) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486623812) (lf 1035947767908483136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17181819102) (lf 7305649320498383061004) (lf 17181819102) (lf 17181819102))) (node (node (lf 1286173) (lf 981894679258415176) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 8412724223781565628506) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211553) (lf 1044949472692011028) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 127554086797344) (lf 11074084997)) (node (lf 11476967587) (lf 1008906378532012056) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1035930175722176564) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 1103512762401538096) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 85763786211339) (lf 130854232637528) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 981870486713958428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8265123229802647207990) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 855758701897170952) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 4295393291) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 15435874356) (lf 12282388643) (lf 12282388643)) (node (lf 122059885166742) (lf 9150503904843137646664) (lf 122059885166742) (lf 122059885166742)) (node (lf 3416479) (lf 7674737324360576057356) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230805) (lf 1026937269984591883) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732412989545260630046) (lf 1053936877918650412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 1103472077786349576) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 792723700276658212) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 1008916274136809496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1035937872303685684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 134705745363024) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 128652189450264) (lf 1044949476047454278) (lf 1187857)) (node (lf 130303739076749) (lf 981870486714056732) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1035930175722225722) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 5682263784414951669772) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 954863182198259723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 13690830912) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 8486529204579442917448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 6125039689778361270292) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1008900880973955116) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 1103496267310956556) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 7305631313796454940698) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7674737332057157451802) (lf 1106053)) (node (lf 8191210140627843104918) (lf 13690830872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 8486457131592242069548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 7305703380186586021930) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 1053965465221333016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104516) (lf 1117015860944044084) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1062978719843958954) (lf 828744803935240200) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 1138752) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 9150566931048665137180) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 1053952271081603136) (lf 1745107) (lf 1745107)) (node (lf 2105533) (lf 693631312992616460) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 119856096297024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 126457528238156) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 8412697198885266473044) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3440973) (lf 792721499911225376) (lf 872488965)) (node (lf 88521290514576) (lf 1116987273641295896) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503777987) (lf 837769590141796404) (lf 15503777987) (lf 15503777987)) (node (lf 1099008066820260004) (lf 1103492970789290026) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 139275) (lf 3187075) (lf 111063023042628) (lf 139275)) (node (lf 102816082649251) (lf 6715389547731715719196) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472298815628) (lf 8633977046484216512566) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040911055) (lf 8781370829800298774536) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 94562295316491) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 134155184283858) (lf 1035951066443415616) (lf 134155184283858) (lf 134155184283858)) (node (lf 15973728446) (lf 7674593209172499939340) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143888187405) (lf 1026930672914726923) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 8634103167064992415834) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 7453178242589612261398) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3227993) (lf 936836689329520672) (lf 73735)) (node (lf 12013854883) (lf 102258876825624) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 116553870213172) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166999238) (lf 16443572408) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433745) (lf 196619) (lf 7674755366246876266558) (lf 1433745)) (node (lf 1351104630041640972) (lf 1116978477548339228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 8486511180285328752694) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 74772696825864) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 116557561364532) (lf 116558232961156) (lf 116558232961156)) (node (lf 837769598262853778) (lf 116560447045686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 8486457146985404858440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 5682272796012252938260) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 1008926169741606923) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325103) (lf 7822239236948668891180) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 134699301765128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900799099506311300) (lf 3408225) (lf 828755801064947750) (lf 900799099506311300)) (node (lf 125355869642914) (lf 954875276826345496) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206509478091) (lf 1008918473160097844) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 819740897712504843) (lf 999913472794493008) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 7527172387765978988572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 8043681238323460374586) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 1035927979182309430) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 15301640256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 9150620998433449492552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 7010483405318030360596) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 10469212184) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 7527172396562072010796) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564941984) (lf 1103478675661520916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 6272640667264605274138) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 765696603612069914) (lf 155653)) (node (lf 6375858207) (lf 954848888546885656) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 8486403088396713525292) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 1103478675795738646) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3391845) (lf 101166210383910) (lf 106507)) (node (lf 1368103) (lf 1008922871206674456) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 981901273039798324) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164155175485482) (lf 7674476113383164837896) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436088337) (lf 981870486713761803) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 9150485866255372320796) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 9150485882748046737466) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161204) (lf 7305577262904345001996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 48929945329673) (lf 954865381221548043) (lf 48929945329673) (lf 48929945329673)) (node (lf 855785096552530086) (lf 116561655005256) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733373595) (lf 8634031101774372962380) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 720657310145576980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1044949473094664218) (lf 1204359)) (node (lf 53328528777241) (lf 15435874328) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 8486484153190006341676) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1103512761596231716) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3539313) (lf 1044946175633473578) (lf 112710479126669)) (node (lf 58827831877675) (lf 10469408796) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 954863182198341686) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 6272586614173472079880) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 9150638988642703196188) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 981901273039798336) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 6051252709085342334988) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 128649974513675) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 126458065109076) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101304989) (lf 8634085149367948017748) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 999880487445495828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 909828290536620064) (lf 2483134469)) (node (lf 123156108116112) (lf 123151745187864) (lf 123156108116112) (lf 123156108116112)) (node (lf 48933166964805) (lf 981884780365135924) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 1103486374122078256) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253963) (lf 3441021) (lf 936857586492899398) (lf 253963)) (node (lf 8633913991695816810634) (lf 8633850931400998748188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 9150503894947532996662) (lf 7449747535) (lf 7449747535)) (node (lf 24696963120) (lf 7305703361494888349704) (lf 24696963120) (lf 24696963120))) (node (node (lf 46732801155093) (lf 1008900880973791243) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 524340) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 1117021358502264896) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305586188) (lf 1026932871938015243) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 94562295382060) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 9150612004428334268512) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 7010483406417541988374) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3440987) (lf 7674593222366639472676) (lf 1237127)) (node (lf 1351717) (lf 116553870213144) (lf 1351717) (lf 1351717)) (node (lf 127556839325832) (lf 128649974513716) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 16443572292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 102258473893899) (lf 127556905418820) (lf 1302663)) (node (lf 95119232770189) (lf 9150404801462079504412) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8634112154473037873206) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 909801897425715208) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 136347495333899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 12482773050) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 8486484168583169130568) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 675621313871790100) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 1117012562409111563) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 9150404810258172526636) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 666609718516678668) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244337) (lf 936831191771381782) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 765696604954247194) (lf 155659)) (node (lf 14966595743) (lf 1035913683047514136) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459523) (lf 134705744920602) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155211) (lf 3539301) (lf 101166210547750) (lf 1155211)) (node (lf 10847144912193109417990) (lf 1117009263874179096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058123378647646346) (lf 1053958868151468084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 5903624711100845686792) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 9150503880653881835548) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229187940496) (lf 9150539925943575281722) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754200461544) (lf 8191020978444014092300) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1269787) (lf 1053944576715079738) (lf 1269787) (lf 1269787)) (node (lf 1515702) (lf 126457259802696) (lf 1515702) (lf 1515702)) (node (lf 120410684874907) (lf 9150566957436944203852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3293511) (lf 738678304382681120) (lf 1335435)) (node (lf 53330676293649) (lf 94562295316504) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 8486511174787770613804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604253569890156580) (lf 134701315031078) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552835717) (lf 3375481) (lf 127555698294832) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 116558702215196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1116992771199598646) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960551) (lf 6493974564656153624584) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 11543248940) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1053958868151468096) (lf 1744981) (lf 1744981)) (node (lf 17248936127) (lf 7305631306099873546252) (lf 17248936127) (lf 17248936127))) (node (node (lf 8043618172539944263818) (lf 918844284475113544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399583387) (lf 125358956118106) (lf 103916399583387) (lf 103916399583387)) (node (lf 8265136760400524181660) (lf 9150611997831264501844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490077) (lf 8191264177221939052564) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 855771896036704288) (lf 4630814725)) (node (lf 3422855203) (lf 900819985864507416) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964745) (lf 102258876825652) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 936845487368699952) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385055) (lf 3383707) (lf 114361558040656) (lf 385055)) (node (lf 26941055131685) (lf 900805692213329948) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 936849886690279432) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 1053936877918584843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 14630469684) (lf 3691405347) (lf 3691405347)) (node (lf 14899888278) (lf 8412634141893413404744) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 936849886958714892) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682651) (lf 981901273039798283) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356244527) (lf 981879282806980652) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827035) (lf 9150621013826612281444) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 8781370837496880168982) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3162463) (lf 765702102512386084) (lf 40133852274697)) (node (lf 55528894341157) (lf 918844280247222296) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 981894675969933364) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117020816129425608) (lf 1103512763877933126) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 119852807421963) (lf 127558247759940) (lf 1695903)) (node (lf 103915728511117) (lf 9150422815860589019164) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 918836583665762362) (lf 5436448841) (lf 5436448841)) (node (lf 991349) (lf 1044949471886704648) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 900819985864507403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 123157785346106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987383320) (lf 8486511190180933402696) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260685) (lf 693635711039127572) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 1053965465221333003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 900814488306450476) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212065) (lf 134702523580428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391797) (lf 828750302701420570) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 7453340374375221149722) (lf 548883)) (node (lf 12819095703) (lf 12482723864) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8043735273822407524396) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 936836691275677728) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3441003) (lf 936839987327434790) (lf 1155085)) (node (lf 127005875364007) (lf 1117012562409111576) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1117012562409111604) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 666607517547266056) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8486457122796149047324) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1008916274136809536) (lf 5704933395) (lf 5704933395)) (node (lf 2105589) (lf 6125012663782550487052) (lf 2105589) (lf 2105589))) (node (node (lf 50031738707987) (lf 116553870213131) (lf 50031738707987) (lf 50031738707987)) (node (lf 16644513974) (lf 119860458373196) (lf 16644513974) (lf 16644513974)) (node (lf 990912328639266970) (lf 9150621000632472748108) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408153) (lf 828759098391920660) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3244363) (lf 828753601639006240) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 981879282806915096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512067) (lf 8634103141776224976940) (lf 13490512067) (lf 13490512067)) (node (lf 1099008067021611234) (lf 1103512761730449446) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 891809489148756016) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 126454307012636) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 8265042165009354391606) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943847) (lf 7453205256490795139080) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 15704612970) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 119858310889516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486623764) (lf 1053962166686400576) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17181819070) (lf 7674584201973245181964) (lf 17181819070) (lf 17181819070))) (node (node (lf 18143888236565) (lf 1008916274136809479) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312652513886286) (lf 8486511200076538052698) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3244321) (lf 5903651740395191353366) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 1071944679626932256) (lf 10000375941)) (node (lf 12013838499) (lf 1035927976698888216) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1116994970222805044) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 16443179076) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 85771235328024) (lf 127558248497246) (lf 1187979)) (node (lf 11068262641749675245580) (lf 1008892084880834588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 8486484158687564480566) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 891787497708224520) (lf 974899) (lf 974899))) (node (node (lf 85771907383428) (lf 9328656436) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388627) (lf 15704342580) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 8043735289215570313288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 909804096448970764) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1053958868151468043) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 1116987273641361452) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827023) (lf 1103473177297993736) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 7674593214670058078230) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 909828290805055524) (lf 9740205143286557491204)) (node (lf 125905692565667) (lf 1026930672914726936) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1117002666804314164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 1103512764549021776) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1140957193) (lf 10469212171) (lf 127556637098054) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 1026906483658850332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1116994970222854202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 954863185889493046) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 14227767360) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 8634103157169387765832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 6272613642368306118676) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1053967664244621323) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1026915279751872556) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 134705744805900) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 7453205266386399789082) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7674755346455666966554) (lf 1138821)) (node (lf 1318945) (lf 14227767320) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8634031084182186917932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 792726998811541546) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 1117015860944044056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104460) (lf 1117018059967332404) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071985919098699946) (lf 7010438362724686807048) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7674638256168252833928) (lf 13422911560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1117002666804314176) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 7305604284502109274124) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 123151745286155) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 136353133035596) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8486484175180238897236) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 101165002588180) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 792721501253402656) (lf 1409359877)) (node (lf 1008894837821505680) (lf 109955995041816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 100059853537332) (lf 15503843527) (lf 15503843527)) (node (lf 1099008067021611172) (lf 936842188833816618) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 139271) (lf 3219847) (lf 114361557975108) (lf 139271)) (node (lf 129205167055019) (lf 774704902110019612) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 738665111585325064) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 918828887084204043) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879694480) (lf 128654404042796) (lf 11879694480) (lf 11879694480)) (node (lf 134154714497172) (lf 1053965465221333056) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105593) (lf 828755799320117260) (lf 2105593) (lf 2105593))) (node (node (lf 10477894764999764770828) (lf 1026930675532202056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 846779546229620890) (lf 136354743648356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576312652513787934) (lf 9150612001129799385178) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195173) (lf 6051252714582900473878) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3277145) (lf 8191291205416773091360) (lf 188423)) (node (lf 15235080355) (lf 954865381221548056) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 119852807749684) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071984270166999206) (lf 1103496270666399806) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695889) (lf 1138712) (lf 936857579513495620) (lf 1695889)) (node (lf 1351106279510409228) (lf 6863008536317934354460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 8634085132875273601078) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 7674737322161552801800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 954848892909928580) (lf 119852807651339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703204) (lf 119858981978166) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972287513) (lf 8634031099575349706824) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 1026940568519524363) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 8043600165833586163756) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018337) (lf 1103490769484300296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 101165136805910) (lf 3440941) (lf 3440941)))) (node (node (node (lf 900799099506311300) (lf 3440993) (lf 7453250308979743342630) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 1008918473160097816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1026932871938015284) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 5682227753418909384712) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 837755296490422283) (lf 127557308186704) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 8043681221830785957916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 8265042167208377647162) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 1116992771199516679) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 15435874368) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 9150639012831959007304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 720657308803399700) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 774704900767711256) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 7822320301741961707564) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005126304) (lf 134702523645972) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 7305676349792728727578) (lf 286725)) (node (lf 10805829787) (lf 981870486713761816) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 8633977040986658373676) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 1103496267982045206) (lf 7181475939) (lf 7181475939))) (node (node (lf 221195) (lf 3424613) (lf 891813892429758502) (lf 221195)) (node (lf 56628540203047) (lf 1026937269984591896) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 1008922871206674484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245323) (lf 630578720528236552) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 1035913685531148316) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 7822338307344378200092) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 9150503897146556252218) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583256) (lf 7453151215494289850380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233353) (lf 981886979388424203) (lf 48930482233353) (lf 48930482233353)) (node (lf 855785096552530070) (lf 119860189937736) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245066955) (lf 9150539935839179931724) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 6272631656766815633428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3211591) (lf 6125057710773940551712) (lf 1335431)) (node (lf 53330676293661) (lf 15704342552) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 8634058105779951190060) (lf 56629748359235) (lf 56629748359235)) (node (lf 55531981545509) (lf 1103478676869480486) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552868493) (lf 3359091) (lf 101166881472560) (lf 112711552868493)) (node (lf 58827831894059) (lf 102265050841116) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 981884780365217846) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7453178234893030866952) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 14630871130) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 11543150636) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1008922871206674496) (lf 1728659) (lf 1728659)) (node (lf 1810621) (lf 6272613637970259607564) (lf 1810621) (lf 1810621))) (node (node (lf 120409073868947) (lf 136347495432203) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 128657088397396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 9150593983432754987092) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 936849888300892192) (lf 4630618117)) (node (lf 1335331) (lf 125351036878872) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1008906378532012084) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 134701986119728) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 3473789) (lf 127556637884486) (lf 385035)) (node (lf 8633913990596238000266) (lf 9150359765465805717532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 8043735279319965663286) (lf 5302214727) (lf 5302214727)) (node (lf 202317522141232) (lf 792708307113869320) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 13422362676) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 7822338331533634011208) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 792710506137124876) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 1053954470104891403) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916332482716) (lf 900814488306352172) (lf 103916332482716) (lf 103916332482716)) (node (lf 15101321375) (lf 8634112177562782056544) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 720658408315027478) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3473755) (lf 765702101170208804) (lf 1368199)) (node (lf 29140078338083) (lf 119852807749656) (lf 29140078338083) (lf 29140078338083)) (node (lf 127557309112456) (lf 136347495432244) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108608659657) (lf 134706147213380) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 112155286503435) (lf 114355115524164) (lf 1433735)) (node (lf 130303739125901) (lf 837755296893321244) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 9150620988537844842550) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8191264170624869285896) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 136348770959412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307680295) (lf 109963645616186) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 8634058121173113978952) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 5903651739295679725588) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 1117012563684425818) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 7379535393577343860780) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 1103463281961631756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 8191291199919214952470) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 8191120065332397817882) (lf 286731)) (node (lf 10671579287) (lf 1116978477548142616) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 8486421102795223040044) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459491) (lf 792721503199559712) (lf 7181459491) (lf 7181459491))) (node (node (lf 1269899) (lf 3457383) (lf 999900283486847014) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 1008926169741606936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 1117009263874179124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8043735265026314502172) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 918844280247222336) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 1044916486805815308) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 50029725442067) (lf 1116994971498381370) (lf 50029725442067) (lf 50029725442067)) (node (lf 16644513974) (lf 128656283091016) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867210) (lf 8634085144969901506636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 7674593213570546450452) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7453223284083444187168) (lf 1597579)) (node (lf 87045020344130017658339344) (lf 900814488306286616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736542807803314182) (lf 8634085127377715462188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603345245796859940) (lf 1103490771497566246) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 112711552966797) (lf 3408249) (lf 1071957878195994672) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 119857237147676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 7527172402059630149686) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 828750301493461000) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 109962706092076) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 1117009263874179136) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248805055) (lf 7453205258689818394636) (lf 17248805055) (lf 17248805055))) (node (node (lf 8043618171440365453450) (lf 954873077803057159) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 9150621005030519259220) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 936830092259754004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 936836688792551456) (lf 9463472261)) (node (lf 2886000675) (lf 918834384642424856) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 954865381221548084) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 1103496269726875696) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647199) (lf 85771235328007) (lf 127557308973136) (lf 647199)) (node (lf 26941055131661) (lf 918820090991247388) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8634031089679745056822) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 101164197281800) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 1116987273641295883) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 15033172020) (lf 3691405331) (lf 3691405331)) (node (lf 14094483606) (lf 8486421118188385828936) (lf 14094483606) (lf 14094483606)) (node (lf 3318163) (lf 127555697999884) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1008922871206674439) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 1008900880973856812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 9150639028225121796196) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 7674584207470803320854) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 828759099465662500) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 954873077803057176) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 1008916274136809524) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093924) (lf 936859781019861066) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 125351036649483) (lf 130857453862980) (lf 1695919)) (node (lf 130304007577741) (lf 900805692213428252) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 954865381221597242) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 127552476348424) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 918834384642424843) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 136351925076026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297449857048) (lf 8634085142770878251080) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1117015860944044039) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 918828887084367916) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 1103490769752735756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 7010483408616565243930) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 127553684144154) (lf 548899)) (node (lf 14966579351) (lf 524312) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128261) (lf 8265096202707324796972) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3457387) (lf 936839987864404006) (lf 42334217805837)) (node (lf 819750800901554310) (lf 1026943867054456856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1035951066443415604) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690218) (lf 5903633718300100444168) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 1105984) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8634031075386093895708) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1026930672914726976) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 119855827861568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2031801) (lf 123158993305676) (lf 2031801) (lf 2031801)) (node (lf 999919527894007962) (lf 9150639015030982262860) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 7674638249566820237332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7674593220167616217120) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 1008900880973791256) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893181639) (lf 9150620983040286703660) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041039229092) (lf 1103478677137915946) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 936845485422542896) (lf 7527046286980976582794)) (node (lf 129204227498147) (lf 136349911810076) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 8412616117599299239990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 7674566185375712411656) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 123156845821996) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308434414017740820) (lf 1117012562409111616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17181687998) (lf 738667310608580620) (lf 17181687998) (lf 17181687998))) (node (node (lf 18143888236557) (lf 1008916274136809483) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221098) (lf 126458870415456) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 8634085152666482901082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 6272586621870053474326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 8781541979780278698016) (lf 11074117765)) (node (lf 15235063971) (lf 1053942375476805656) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 109955995140148) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 134703463465030) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 196615) (lf 130857454469230) (lf 1187975)) (node (lf 1351106279510458404) (lf 1026906483658752028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 8634058111277509328950) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 909801896486141960) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 109955995041799) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 16643981364) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8265096218100487585864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 8191264172823892541452) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 1117009263874179079) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 7379517379178834346028) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 1103478674856214536) (lf 1826975) (lf 1826975)) (node (lf 3326251) (lf 7453250300183650320406) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205143287027277830) (lf 3342687) (lf 1071957877390688292) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 1035937872303685656) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 954875276826345524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080077512) (lf 134705745477726) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 2214731789) (lf 85765396856843) (lf 8191291228506517274698) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 1053928081825726492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 7527172404258653405242) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 981884780365135883) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 14630469696) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 9150611991234194735176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 6493974571253223391252) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1117019159478976519) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 1053936877918748716) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942032) (lf 1103512759985618956) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 7674566195271317061658) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 909811793030365210) (lf 1204357)) (node (lf 35736342749213) (lf 14630469656) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 9150539918246993887276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442819) (lf 1103496268921569316) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136398098442) (lf 3441009) (lf 127555698245674) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 1117018059967332376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1117021358502264884) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726117) (lf 7674521149379438624776) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 13690830859) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 954875276826345536) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 123154631229504) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 119860995244116) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 9150566961834990714964) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 127555698065428) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 855785095008075808) (lf 2483101701)) (node (lf 123156108132508) (lf 112155286732824) (lf 123156108132508) (lf 123156108132508)) (node (lf 8486430125394151096454) (lf 900819985864507444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 134705745051690) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3375485) (lf 12348751940) (lf 253969)) (node (lf 129205167022243) (lf 7822194192156302082076) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 7822338321638029361206) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 828753600028393480) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801122323) (lf 954857684640038919) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879678096) (lf 136350985551916) (lf 11879678096) (lf 11879678096)) (node (lf 1098999269653364884) (lf 1117015860944044096) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105569) (lf 7305676342096147333132) (lf 2105569) (lf 2105569))) (node (node (lf 1279039888305635348) (lf 1117002666804314119) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576312102422429726) (lf 9150639022727563657306) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3342681) (lf 127554086961184) (lf 319495)) (node (lf 12013887651) (lf 1008908577555300376) (lf 12013887651) (lf 12013887651)) (node (lf 127557309112518) (lf 123151745286196) (lf 127557309112518) (lf 127557309112518)) (node (lf 1044962122311188646) (lf 134705745215550) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1302667) (lf 94560952975371) (lf 108857557303364) (lf 1302667)) (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 9150593966940080570422) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 891787498916200456) (lf 2007267) (lf 2007267))) (node (node (lf 116558702747780) (lf 125351036878859) (lf 116558702747780) (lf 116558702747780)) (node (lf 1387172460461703188) (lf 123157516910646) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 828744804740546580) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682637) (lf 1035947770391609434) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 127555698081814) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109960357789828) (lf 3490145) (lf 828759099599880230) (lf 109960357789828)) (node (lf 125355399856260) (lf 1026932871938015256) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 1035940071326974004) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 5903588682303826657288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 85766202163211) (lf 1071971067906162768) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 8265042150715703230492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 8412616119798322495546) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 1116992771199516683) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 15704342592) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 8043735291414593568844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 7305631310497920057364) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 85765396856856) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8043681230626878980140) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 936830094205911060) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 7453232287984164061210) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p38426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd493a527780b649d6225842ca4e349c4069527380b6112c21852718eee1d7c039477d8efa034a0b3c05b02f6059a937c0d924db03ac19d526b8cf611e21cdc39b224949a61b28296a4cf1d7c423474b80b61d2a921c17b248547263b980d28f934724145476f81321dbc3e4526580b600fc03747e58ebe1f92905c17b01fa0c148ebc05b241621d43e482890026001c8eb520b80b61d8c3c8920aa3ff47fc146526380b605ec0b54809913220228efc0d323be08d2930c0d901d60cf219bc2cb066d497e901879ca3cb006406991e50e8d1f5643a87d4a3d702448f5481f9156207a92ec25305f5496e093922e905f20344175259901621d43d051f9a3f2034a92bc05705ca495612982788eeb1dd40695253a4720fb2928c10d066d493e02d80f5013201c4926c75f0ed50aae1ce82aaa387019c8e1524b81120aaa924c2110715491e18d82f6a48b045c91d47fd91861ff2921c05b01fa07d411781652483480c3da523f909620343b8523d8faa1dbe43a876ea4770c6419e521d811a0434175921ca47322c440852378e0a230638988af11862302383c6ed0a22157c38351c38632470a431c8c310c522c645988b08ef71dec069484d9186213291ac6f3068a0d7a919c34506b91e063c088bd0eb948c626c80f08f8304243e0522f80ca08541bc81728f9f034c8f287ce8f9b22ec3e6522d8bc22eda915c24f0c860a3a914c8ab0f89489e3da875f91561d7a912c05d02cd488e0bd822ea3f701748fd5221820e034a3fdc8cd0ff5487e379835d234a1c1203dc05100f51da645e8768a24b1b743899125114d473636e91cd1105487602b80b0a43722f43e751ffa3fe1f12907c05f241d48660f981b701a6026c8fcc77311761d9a3e0c08d009e02c23a8c04f00a207b23a7c82f01a61d443be47458f821f243a2874f0eb620b48fc52178eee034a3a5c0d30ee61ddc3a2874b0eb620a48fcd1f900e54856069842d0eee484e4558828a4231f2443a882ca41f093c145520d87ea10ca905c06f000a0592904c053229101e60288078a40f024c902c4d301e1480690080d2a3fb47f4069520391561e32900c78d23ff22ac3bb51fd8ef245940b251fb81a61ddc3a5878d02d91fa63a787e8a3f30024216478991761e228eec05d23b947de02e803f01fa05ec8fac06f238b034c8e2875a8f3f22643cf51d3a3a61f028f9c1fb02c947c61928388a3df22ec3e0479b917a1e6a8f6c091064247ae12982c8904b22ec41251e981a61ddc3a588290855479e069879b23cb22f43ba51e38e8a47863d88230a3bf47143d841ad811e06b28eec12523b7034c3bb874b0f1a059a8ecc12702e51e3e3c788990f8d475e0b2806f23ab1e248e9c8bb0eb547463d991cf917a1e028e6c8cd114d0a0e0488282a2ab024c8aa51cb8e9e1f22449c8c3112547263e480d30e9e1dea141c321058909ee13d8021050506c604781b0a38f093c14441b1825e06c28e2c8bb0ee5470e128829680ff018c03f51c180ce0c94128829891431b143abc757114146fe18d913ea37b008c01a8278917f22fc38951bb822201e28dcc4e7096146de04781b0a36b10942a751b38df2169c29d519da33a1fea387c6f90e1d46c612d825d0dd51d6637a86690e191c1e29a88530e0e1d6445b51af844a17928d6c0a5097546ae37d8702a35306440df51a78b5e13cc2f151a5915e1fb646187eca33f0cac1f345e78e26179c8cf88c0a347455c01b51a184560fa23fbc8cd0fed467e461887a8fdf089c1f447558fde0fa43aa8810a33b23343f5519b86be456638991590fdd46661f49197901e1d4e3a988c10e2522a645486dca32b1ea4427c8b3109d218643088cd0f49464e09a86ea8f2f1d643cb519180b209f28c7c8cd10c122b643088cd115946361dc83bb06ae0b0a8c5c7a9231322cc3f75187806200cc311518584c20c8c161518386420b02114c33304520fb28c0c31f058545fe2d386a5096145f6288851922f7106c8bcc019103622ec3a1487d8e06178c286c8b1116621f2282c50501ba14328bbc25504a60ef28bac3b9077a02441298321058545ce2a48543027145c6031811300f145be0958154a2770fe489d516d8126136c1fc848ea2d70554018827ea2d30f041de480591762012770c4491dc101ee031811100f5459e415916591321e3a8b1c43f22c31924375515f81c603a401b515d8dde18bc8adc713110e456645988c4a2af095412b86eaa2ab1374247515382224546104823aa29f1394078514d8dca15328a5c11110db018c03c4245917621b20abc12702ad08fe12280d9047d4526031845d00f9451e37a870ea28b17c48a1c4d70a154506031811300f944fe08b833ca27b13d441288bb108544ee04984db090d44e62fa85f30e5117be2f785eb0e5144de106823aa2671354899513580c6135422c843ea267116428551318e260f9c46088c3101d44be2d583c50e5144b62d58728a25711bc894c577224f1c4c4309125919a22fa891c68922430c8c162511f84b20b0288ec46f0d01446e37687050c56446645788859186221288bc2d7222b1c4c3ef88a3118d444e237857ca22313ec28180f0a21f04dc0d5510d8dda1bf438345218a3e148401b510b8dda1c1c36a835ca2130cc4364510786960f2c1d0510584b20c7c14f510386620b5a381c6ed0e05440627684f31b21) (ReplayFast.packedGroup 6 0x14fa985c75b26131e2417c530786ba1fb440783e6a60b178411842f3a2ae09fa178c2f305e21ca2256c10f03c612b405953038ff622fa980c8310efa1d6c4178073001210aa97fc83123c14bf6298814ca2ef45dc13c52fb8366057292fd22524be066297cc14d25ef1e1400c52f583f6049490652f390e616f2978c399032d0a068ab8280a5df01cc7f1d1d3251d3d867b08177030a3f8a7d5c75f00e53d867b0817f1f550e4639f87290dea0e42976c05310d94bae1f183290e654ba6144836507194b9e1f8842ca58302cc9608240895f12bc05a42f983f6049491242f585f21c9417a52e584f2095c34d52e3908613d2970d16524494b7e3508728a5bb463c2bb52db825a1baa96cc39907c54b5e35182faa47b026491e82aca5ab480c91252d383fe20c28f9c06f23aa47ca95fc73d228d4a9e39f85c50e654a96037875b0f124892941c11124fb0144436527b918a21fc2f15277907e2312935c51b0a75493e288840d0a6548ae3e3916502d948660bd91f2a423076495f520da40605b2905d211085947fe092816c8eef019c3bb476f810a1dba8fcc08523f11f2602f87c8a3ef017c8ff51c981ee48628bec51722f9458e03491628e8b01843a2516b83ea47da3e2c05f0f890aae04482aa9dc3040494148cd811649aa465c4d10b7d2326188927c918f018491548c38992483245ec085249d22ee02c916a916701a495348ab80d24a920b3c1f502cd22a60fa920a9147130493b489b810a49ea44cc4551dc101ce02d807280df016c037407580b601d2038c05b00e101de02d80768c5b1bbc3164197810e065a144c05f05110276042809c8143021405042ad81120ab20ccc0870331066e043819a885f0184217442d80c210b204cc085013111d6045847488570184215443380c210ca218c06108610a3e02f828e8517017c145428d80be0a320b6c05d02d905a602e816882d701740b5416580ba0592239c08b08e511de04584768137021404d409f810a027a44bc4ef09350d86379836086bf1bcc1af43638de60d8a29cc6f10a7114de37885368a6b1bc429a435d8de60d72157c089055d11e604584788e0b1bb438247098dda1c22299c6f10a6518be377862e8c531bbc314462b8dde18aa03cc06500f1221e45988a8910322cc4434839918620e23edc8c30fb51e9e46187a68e9322ac3a4485b9156216a3dfc8ab0f7d1e0e4558782906322ec8e4474391761d0a40cc8bb1061205e40c88169007206440147f590321fd23f1c8190fc51ebe40c87ae90ff220443f4869910221a2429c88110a520fe440883e8f5b22043d648919146225a447c8a3111d20f6451883c9113228c44446dd919a1b7243bc8cd11212036406887690bf203442f484b901a212a411c80d104521d643a889a90e72264439485d913221723dbc8990f6d1d1e45e8746903b22f440e47bd917a1ef2389c8cb0e2523164648712914f231c389474d918a1c4a36ec8a70db900663a680188e931d2400c47478e8e00623a1c74300314a3e02f928ea3e7049402e91f2a58f07cc96352338de648ca8c2c091230946060489180a30702448c1516f80b245ba899c1152265451608c9144890f024c24340b9811a02e205ac08d016918de37b8636852f019c14b448981261222246c09309190a7e033829e8537019c14d429980ce0a6214ec06705390b2604882c88583024416042c381220b0a162c0910589447e048911e858f0244163470d8dea1c32891c091224510fe034843e82e701940b9408180c60202059c08d016502c604680b0816f023405b46358dee18d231ec6f70c7918e637b86388c771bdc31d45418df2150229ec6f90a7914ee37c853a8a7f1be429f407d80c601f2388c6f50e21443e047910e8357023c0d541a9811e06a20d7c08f035d45060299140a4130454904510580ce4412968c73f0e514b3e1949230a59b1bfc89251bb80ca46ea965c18704614b2610491d980ca4762963c087024606d40cb52c58c3e00da961c7f10fbf228c3ef52c1895e44e295fc10b0475079e032820902e507960f3872703c94af635482f6a5770c1c08183e5066949a6032820924d146ee02791baa573013c084886ca38f0f041dd480b90ea202a3e2c31103fa0e748e383d30f8a22ac4034837901a20da910c05322e11e6645d87988edf0c1407c91c7059e1dba8f1c08501f20b4c02280988ee7040c04592210bc2478c3b952b785fa4ad6086833ca567023c10992a2a563082407852af84a209fa3bcc4390a9d034e0698779113221cc2db47cf8f9e0aba890c09122414ab6031805300f915d62ba9124a5571de40695221897e4882954c05322954a9e22d807ca54b046c26a80f0a547046c950c4d701e147e68fc809ca4d305cc00f91ba8f1b0c7419e478591321e123bbc05b01a6016c3bb88ab0f1a49a40b2529f87ca08ba94ec3f523d14a6e04491fa9053034c3bb88ab105249ca94cc8250eb54a5e45292959032205c1f652938f36209a948c4910a0d49069208234a3ff47fc069528f8616471a946c11b25114a2e4138833917a20ca944c091062e03c2245c09309154a1e06987730eee22ec455875b105201c4004842a891f024c247528580ce0c64078528388a213d293ec1fd010e49f2940c0ef067549fe1b491d6a4fb04941b491faa4f700ec04e527981ba0cf293ac4bf00b6)) (q (ReplayFast.packedGroup 6 0x256a46ac8d511f2051448154f78a6a0d7c42ac7f510a912be046802b003a023c25781e4a9eb00740168278a9e745641ae54f1807601baa77c33d05e953b632386eaa9d7139ca74c8a70eae1b0aa73c6ef1143228445354e5914e222431454e3912219faa70c2fb29bf038406a833ca9bb184437554db803a00b413f54d9a7ae19faa6bc8a70eae1b1aa5dc093011e52eaa6ac6070c55534e1e48736a9a322dc88654cf8b8a17eaa66c50b096d466e1a2919aa99700ec038924d113553261e591989e4306ec0da8f20a98f1d5c45353fba7f61d32a62d41b0a65530e37693bea9831bf4a5e54bf8fea22e438254bd8dda48daa5dc5230b9a165aa5cc31f04b20a62a5bd1d502c952d618c94a8a9672e8c5c9840f170952c62709162a95f0a9445f87fb074152b612f82610dd552ae38d871506ae1bac13083bca953094414c54a782361422a52c4cb07ea190c21954a38c8610c2a50c489091e16749f3549f81161324418549d8622081490b549b849209c2a4cc17f02d5525e2ed85bca92b043417180b4a92708441d981a8a923045ca47c20b01e1523608b948b841a03c285fd0bf08a24332a44c4d50a0d521e18b82df290b094c16054838a2215e288cc62f22321c12a33c06528cd5206303862ca8ff515c078808f077951f624a84931e0551aea358394a8f723048865479866244c2a3bc6c528eb1d5c45a546b841651aa9c7d38f085551ce785817f1de151c634e86a1090d51aea358242a8df15b4a36c85f0ec951ae3a09469871a451aa33c0690aa151962718732a8c704640858f08a53313042259299086151862b98472a8bf01640ad545d8cf611d2a2dd24d0131516643f88c4a5fb012c97e545781220c840785455a2da44ec3508696a8a7114ca28c5310ad11e0622985310f0201c2a27c135076251362e691b6a89704840928ef28f031e040a645ed8bda077c1205449826a46da8edc05d23b54b560fd92d50f3a065aa23c73f0e655116181824b059a0ab2a21c0ef01ba0a64010807ca84f136ca13520183ea48040b5544184220ecc19083e2a87f0ecc8c1433f821a02d219cc33f01b60ce2a1ed189102150ee2d580af03dd50e6302862aa86f168429d415f825206a20acc15f003e0562a1ac6ef118950ce335870ca86314ec3728634a85f1c4c40183a4a85b147429d542b8de2229aa14c10f0a11509e1fc843ea84b1ebc0e1489591022252a11c6f3114d508645387570d91507e08780b4a83b0d0c3fa835ca837214c46254138b36504aa0cc6d90c51505e42688850c521b5c2995415882a127aa09c51d0a7d5046042808927c1503e45f88770d01503628d853ca817229c44886828fff1ffc8c49234a8130ae48b454078c261a52a02c59d0902163aa01c59f280306942c853ff86820d7a9fec853116e1c0a9fdc84f0a694fe64578702a7ef08ac2f453f58da218a29f6d3ed06bd4fce0a9853ea7e3185c30a8036a7df1bb43a953ed8daa1c0a9f5d27709394fa60d293e78a4616429f2c6ab0e654f8e1e08728a47348e41f44237847208dc07853e186620b629efc3290d7d4f760a381c2a7b7139c2fb53d986521cda9ebc891114d4f561e483e8a7a71fec3d253d185721a5a9e7c7af0e254f3637988bf068a1fec1d353cb85720eda9e4d27727854f1e1a283a6a78b094c16153c3811602149de53b9811602249dc53c1916222529dfc8c10e054ef6277849ca777021c042822703814ee63038682a76f137c35f53b58a2215f29d9c83d0f554ec602f882d2426472c90b800f05154ebe04584cb10614eb6046810b01e14eae00f8278a7531c9439384b0a74f16742ca53a5873a0f4a9d1c05904fd4cde08c9336a74310b494cd29900e54e7e106811925414e7602e88c322ce05b29cdc1bb01310f3e18383e5079d4e6637b827ea72f186434a5395860e0f943bd880b079d4e4e07c8497008e02729c8c5a503dd4e3e94c8070a71b4e3485a845321614e36223844d21654e2e02780b2a71304bc0f353878a46163a9c2c20f025e06a29c1c6a9097117fe2c4910e8bf317fc38c85f8a63f026498f8230a703083c0b9537f81f6011c24c809ca6371a7c98d537d835206b409b858ea6f7046c19d5379807e01ca962c62125894dde32986eaa6eb03ac9af53738b521ca29b8c4fd00f94dbe2e285f6a6db0dd41fdc3fd07f61baa9b5c82f08551f3e044830d073a1f3a9b4c31b26bd4d9e26a843e895f056c2d481ea85df0bbc25753658a2215da9b1c38b07194d8608b9150a3a7092493291d305114d7e08d833ca6bb130c418535b80ca0854078535986364ad29abc5f104854d5639f85c50e6d4d4e01d845109324d46038934fa49a026a9a6c21702e54d2e350869aa6931adc3995347a45e007c43651e18f1247829a2c6130c694d0e18e833aa5630194958534188b201f299fc0eb04754cf61879216a67715c40cd533981d644fa99bc5f104814cd610c83e2a667169c3945331873a0c343cc87cd265e004c157532f873a07f40cb532d86360864951532b8432453a994c6190d354c9e28d91b2a64b178427a532387e210aa967c21500ca4b3a990c23101364c7e3b487b2a63b0dfc375514f8652453a98dc6130d354c663c1876aa62f1e640cc531584fa18c4375523d807603d491e5313868a0e82988c49901354c3e0c18f54a29304548a4530d8b4e) (q (ReplayFast.packedGroup 6 0x432c86b867b213d597e20a9480a1fb046c08b85f8a1e7184432d4eef82260cf2776c3bd05be45d244cd0f31dda226477750f3a1fa43cab2ec41508262e0a2c4c1370b11453e0318109229d55be027845d2add596e124831105114e2e084938aacb3094c13e56578a3a1642b2ac21302bd594e30e8036aca30fcc2498472ac9f1934ac4564d8d2252828c0c2592301592e09b858d236d48461049210ac9304bc917564795462acc1368aa4ac8b008caca564385720bdab20d1b12c7f0c6414c563d889e126402380fb09820fc4acd882724262074423841b0ab213d2b1dc087024a07ec8f2474f810e01840ff874f2b3558e61f884c126fe1dac909842aaabf1bec302955f0e09565e3219596ac6f16ac0f7561d837658723dfc76b0f7e09cab1ac1c9016558ce2888532ab470924ad15459a8b217a2b18c58b035558a60fa9628ac5f09e431d562d86ca5102b15c73f0c0158a608191daa6df1cfc9b7562787da17a443f8814ac4b1ba41c5562383ea58860909224ac3f080c912561d85a60262b0dc33107d907760ee8728ac33170c8db56178b86142ab0ac1bb01ee026ab09c5a90a81584602181b90299583e3c1879c9fe7010c07b8ff2ac1b1b9429f560b86d222a2b04c2d30139581e3088634ac0b16dc4068792a5e74bcc415560384920a22b00c06900ca1b942a955ff878606aaafec7f506c557ee9128793101a16f2afcc6e90aa557de07f83052beb20c48ed875b000a01ba87ec44d089643f2af9c24f0f9157c613683632a0e18ba907c30b241d57be2228ec4abdb146ca1b4ee3a97e540a00dc01b0b8a519a742cee3092e3a12af5c1a52bd30d441dc550daa1a48d287ac6d506bd43ce879845521e9579e415921322ca485c0069224abcb184431b55e38dca153aaf0c6770cea184431d51c9810e4722aefc6050c515776188927eabb71fb41b15319888e42f27f9c1bb26313cb6aed8ff303723cb2aedc1bb036a3c72aecc78902c9575e1d8835aabab146c98655d386d20c4490055d18d5202bc25d55cf87ea11ca8eec1fb23b957364578e8b8fda0d7273ece7d1d1a39ec0db8e8a9cfb39f473f81b91d4539f60dd81b51cf9572e136862ea633026c98c814c9d97248476555bf802e001c9d050b9883a20743ae49218896114485c49178eb6209421548d98d4e1ca2072c38d257d006eae5892101ca035c1218065004a006c46c89171f9605dcadf55cb9242039406b806304863ae448b88d8ab7f56fc7c2492192422362983c343260d57268cb83ecab8f0d0c89255c580d201942a755c3a2b650e2ae0d50706b924ae3779420924324ac49055bf82b624ae03480650a36153a490c92b0ab22482adec81d08353a6e767817d1d3556ee0ba8e9a9ebf56ec0bd81811ebd56ee7bc81771f8548ae915828e922f24ac1158916a8770f14a1d55b98e7a1c32adbc0e701ae0cf2adac59f0e5156ce3e495b1802e10caad7c6a70c7956b603480672b57184432f55a990da008414b55a78ec220ac225842b001201c21e7c1f7079d56968ea816aab470c143e447458e8a0a2aad0c3512b3f0f041dc559d8b3e07baacdc3f1088a10aaaccc2492b2f0c4c145559582b605542d4853a9f5713d47d58846ab27013cab75591804600a401780350a4214f2ac7c4bf092611cc20d958d903e20d2ac5d15f087d5626271843eab0f186434e55858ca252a2ac1c30901f2485a2c4c589236d56068d88296a25b0f0c896557f8ae6066a8ffc1fb23fd55f602e82030ef555ee292957988021baaabbc02102a955d62c5913aaae70c2c1475571840205b2ab7c10900f955b602c863aa47348e4384556baaca1baaab4c5f728ce4442ab3c3c503d64e4409491b6aacb137c34684010911554611b9550aac7229c448867c90cf22444334b1390ee1faa56bcad72ac6282c0a28b12aac705040a38a8695af291c56b8143191155860338299005a03c2aafc8af110a18a2aaec8610381556e28d86eaaab3014403f55578ce21c32aaac4132aa7181c31454f78da61b54a7b55518b4a17f28d2c5230b1e509c2a947f1881e18a2316c62d111218ac36886d90e0a46941b0462d8fe222d41b086d50e0914be36b852f0c59553e44e86c8aa9b1c9439181eb03d2015405a554b890212e2a98c6112a61552630982b30d2d551e453883d094150668c4888128320d7a93bd277112d5516356860b0cf9550e1e286a9015e0bea994c09301224ca2aa0c26529f71bcca7d553f9d7e42142239086aa7b41ec844867b212554ee440889eaa731844a9bc4390cbd54d637688c0aa67427c7a782cf215954c63338634aa5f1bfc3059124aa5b0f2439a552b879252baa94c4ed0d85549e30286ef2249549635f8732aa47024c047859f0b2554861858830aa3f024c04686a10971547620a8628aa37214c2995519811a00ac00e808f02b607b2a8bc5ab096d3dae7bc8f6b036e3bfaa7cc59929f1545637695138aae4efaa88c3c926a9543e1af950d8fea22e4381550b8d561cd2a84c6fd2235541e44487f0aa0b0d0c0a0835eaa070d0c1af55018dfa1c12a7fc343243d53f62d08540a84b5094389497b8dfa1bec4bd54fba2b248caa7cc093011e170c2c9495b868623e647c835e920711bc33e4855828a0d7c42a88ea91f31bcc8ac48eb8ab22386288853491ab235447c88e1028e23aa47cc1430282) (ReplayFast.packedGroup 6 0x5d5e1368362a83b507438951158f5e071216dd11505b55d562ab9753828e53daba8c05701655d3e1a19742ad3b089c8cc54f7a9ee5a72ba6c415028e5d2e462915906be214cba4c6db0a6d5d1e04a82fc96272c4c341574587920f9aba1c26506b95d062698488ae7f0f6439b573d8de64efab9dd41b0a715ce61fc84db09115cde3559562ae6b181cb99d15b0c55558e3039562ae63169c269853b0a3e1474247572f89a6142ab96c22704462a5ab68d6d10e055b9e5928d45044e5b9ab95c48f09a612eab94c22528b15aa6b548af4ae4f5c946b58567152d5c962b0856514e922b6456857caaf3137cabc848eae4750643a657218066123a9f9c5a727e55c7e37686ef19395c7639e8736ae37578431e571981da05cab8bc31705915bde07580ed2ded5c5608a807cae27155cb4c57118066008c0ad570f82760d7ab86c4ff01e15c2e0a2835eae0700a4b8157098dea1d0439457078a4a00da929d2530e055c1696485528e0f0514383570381d2123ab80c401091d5bfe1ec873aadfb1844331519da33a4c4a8cdc6f323354ee626f83232ded1b369dc86cd0d9e1a0cb7dc8670af94ee645f940b231e4ee2b7cd127276954b6355952cadef0b2401a848ea7831bec9e09544adeb155c2ad8d6eade7083cb78c12f03555a7638188af0fda2134b4e56ef8db614d2b76c1190a155bae331873b07b20a5ab74c525091d5736ae68708adcf0f241ec8ce92dcb1d54a8156e38ea61d34457918921eb43d438256e18aae4432b6fc4df2dbb55ec24756db8c0a5392b03c6652c0d5b6627986c2adaf0f24acf56d58c16502ab69c1730aa55b46aed88aead9f00dc1ac96cd8a4e1baab65c52702de154ab64d417115d5b1e2938138ad8b540ca1ed43d07d942fe85f8ece90f3463c43c4865a3122192b61c02304fd5b0621c9668ad7f0d0ca9756bd81d6090a286c5e90a1a1c22b5dc2530c7513f627e85f6ad7309dc31d56b7a3120d7ab5ac6ed0de2323ab59c20701e15ac68c49502a403017490056af8aaa155c6bb56ad8aaa155c6be56ab862e0cf2b54c22514d15a9e377969aad4b089c0df49ff845627fab51c259063e0b22b50c12902b95a7e1038240ad3b14d436d835ead37181ca0554258de2051ca12569991821c22b4bc5550aae31d2b4ac5570ab2292ab49c22728b13eae0808faaaacf1694ab3531f81ee4c7a3e7c1fd0f9d1dbe02f876e829f012c0a7564d89be59323a7c4cd0e9d5876081961cab4f0404ad3558f87e6563aac1c0852b05527602f949ca59703f496554978986525a94cc10125315a4610c944ea73b080c9ce53a5861a4e928a7c08d229d590e3519642ac23048cb085609808a5822abfc1ff2afd552e2ce954aad1b1be4aad549b807e526aa51c4cf29454c4607d9310a913046ca4445ed841a17b2a48c31b2921533e39f94cea5ab049496a539b80864e6a9a9c0fb26a50aae18682aa919b132c46648cb840a232a463c30f118d230e03088c2917b00ec45e567b84b659eab28c4bf2ca15a2e1099630ac2b010cb0a55d18b565742b44c31d227d55263519548aa3f168ca8f53e98b3e4fa29c0c12f27014cde106933685df043c177534782264d1a459c1131165226e07a889aad07190c49854078d3e501a2c4c2130b1150463a091468bff084c2ff44ad80aa12b28c2c68f2309500639e8734a23f0c7c88f53c38916122401a83ff28020b1a3a2c6430e894ee636b857c934b1c943918993834a251e2c889438dd20ef249ec08701124f1a49dc4e5123f0c8c07847e189de178a3ecc9132d1624f42d7891f0de6021c04580850fb21a8c9dc88a7117e20f48c793c3093e15ec4c9841513c25a0c4ea47d98fb224f42d7891f0de6021c04580852d1250444a388a7117e20f48c793c3093e15ec4c9841512865a0c4a047d9927a16bc48f808701162694351869f12761f643f0918f107e15ec9e189990b86264ab45d68d122524ee042808912765a2c4d053b3a7864ecc9dd568d927a5a344c9891f0de61c8c38b808b010a229c41e93db09395a3e38b8732ad1b247c9e1883d28455a2e13682da928f4ee44a3869f12994ee635386a313e9264e48f87230116021404489ed0d461a7c4a289e904da0b6c3ee87d90fc246248c7883f093e10544e889930a7e04ec1b14993810e022c287851d0afa276a49ec91f127a1bcc38b808b0112264c9dc86810d061aac36b87332d1616bc453912b107a27749e185c313d15a2e38b87330b5e1a9c453912b107a250c9e185c312894fae332870ca7af094414b49938de64f5a49ec6f301160224a07808b010a022488a82d90d824faa48fc6f3010a022448f86a70d4a24f44c989c5a22a0b624c9c3311325247e48f86f3010a02244e286a9128e445416c83311341247eb45890f0d52247ab45c089010a09b416d96898fc61bcc389568786a20e12b42c4e70c015a0e28e9436ad030c6414e414f8a62053ab3fc031003e09fa943d287000600449c7567d80620efc1db91b10786148c0d5567b86e60a6ab3cc251053559de1fd9366a7834f0438156758c261a7c31b5471a8e21a5aa3ac6c928ea1c22b39c0ff0e8959c63748388acdf4754038566d87e210bab35c10f016d4aee16692baab7f137c19186910d7d1d16adf8744aae7093cab956698a4617342a556678b9a4f9ab32c73f0e6d598e02c815cacc3)))) (q (q (ReplayFast.packedGroup 6 0x12be06a80df048612bab70c3c32d8a00dc0d097a697ef2fdc6dc56c586ae0d6401b4cab811e02340f64ca9995655146545669848607aab03d16d09165c642a955cb89e64422abcc1e903da4ede0858242a60f5cac25c5295862e0b0a88cc3230e69373e1a883d92f520e2a6e3c7170e6936ee1a896ff07b236ae1db91850dd5350e0a691d10461335e37496ff07b20edc1918cd699c722fc8c7911299af1ba439b83b70e2e5aea661c6d9068619f43568cda986b13bc93d4bf78de636445fb8d70984f04ecb5b47dd8a1e1b6c3ee4bf7914e11bc41e8be389da126a592c18d22252c8eba1863895ef063415086cc958b16a4935494b8d4a54c2420c6f70d4a44b23eed70f0a7d1ce6ba1863a8c5b0cc41e187dd1022440c16e82a1012a0edc0f783c9043a0faa205d7bd1082102c3168dc70e722b145fb81472eaa089c61c873d0e6e5cfc1e496e517c51ce6379873904da252c571c1472bf9252e1368af70de61d3445391890fbe5a6c8818ae305420d44b9f83d90e360eda39ccb231a86051c1989755044e5b146e78b2519c5102e42097bd0c5a36ac9f481b30de60e6423493070e722f8c61a894b129a309c1a185110e9a22fc8c4918f2d360d7c9da857704de09a409f81ff032e1e743a483ef0816123cbc084df0aae5efc61c4739a60e11a48b691190e7209b420a8cc319ae572cb4d83c90fea5c7445c96e11b7d330e13686f3252a1d342d591892d36330a39cc6f308d2350c6dd83310e3216ac245913109be0f2439c530786a25bfcb9f84df0e2a5ba4abc529584da0f0c379874d117e229c8c4918f0fbe4ed40c69115252a5a6c655529587864454198910305ba0a8404a83bd03da07ac37497049b770f0c3798dbb1a860cc43a688bf0ea646248c7880f276a063488a8ce306860d7c1f6813b043a07a288cd7c31b765e042ab85551b9e35d439e87372f7e56e41ed84df0cd21afa88ac35107b20ee26d5c3c3183a36ac696826d0de61d3445391890fbe5a6c8818ccf1b870a846dbc35107b20eda316cda5185e581c6e1826d223218b42988d97af3a530a592c73d2e7d2c7e2b08b178dfa5cf24d2c80f07d92106bde8469134a2c7c9db9739162e2c94baa88411b2e3512420c1472e7211a44208c391b2f5efc26f978d0911210611383312d8a210439e87372e7e0f2466183eb19ca20e440748419b2e36dc04b911510812c9658f93b708d22c5c5628af706624a54592873d0e6e5efcb9f83c907b6137cab2930715c54a5658584ef0aae51d26c2c2272f62071258bcc1d1b0a2c5c6968ce5044e0cc494a8840a76f1a949db86a51b8e5f345928c391a8a051c11383312dce5b1467483512dfe5cfc38d83b72a270c8cb5d4dc7983a2c5c69683312f8d2c7e6d28b1f028e371ca895307a60e1afc13286650c71544eb9c96692f1a12326e3c6f30d4a4edc6e594f72dea54c46e393ff8df648da6dbcc391b2e3396277809709392696bde83c319ca167c0d285910dca1ba48ba863b0d4a2692672c6f322da36dc9ff848b091a03bc26f803508025bacb7f97bf19ca30e46a283310e760f248984ce58de65f3ca8986fb0dfa3392be7cc1d1a5a3614be5c331295713bca1053ff8dee16ac1e186a50e524edc6db86f308d24ffc6df8db10e9a22fc8c4918f276a0634be594ab2f4e1b9c1a8863b2e9e33a29ffd3ff2f9b155cba2c6f32d314ffe3798c1d1a5a0cc43a99131113a0f2439d918d8d561b126dbc3c30de6024c2348da51b6e30bc69e8331117e1d4c8c7880f276a06349ff848b01de5d148c653ff8de61d4c407874d231234f41e185ab07da44c410e83c903d24ffc1dc57cb8dca1ba41ff9175091a5f26352863aaf8f089cbe2c6f32b915ef6bde942d8b3650b2be1c26d22b95f061698362ac0f30bc6e58dc31a7a1cf439b826d06625cfc1e4930719b94edeb0393b6af7f1cf439953b78e7a1cdc39983db276d5ef68b697bb8a36152aae5cd35184e36ec66b911b866209b49834e8ba23622bc36c8e8aa23309b488c95cb2b831b54ae0541d84da5072bdcc13b0a815ede11281beaf6b04eca0957b3a79e5a92bd8c6f3279d5ebe1368b36af5b30a4bac8cd8af57187437557a9a3020edabd3c3bd07720c8416156b78dda5adabd2c26d16695e8e37383b6af430d44b4656b7ae7a1d3436a96b6af3f08ac0c4579d8daa5732bcdc35107aa0eda9ffc13b27fd5e662cd851d2f2f016429f57958de65072bc9c6f506a21baab5dd6bb05855e46379875299971bcc665977917b55e3e1a883beaecb0cacbb2551baaa6222ea8d888a965b09b4596578d87fe152a8d6c5ab23595e2e8ad9552af1321d44165787828a14d2b5dc6172d755dfe3fa977eaf0b1bc48935783843a17e2bc0c51129895dfe36a835caefb0514a7b577b831a0eeabbcc26d2e695d861a083bca787306cbb08bda934b1c8c4d293c309be5a3abbbc3dd0e6d0eaeb3383ab0e6d5dd610e93d4aee70d0c37f86dcaee31bec624576f8e0a1c2437d976d8aae325a8cfc3c9233d541ea838362aed7163437554c58de25312bb4ccdf2eb230c2bb3c32b22615d9610e83ecaec710e42a54a45844e088c52257618dfe5d7e3779236aebb1ccc355867caeb71bec382575984da5a6e1a1835ca90314c4a40565f882a1bc4462874d2d3620fc440849f05a2597a4c9c59f0786264aafed5fd0e25) (q (ReplayFast.packedGroup 6 0x15e42d78d3d06625bfc16c86ab092a1b1a28ad7d10cce10e432f854b2302250a208cac50366104428a862d174e11bcba285650de61d348c483990e86250449f8bdb06861bf4b4d88f90092214436b85170a32502c0a6824b25ed2146379874d23125a6c0248343118a21a4ae3860f0a251d0e379874d1162540423797450de6229c3ab897112e632943a1912b0bb644223a1c5650de61d4c407874d2312231443486d70db6502c47c835d054609ac16687430bba0fb23a1c57b0aee048c28b92f88c5b104456286f3078644546db818d0542224cbe745338c22199ca9b451588222b143798c0b0ea6203c68f833114f6127e11583ec88232b143798441078606cc312839913a2273c60b8da51b0211bc462874d107e21a48c4841119920d0c37e835f06ba09ac13385130dae145c28c940b0e860b4440d841f093d144e8958887222607fc30681231981104688a8db7031a0a845ee4405804e101456296970c5a144c28a8c8318ea323c64a8c9f0a2211bc2084515880a009c562862d0a265a5cb5a85150a6651ec6224533ad6a14cc428947b187d2146288840d082258cc237885329a2312a299d47b188114562028ac51695144eb4b8c7b18de311c64d8c8710f23242202c62d004e1012275c51108de1554208c40d09d614cc24d883d10a110161cc81b3158a101420886f312d61d4c462871310f620fc42987f512da35a466c8dbf13c627946148d8d0aaa103427594c50a7251642f1849b0a2614540a481f908da16fc4da887092db1bcc38987f5118a21a44298753101e06cc288896d163e5ab42aa912b18121774b0d8d1c963f144437983990a6a5e0409f8149081a101c65e89c1137e30246be912b222616cc0cb879d136b1d24133969a92db1bcc3a9889d1826354c88091091a4525ae3798557136a25ac3a988af221a155c3798cb3118a103442985330da65cf24b5c9b50a22155c37983990ea65e044628713162e22bc20b840d080e214c43487f512da25ac65d8bd70a6a444c895813f0b66065c3ce910b136f099c3a449b58aae1bcc4538b170eae2f6465784f32212328a43cc40d0dfa330a208cbf70de61c4c3fa88c510d221e42ad96f52f7a352c6b08c01136a26dc23783430dfa14449da88f906ba44ac89281230292099c0ff860d1981101656292370de6231441f8b1f19a2367c6af8db113ae307c4ec8d87068613ac237849b093a10442028cbf0ac61bcc38987f511f20d7413382d10d9a048c97b9610997f367c37988c51b0e36c4237883f093a025466883430e261fd4a2c821d2d3623e4168813b0d9a06340f24b1f963e1bcc3a988af197e1584a808cb0997f2c5c6588bdb09d632941989474963f32fc58f8d46a46f1bcc6d38cc919a71bf491b4cc3a7fa58ca660c1970f3e006243cc6f3118a214c58b8cc1196a493c669462d804e330c56296972d6a0d441e191151b6e0634a8985af10f246ac64a88c10c5946ae893948290f331dc6358c85191a21e46435175afa245d4bd3863b00421c8c9f4462d98f231b420691ab298a18b46494cc3804e330c56293bf0de60f0c88a8db7031a2314434887f29ba544c2d794831b1a35a427585550bc5544eb9f96ff0e2e544aa6ecd912f8e36e48898dcaa7d307a40f6810b01692fde6c88d711b9610345fb53bf8786367c6d88d8708de445457bcaf71b6d487e28891129987330c37997130de65f84b4c4cc3958a5f5a654c5450dd52f766c08d991b4a224e23786cc8c5b143c205c6f729b903a638987f506ba1b549df4027804e039e2e693e8804f1a94074962f10820f0c2d58ac52d7e4c1c04680a501ce36dcb00863b04ca45dc13c97d5031a067401383db01e213dc258846908162d5cbef8ba888171a9407485ab108258bcb5f9307011a039cb00863b04f2009c05283c322ee0674bea83db01e213dc258872d0e5e0d5c0e7818d1b6e252c1328ac50dda487c20588c12edd102e3768469071e0ce420596e10c5a155c29888bf11f221dc661462dab9a1c241a188af1162218c44993b5195218b45ee56e1a17a429c36090c2a43f5f7490f8b4aac030f0c3738617076e5b843979600a43f18ec13296fd243d03a62d580e92cce5afc1e186a52fa245dc31d57d9afb25ec2bf1c5572fc3156c2af8a72afaf5f5cb7456fd8daa52f2074c1a50d4a16ac07496fcafbf1bc43a688bf2312463c9da969b19b15f7637e86fb19995bf60d296bf0d4a5bf431a863d0c2e09e2b7ec1a52d7e06741e185ab10821a9433a95e104f25f5401a835704a20f6c39693072dfa029421e947eafb745b42a540ab8b561a9405584baad7f16ac352802301564c1a6e4c6f319be3724be396bf1b955f662ac855d1ae15f5e5d0856117095f5692a827906ae0edabe9ccdf0aaa32f2be8c6e70c2e5e9abe1d7c31a4d5f1e6dc85111b4d5a5eb4b8c75193615546475697af8e5a5c2b08c6aaf8f31bc2ad8c86af87158468857bd9992156c65a57b1953a29e42aa8a8cae070cc4a1054cd811a024c06a80e3299946b6b6283b6857704648d640e981ae03a4b81850b0961039eb5d80e705765b82b17c03500461854b17579d83de0254aa3572b89de13cc634487988de13ac43c571989165c3e26e84df2f7d21e62f188790af55c1627786c2add7324463d911319315ba63769698adcf0ee41dd80912d895b9604780910775) (ReplayFast.packedGroup 6 0xd0c37e875327862c5c89287f90ac2143c1b68bfd02c21de2885cd8d0dde316ca0e8ca49cdf15e436987049c9716bc355873a9b631bbc3228c1f1b625de46474dc98542440a6dfc8930fd536ee20a84131a9536be96e88829b2b0d0cbdc88f89b1f0d44bd4968694f71bbc16e9562911b22344428817113a29ec1f34d8d8dde51e26c0c3432e15339e0c681e899b311bcb2f4cd789de5162543cc89150e08acbe24cc38ab205143a688f9109e5bba612c1452bf90b7623483310dde1c4c3f182dd012a440c33d8c25127d3306198849e938b02544e24cbf8ea632ee407961a9967181c33f4ca3a9aa1f8c44649c586622712640c22b2b9131e63798b1e98cb1bcc1368c4b8e9a46244408c4986ba1b643154c418456589a61bd2970d9130bea9d86c893ef1d4c1e4889d13ed309627384b2982304440f74c0f86465002605c8a70c0e538a592cb251a592fde39e940117e3139439b4bdd804200c40ad44f789ee5c325ebc26d29e52f4e377978a979b11bc24d4bb98de21d344409554972f1054aa94b7f828a256a51cc22b14712cf608880808c8b1cf437a864528d12c966948c5b17e22c8e377977893c71bbcb9a4841882a546a36ec05502b516ce1939580804f039c01341978cd656e2013c19710821cf401344eb8ac6357a0cbcac50dba065c2758c99192231ec64385110de22f3c39e8c5f0662278a275c4eb19022f4c6468c6509de0cc4378942089d75c642758c8518b62f2c63b833108de13bc2d98e6f1c96529c08d928089d71cf437884eb18f22f3462e84ef127e1ab49f58c9289d71bc42758c5917922c7e3a9889d066244c453dc3c913ef4634a0044eb8a221bc439e84ef09d629ec4fb9433178d29ee39e943318ad27de49f912b13df1aac2d797be93c71d4c895880f0b5e534c1f349cf8662273a4e8c119048603b428449cf927e44c44dbc6ab079250024dac33116e925fe23491b892fb0cc45bb497189ba122a4b6c5250dd525ae269848a9287473c41349418662228249fc33129ad224e8c78578911f13bc2f346dd81ce1b72443ca83093e0cc460a47f788de444c2bd86d70b5e19f435597be8dbb065c36e873d108256e433586650de6221c3a9889d1126223c69987f71a25223e44784ef0d8644243568c2491271bcc45f887711262dcc237954516f9224e45f88770ea62274447846f09de55148848b3a911f223c5fd87f7181d223e19891090d8a13cc3568d4e910f1bcc5bf8753113a221c27791091679221e60895cb1aa121461a097428fef1ab4b6c470786621b1236ec1972b721cf442086f30cd619945dc8b970c1e1d4c44e94210d8a13b43568d6c8c8b1cf41e1835107b2373c6db973f28024614654460f966e0cc45bc4515828a23e2202c5230dd50dbe26e8488832f039c013c027158a065cb5a836f080a31e2203c8b5111e1912202cc91179a5f2c62e436f958a065c1b780271906326cb5a8c672f962f521b7c027032e2b14b5a840506de2b1420385b30c1e449c1e1846f0aae14449da8577031a16bc88a93c10a2a51ec624460f8aae51ec3838c408b6731dc5e597cb18b5146627791088a271844289441f8b5e5d72203cac5191a155ca3d870718950dbe56283c3190e144464c8c7b08de231445f912b10d221dc2d796eb031a5f4488a860f0dba145464b42d9828a23aa0cbc027080a0b640cb8bb285470c9c14b41978de60f0c462883f10d2107c288819706de101c2ac8519173a444c237912b031a16bc2ed849b093a14c428a895b17ca105c23786f30e9a46241518ce706925b5416883608a3344540c691131501101e562841f032e0dbc28886f3118a21a41e18d9129ba44ac0c685af222a14546e4436f9b9615645504197883e144437988c510d2214c1e197810a6a04ec09f814917821464383836f032e304c5f29113225654bc0c685af0a2a30da0cbc6f3118a21a4288836f0e9a46241e181b307320a8ca9787f72226101c895818d010e16bc2d981970f3a214433395ad2a621c5c39187330e6e07a40f686bb0d7a0f749d6485193ee26d23fbcd950c22199c59142a38a22231443483c303660e64662897d12fe444c203846f225606342d785b30a2a065c673879d2daa0a8c3a4436f86820d0c1b78b251989146628886f3158a1d348c488c510d206cc1cc8d9113e227bc61894dd080e44ac0c681ff06de065c1a0835d136e1e7220fcac50de6231441f8441078618949df8da719a236c44eb8c1f13b2361c1a1846f09de126c24e80470fee1b5c28b85192816107c15191788fef36c44628869222644aca97818d0b5e14546d742d985b21fdcbe6885090f31c5c31e487184a64a52428cac5173d1fde5628d99151e10462af977c85b3009c20284112f9a0b623a1c6110c711c1e1e186f7222a06344628869290616bc66b8dba86df0f0c8ba42d985b2144437983c3118a22fc4348877172e11bc89591130b5e0634be891150c1e1b741b785151859183e36886fd0df619f466d86ab0cce144e21c865a86df1bcc46288690a22444c043818d225616bc237874d231222fc3fb83c303660e6438392d50dba1d0c1a1912506ba23e41b7860f04d6017c28947438a2a336a36ec60b2daa1b74150976085b31bcc6c788c5114e1d3443487df0eae22c416c950119b918b62d7873685b330bc28883c3222a36dc0c682a1276a))) (q (ReplayFast.packedGroup 6 0x50c29a91952351572e18e948cab8f1a5cae0d11f0cc53d0e047808d1e8556ee0468093097156b6a139367096155560b7854f286a1532a9bc16f071154be96d96cc9b7b023c04680d501be36f2a8dc6e9070d4bd697a879caa27042405a51b98f361d72658ccb12371542606d96bca9e7081c8db54e383de07ac094945ea9bb0d548db42d7854a0b5a7afc5c127cd3a3e7af8eaf2b763a3aa6bc51f0a7d427628d93f2a0e70a84989506d811e02441de4f478e3607ba7a1c0d501be59a279bcf37213a3d1c16890729e6f3cdc16682d31e853cde79b82cf20d953561cb8384a9a74b6c20249478346251aa68c317063a1a5a988c04726214f0e12982c6a75708448db4fcb80624eaa7b2c48709ba154275cceb919fa156c6854eb98aae4f0a750cea11f0a3a540bd8f6494bb155c52e4ea182ee3a840c08fca82ef05d40bb8eb8a9070c841644c9f993e2f52a40c67b055951ee1ff848699635ef42b08cb08eab1d541ae4d278dd21b9c69354758de65ad2a33c32505314966091932f24b24e92a1ac4e1087d50761ce8a14a1eb167c29581a321ea0dbc2ca50f58b3e43d42c884890346457a0cfc19f0b2132c66588cb50aae32f2880d1011721502e96d86eaa7fb00f403853e5868a52ba9e1c56119f14efe09986eaa5f30dd42a74c9f98aa0a9464f4bfd9802155c5fe52db86a64b6a97bcc091862155460f52dd8a4643d296dc355006d4b561938298a52f4a5c53785651aad4a5e2af855714e54a5602f95f6a2334464abc44ebafb25ec42758da6a50f149c1aa86eaa50316a4290803702a214fa927c0af2a2d48de3748384a3735f4c668518da31a347469785551a7d4636be1855b0aae34528bcc061250d45d62d29708a24f04ac96d512581ba03b4121511b8b5612ea88cc20d03d144362d59382a1eb167c2c74e4d8a4a100a6dec24303c9086e0b8821a9b63093c3e74d959c9a50824a3c52b0b21035e0b8855280530f1430986a305721a5c01481a50b3e251c39883ba805343d430986a305721a5c34d84df01ae121c31a8dbd005244ec04983c50d721ad46ca80a305f63bbca5380e51b61442e37988a0a1eb1bdc737c6a3078a392a06bc6130d460ae434d80930d2e0f1405785ab2d72550c23f82fd063a09d419e80d7022e00dc0d081ea9c9716949684dcf8f9a1ec22e3c5c70bf136f615c83c51b6d36c623086749b4b06341d8862d0af5365635c80f107ba06741dd4d8d8a521222520ca410ace31aa517cd8d0ab6157c5174d8d97fa159c5194d2d804e169493580270b4a0f0c2e2935528ce0f741ed95191a59129625287289a7b153c9a6854a8d070a8423486829a5b1cfc2d284f90bee18042e482369a4f100cb624ce98c0e19f266cc02719a70f649aa4c19882a3062665c6ab254d328e1368b3284731d042e2823926a9326623786ef2e6e4a9a11cc5a5282217ec11c946a9127224c45f4c8d8e821d6260ec3c307ba06741dc4c198826354a5ebc41508263522280c3db22320eda27cc50109f203c25e7c5a90a7d2a7e2d48d9490cf219c8894a9b92e2581a543c6ef17ad29ee33e88670af5221eae0862a86db1bac0b0c61b2ca5009e562802681d316bc9f2402781d205840138bb482c3058401380e906da19162ab96e886db30646948331150d05860748645004e36b40138645193a371437888c510a6039c6de82d9153d03a6443836d02c21bbc0748bcf0ea61d34457918921ea051451b40e982c2221c1b680e70dde0f0c60e8a7b193209b4074855f153529ee30386ef0ea61d34457918911023234648851114f654046234c1d82c230741e48d8c991b1bbc1369757290203a260ec6ef1a7a5de462f4a8ba47e13d2443c1611b4a305c1b683c31a4e321c1368887199236dc1508ca322050db607381610c8a36e4be3836d0c8a372c1e18c9b0c0e1bbc3a691892ed229ee88a8db7031a0a8446288bf10d221dc2bc8e4b0cfd0db60b086450dde0f6464d91592ed105861b68161138b155c3cac6ef2d310b76373865a82c30db407386ef0c8a05845ea8c290e9a213c16c8a3a82c33074322836d0dde05843ca874d109e0b7464f82d915410b7637788a70fbe1d348c48511078633644e2826d22060a846db8c8d0b560b724e2ccd906621bbc3a9880f0786320c1f685ab0dde2314434874d109e1d4c44e8511043a271429a813b1516442216ec6ef118a21a453d82dd0d5615dc2d7873a988721a4a1a479582c2191463386ef0e9a213c16c8a6a82c3191407386ef0786325469b8c430ea6373c3ca8a9502c205142ac979e983b191459f864506da0f641e180e707923072621c6ef192a4564bd64c1d8dde30746218c9f1a8a446c6744c438a221bbc6218331118a1d4c3a68cd910a621a4407918907d6087464685ab138a14d409d9421151707a42ef8a8a938b087446288690a2217742f094830aee24fc0c6867b138a07aa646cc832eb23312621c6ef2ef2319a60ed4791a6d2c968c79482962f20643b34a8b831a520a3fcc5d50e650db60738027078636c4377836d0ff25a642b28a32910f181ca8447f9964a1bbc3fc91151b6e063415088bf10ee221c3558cb3191a2a2c136856501d1221e37788c510d21d4c457880f0e7616bc73788868ff31fe46218ccb199d1fe63778cd286db0f241ec836d1a5a363460e436d8dde181c8858bcb17b6) (q (ReplayFast.packedGroup 6 0x1182a7fc6fd29fd2ed6bd78bb49c27209442b48d58dea23540c195c5072e384aae2c8d52c5e044404092b90dea57141cb8e5b1bda117422d8e592c7a395ab17c8d5030a1bd41cb8dd8ab8b1bd41cb8e5491ab235437a8a2891ab1be450e85571442571446a962eb10f129c08784d30a0d58be38f9355254e4dbca678329310e58bac4ec5af0a95626e0b8854ca39b4734314589986260c14729589784926256182828ab1271da4b0a5891904a206ac47c2012c41623608096e0b1172c840a38da69b8b36b4b578dc49b43156c6d058899ad65abc6ac4da18ac23682c43c6e1041a08242a64da39b4615945444a998aae157c54c4cab9632051456d48d582761c7c39086f919562352c42ca0f1632156459055c58dc25712bd8c32305ed5bee02597b094f729ec237911d0dae5bea53dc46f14f5620e1a282a5074d620632e8663087219dac3fc6a30c321a5ab78c5cd2de161f61da85ff1b5561ee30c86b50d2d61e61958cb2b0ef1be41e29372b0eb6034331587387fe161c2475871a24e00dac33c26d110d6196c32855b30cd4fe6a0b93f8b0df1bac331837da3620df2c36c2b522d161ae35594e8b0d31ad432d437d864a0df414b46378d4e18dac33c53b150954bea978036ab971394ae558658ab6146c54258638d6a5efac30c5d70e6d617e35a865cb0bb148ca3d585b8bbe08cac2cc05b01fe0c0c95558578e461c940f547e58fca4992c2ac6f90b361ca26a1c12103ea350ac29c5990b4a06aac25c7230e4e0beabf5c5a92fd556361f984752b1a1072a89c04f2a2536be2888607082a18a42378daeaed75dac1de583d8d460ae41dd83b70dce04d4b45869ab073612cc1c983cb0a30b4c00b80090f861da43de960904e6182420494e4b09f1a9431e584d825204b42c8584b837660f2c24c1bb036a3c523a2c4cf0e8942e602083f3092e42e4c23c0f500e561160fb81050ef92fc65f886beb0870c8c16458418bee04642fd583f8de21d4a7f8cff1037206d47954ff19e3606ec7f84f6f9e0a3dfc0db8f6eb07b3ca40da8f18b07711141f8824f099e5baac1cc1b91fd93f765de8b5704da2cfa3dfc04505a61efcb044fd1807e01c23f3c7b70fcd3a6e74d818702f63f7275ecfcb02a93a6674c81871fa13a6675e817d1d3160de8d88298b06b00c40aa583380760262c18d12702a960be8ab93a2b05b52b4160582b84b2193c14c58298b6e047cc13c57103556096a5691828fcb1f9419a51df860e477a7dcc1f71f71608e3b0885d0ad160861fa84c70859607e01d8070b03b03640768506b0370d2c1d15819842606a2c0bc089010e3c5a7a9c4c5099e3d4a920c1f524820592c0ac8230ee1604e029827f04f260463538634b01f0f1435191749a4f349c1db5305820a4c12c06c259063e0a5aabcd579041207a26e6c05102b5370608882429b5337046d485571b99602e9d8842d3013004400b87c8b00f146c2a6532588924c92c02d7f90c715e8e34f97a2a74f12049d358038b32170c2c85801864e0a72bffc55f29855ff68c591a89d17166cb3348879d161b444434e8b9d161c12bfdc6ef29861b44b9957f98dca16442ca840106dd5fde39985cd2feb137424357f38dd21532bf7d7ef146e155c51957f1983e30c42ac8a3aafdf15942af8c16afdb16dc0cc879b10dd54ee276840f0d8654ec31457eb8a4214eabf4c5270a9d09ae13592329967181c4448891196618aabedd1552fb550a62539428afcf1d0438657e58b9a4b72605c6ef18155f8632190c6ace70c14b3957df857a0ac40135205840e023c08c920483bb077c0ee57d98d520ce200cc3f3009a0062bebc54329595f560e781aaa4e3016c93849118122023417a8910afa700f409181b501fa06648dc8070afa3080cb1057cf899a566abe6c4c12b354a8608a806304324a82be5c091063e03c2be3c4c707ea10aabe2c12303e606629a8c453092e4d42130c2c50582098434a57c38bba07e496557c1825e5a2a3c0c03d0f015ef6101816caf630fc422297ad8a62106abd4c10f09a6129c0598023090d5e8e3098696acaf166cb2b4fd182f63f42316c3c90c595e7e07f8072aefb0b2c04c57798d4e54c2bb7c61927a15da68c581beaec3133c12496eaaebb11a434a57578d221222ba2c1472a055cf61a283a2ae77139c2304cb39966099415082f6a7970f049e557378df652f2b9ac6a72c1a18eab8fd3d105725e8a9e8c6a327a15c361c586e90a9d5c2e32c92d489fb168c27e561d808658729d2c1fd2749588e0ba9622a21b02bc88656ef8d525ae29dcc6912771453e10c914eac870f04b21560981f25822aa5c6a12a95522622b94888bdb042c2f6539b81ee4e6a9ecc73d27b13d7e2cc8f5e928f167c4a3567d8de65c7ab22c3ff2c894b0608792c0abcf0d5cb3e55d380be574a8fec05d23f94e560fb9394896b0174af344b3896a1c8c25956eb8c86482cacb56e188a2010403855a78f8e1d84037800705154e3e0bd95a7089645940b38015000a4e3ab6cc08723b95b5602991a2a87b50f491a56bd8ea61d3440791892f820fb2b5ac6f12e755ab63778752acd317142fc53d9a7b21ccab2fc05100f9594e35e8734ac67051c91a562f823248c2b13d1a92c23462c91a56078e6a0c8c28083bb026a06aa1f5c33107d558061a2950f8282543aafbd3552b9b0f248cc51958a22) (ReplayFast.packedGroup 6 0x3bc41c18f00b253092c185828aa417046c78484c1098664a47824fd1822639ec08b8ef502363c2407980db24163be47e8997b0531498e8ea92629fa303cc0898e7b02363c2408b8ef524163be406d997d1e0a3f4414c597d822e3bd40898e7b02363c24079938e9fa303cc0898e7b02363c2408b8ef524163be401a817b03ea03746f3843f0882488c7858fd11e1a17843ad82450b7965ee6f384c109863c149118f0ca41702240bd81f5061645acaee84c3098a3c049058f0cb2f305eccbbc1731de165d618182cd25b2492a9c4c20303fe07e47788ef327123bd2cb9d939220a65c63278f0eb2df3c24c89c4571e1d643e32b86eaa5c319e4164513586260454970996f1e0a1354c8799710c7e44d4c898f0eb21f018c3e187c724361ef48b2816b244a0da4002812528963c0404792ad0422515c77b80f11df60c6cc878efcb2e356649568ef6b2df0c4c321996f32236444781596f905620b48b291cb244a65b6009828aa5c3110422c8f051e060fc426799112dd620ac00992e0b2d7116c040596988b61944a21843eb2cf007404980d51e0e3c3c03e845d1e12116cc6a8f04b2cb018c08980f0b2c70e640d981a8b2c307dc1838830b2bf3bcc1cc81a8b2bb02241869216a51b0c141858efd251a3beacadc2011dfe0dec77858d5b2826352caccf0d32af1b0490558d5a8fa041425f8f0b264a6354423582b86020c0c18283091df63be4c158f10b2ab1b0477e5953859a3beaca8c4c51e216536ca68021329e01f2ca6c0dd329a653e22d8f0eb29b00d421f994b8ca23c3a950c4cd25423c32b1dd9451df20c1408880611e163c0c1f892a92296020477b803908ba092478484c1020e5f34b1d8827105a3bcc90d87bd23960a241b283691e02643ca208efab28b491478883270c9e0a64010914aa48b1aacca28ef1248a652c77e52459e06133c785959b105a472c9108ef7248a3be4189864304920a3c1b491bf1e01652e088808108ba65263608f08b28b0444ca299479e12117404059459e22044410493471dfa452c00e88c701de44fa463c063250a4a2477c88c71df5650e0808072b2831124785593f86f63bfac9ec4cf086164ee9eb8ef6b0e71374c39593986ee3bfaaf9c0892be564de77d94411de564d69048f0eb267190c2679213245210b4c98c0172b2d64be083831308961d12950c4c709823c1c7848093254164b62c5916cb24707d4c91592b9de264a62a48f0cb24f592477f59259dea04740fb932b1e01648e2a48ef0a4ff3bc4a39927eb24307c410e81f503e63bc4779812f0b165f048db991f878658dac8ecf531dfd646e1f28f00b233484c2185917842a05cc00f8f0b089211347848e7b22923c3ac8ace7b252711347854f53a5263bd40f3812f1ea63bcc77e81ff03fa3c34780946b0e62518c9a3c6c11e214a4e0f993811de5482e3988f109ea74e0477981f303fa3bd4780811728d5231e78798e908823c0c22d845d1e0a3d4c32183f124163c0c08980890626017c32188c7099e0fc41b292691dea3bfc9a38f010102110422e842d25263c22c89c0232291644632183f1099e10cac87c24b059a09c4925990d8ffe5cf2c85c3a9078a460abf1c3c5014607ba76dd7e31db6112c87357e38886111c77444eb89d64a5e94b97e330cb159c2b08a84b0731584c324a05940a28242ab8a0eafe334e42ab8d28afdf30b42ab8c1a9ed760e47b552238a8646c27e1d0491d5e05fc7e14f5d82fe06140c38f5c9a5f03f49114b1587822c5255fcd2f15f2051c6334ab9afde5fc2519d2db070d28ae5158a33157e051455c4a338282050c5e54a2b946627f40a38a2a833f167c0cf59098b5612c2c83d47d1f456416c828fa9092e3c22c82c49909263c1ac81c39d055d4abe37b92aeb203008c21f58ff83ea05aaa65c0f5299537b637a83971bd9057602a815cb1fb211441984749bfb1bd41cb8dfcb1f7284c50e814713f563e61cb8386b1ef1bd41c78e5aa2d3476c25a801508552c568b48211076d28365068b15028a2b62c7ac2130b0206b2c77d8f131dd63ce1329642b1e363c41158225155163c65bc8223156163be5108a17044e27eac76c135035163ae298844514dd2cb65a28b2d16f563a60898080ae93051cba488f8b1cf089c8d4576787925d9a2f4c4ef0bd163960a388f8ab771a94add58e38446638646287ad037d637e0a096b6ab77169cadd58db8662636ac6ec34510a9636e37695c8b1b3023404892d69f130b441678f88aac71bbcab1512f8d5244baac3c0930122561ac6bd69d1219635690997c6b1a71a94add58d186a241b27b7c091011e0d448b44f2d9e5a3dbaaf2d3d72bc9633e048808f07b25e3ac66c1b704616116909842ca52720bcc2251c78122023c8e348c391864a4cabf58698c3261a2c65c5230b2d6326a139367096d631e01a803306b563163528634b1871844c3a58c18b4e5834be458bf814e0f0435482ff023612eac5ec61300660ae41ac93d1263645a426f81a7090d62ee048809326355ae635396b8b1730ae41e09643316f0bf4c5ac10d016562ce30b82752f915cc6ae89731221962c61da86eab15f173439958ad869204f41af58ab8dda2282c51cde1314639cac54c2e30f81629e926889ab143628464758a588a23992c51c44b1cd5628620a8c82b13f040407f8e4eac5f04840b455c58a92))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0a19bc4551e15096eb708f0283e33c2c12d8ef90f663c240f884c31e1a086478082171de20da41068ef50426512c8fa85e102fa63fc92041f18f663c240f892011dea0cdc780821504220864778944b1e1a5ef478592250f262034a4b43378f663c248fa83372c9a480477a825b1df2017c0f8831125561edcb378ef1042e3c342ef98ff0e9e08d2c7fc0d901d60f94ccf474f842e1d3c786566f84b63be43d98f0923ea0c44b0b564d8f663c248fa825b1df2021c0638ef3041e084477896171e0148063d98f0923ea096c77c81f1167a0824103820b1cf63bc4779944b1e02021c1888369332a47f28fac101020a480242fcb3d1de90cde31f885f1e0a0cdc73d994f10be3c1407680d9087e4756011807c866f47d412d8ef906220a1c780990323aa0cda8facf03008247d242fc25b1df2217c77882151e020c440f8820f1de6021c3d98f0904123bd408282171e1a017c26092ab10e656a62ef85bca2d7110c991485f9e161ecc78484c104b63be442f8ef5167a081c1058e7b1de63c0408088c890bf1ecc78484490982096c77c805f03e204142f0817d22d61e4c901882f10be10aca51856d0022485c18298aa8f671ecc787516b82fa096c77c98ff22d659323d9c7b31cf6117406c80808f671ecc780820b042a084477a8ef1289656a48b28166ab533c3c3d98f0104323c34c8182151de20844a25820b1dea03f4b3799471e0a56a4779808704b63be402f81f10ec2499477b99a1255556a626884c91e2256a478359a184b63be4075830b060a6682ca3c7b31e020844779808704163bd407e82191e1a0854778944b3206096c77c81f101d61334b0f929523ba459477e830b0ec23bec932937b1ded59be2208f03008259bcb0f47b381d61ecccd355a987f2593a3d9d995334a3bc41048ef501fa085c78681f107ca1ecc11a85dd1e151ececd28ef104123bd407e820f1de6021c10b8f0d04b63be4188805f03e21ecc3d8921b1062651c2668f112b523c12cd2d99504b63be41b481f102d61e448e599a4b34f4d7c77e59a584b63be41b481f101d65774b2d928f01fe3bdccd0cefb1dfa4dee16f937aa3ab475403b59038416085477a817b1de147d6cca825b1df2017c0f891f5010e3bcc107821132056646a5682c8b28f030c068825b1df207c42688f0d042e0864c81d27f1e0159361b48f00a6770b242478399267556a606180d104b63be40f880ed0b5e132478383f924fe083c77994a12c9a19e477d824f3205526608180ff24033bd459e8e7aa2d707c410a8211328e3bc219bc20b042a084477a99911de1096e12d83371cf664fcad44337b32a1ddc12d82091dea03f41078ef3042a3c0406c80eb00de1d6c3b187cd0fd245ac14b980d048e094477d8ef725760aac19b8efca2d764fc12d477780823c0a12dcef104b63c449008e7b293266548b58776a403664c9008f0eb29b64e47805201ab520d9412d8f111de20364075994d1e0a480431f8299004200d4cd0807cb29b03acca6999d8ca20a62a4ccef103e203ac73d99950eee03f4785949922ca1d8403b806f089a00fc7878f052b0a3bda12dc25b3339664e77892a5967a5ef477a425b81b20084436825b1cf63bc40bd92a484b7094412c8efb04b6036477a820704163bcc1df8f01073a1e34a0ecefb1dee3bf417a82cd16551dde77a820b1e02083478682071de65074cce8f1109a20c543bb80ff3325507677a820b1e02081c779825b04b2507477d5947a8964892ad4c0d901d656a2bdec17d1e15480606c8f0306ca2cf477a9947099e0fc40828443240210b4780882b042208648b2944b2f7a3c32cd1c4cf1e21668659e8ef532d211747858f031e0a3c24c7f91672f99667e19e8efcb33b03acccdd97105314a9673d81f104a23bdc01f999b1e02082c10a82111dea3bc4a2580fd2549666e12c8efb04b60f24ccd8ef5040e3bcca0ec3bf2839666e12c8efb1cf6094477b803f01fa01bc3b187e92576664a3a7cf0b01b203accca8e7b167a3bd4436817d00423bc477f874f1df20dec14b474f9e16665473d8b3d1dea05f4778820f1de60364188874f1e1d666697997ceb32f21cc415474f830e39ec781808108b611747828f09020a1d3accacf0b28e6061c1048ef4a2d70d94c068efb061e0224075829704a23bdc12e8021053a1aac0f880d922d601f4ca684411e0a133c8b481051e12117432d516b9cf645ac78784cf0ca23c12cc9d2611df948060f88315099e12d4900808900223bec219863f2971664690c8ef2b31f499477b598db01a022477d598b85be0cea3bbc125010e07c40758776b3130d9414b5987820249c27e8c30f1e220c0c77e99711fa1661618383151dfa3c4408d84d92509660631f9272b28b603477d563b822e4ac2934c4bf248b0fcc23a51458982211c909959a967b3c3c59e8f05248a3c44cc08f0b24d213342608f0d1e1211748a252699e06651477c982b2b3658ec4168ef1239649a41b292a92c063bda59ec45b1679660e1fd843eb3035a2477e597f8652593c271802f01e165f61ce819aac2f080402e83692456485c8fd922900260a3a915c00d001e48aa8ffc30106320c6c77c8f01049e0da4147878f23fd170678880ef01b6131426784d109963c247828f0d1e0e10ec21c85c10c32585ca3845c1887245b42e09142b2f70bd41668b2e8707) (ReplayFast.packedGroup 6 0x7f47768ef9026204cccbf937710121e7c1e4811f006237946f38db125c23bec1ce93a50dd6066c1b583670c0615d26d8c05f1bce19e4375868f1b6166663e99497025e3bcc7768ef9006604c4099997f26ee1e7c1e4811f0062379c78699991e0e55fc1ce8efb328e4b82ccccef3331e665e2478489332b16742c8598f80be19e43488db19b623beacbfcde732fe3c342648f07330b6494375597f9bce15247829985098e3c1a9bbc7d3292e04bc77981fd1dda3be402f8087026604c41d48033255665fc7869377098215247825377806604c409987d3025e3bcc0fe808707523bb477c805f292e4aac25e87c7079200c46f393771e0a131c78399850c7e483c77d869125c1661635f99818d1a1baa9bbcde726ed65fe6f384c3099a3c149bbd37732de5622a4bc025005607c407991f501e2136478447d3825e3bcc7768ef9004a00ac0f88f110fa603cc8fa80f11e12135426b84d31e0a3c347838573292d529633c92e11df5525ea52999711951f4e788812f1de607f47768ef900be021c1d487d3329a4aac90b88732426525cc888f04a92f04bc77981fd0066009401581f10a923c3478588cb292e15c42b98f091e0e4d9c27b913a8fa73c440978ef303fa0f247768ef900be021c09981310752047c01980311bce1bac30c92e11df6093c1ce87d3055e19ec783994d25561e7c0cd857122aa1ceaca6c131025e13442678f0d22e63c123e9c0870752047c3e9921b0f3e1dd40cd84cf099615c4782916d1e0d4b86164959f05853bb6c9f8eeca51b11e41cc92e0a373379c37591818c963c3a776c031052d0ea61d4830100620a5c1d48eed1e220c54ca64eed87520c04018999a90bf195437547a3ab3e46041df43a981820c0408f8033003e009401581f11df20c4c188830506163c447808efd1df61e8ca4899651dea39ec42f83992d8a0ecc1d48ef3251a3bb477b87310d7e3c34cbf81330a563bc4247817b1e0e49948dc957eb2ff379ccb8d4ed1e1d4a3677c830b1df6217c019802b004a007c1898f110062379c34796ce90bf3be40f8830106223c041858efb06263c440188de705921a3c94383e28f473be41898f1109be3c1c2718f0507ea13947868025251a3c241858efb060a3bf41888f0101a2033406580c70602047c01886b705860b2416f839907663bdc77982490ae655fc3ce87a30e92203401f85bb1cf6177c42f528d86263c440f884d92519651e34786eab24f21cc2df592589be1a34a505923840a3d4c1bc8f00b23711042ed84c323ea212c40684f5092244ec2b899030b6d5b8678196e11cf5640e10181ff040a3bc477999271e015b862ed84c323ea5b843ad8765048a212c7708491227615c42da58ff80b6176c26191f51062210c77096d9092244ec2b880d2b08b379c9118f0d04ba3c2c2ed8f1104b23bec01a8021308a10fc2208f0331fa515429191b0b1fb13142738f07320a5b6433d83f331f961167888efb01ba136c21b8f070d3a19ecc22807d1cf561162ed8455254e35ba931c4c5099e132c7848f051e0e024c45548079dea07d41b280f301aa3bf419381f100d605ec08e8eff06ee3c04cc283e507a23c3c403864f0ebe52a4cc748a384021d7c02e91f532ba3bec3ad800d10620c4477c997129710cde100817b000a498c8fa833700e10016100805d23ea000c0048005007e059477b8793240652d4417863f11463c1432c8f112c33131418a9216a6c33c0410281f71e1a3bd408b9360a93b017c77d80891e021d6c3af8831293a3c3477f93619e02080477881fd1de604bc0fb8ef503e23d4c9b083750486072c1db9618a6f70c5c9bd583b8bbe07e478284c133323c2ab9dcf031e0a0fc42608061012611048fa81f109ba60ec78898ff1dea5cec031811332ca4a14944831b1df23bec780864303ee6114cae58ff89ce2cf4230583b89ba139c0f8831d32ca1182c14c80d105e3c0cc1497cd1e094efe1aa93beb05311042f091f530523c3426181f92cdf13d4248966f227560a678793470882178410e91f509ce01a4195845b1cf6047478181872dc21d843b287b710965b6404999252656646c11a56d9a3ea139c7839905097e13d2ae9c4e303e20c74cb2801d11663c3a3b9c08b098647d459e8ef500c607c40be95d31e021dcc77e811332fe3c3a3b9c17d00be022c0fc84c30bc247d40f883050ee61df48ee91db03662034c148ef2acdf15c42db564d88ba046c0405231863a48c2a40c0fd030e01c2a27cef9227e0c5c77d983b1e0520a6414820503f23c048df8ef49053112c8fa84cf00c20c3c04488310eb6513c41486431df252d49bc8ef69053022418784cf00c247d4414544f80c247d43be882f3301512e18794808f9f1f3c91dd23b1df11f3e31f84c123ea01840f886431e22139418e86bf0e6219e478095b7251203c477d808f049e1f3c77944b5896a10aa920c11501011d3e3a780231e1e45244d5c02311663bf4c158b3d1dea040c1fc8f0701163c0c78484b3320a12fc78585e1089e13d44d58843324620c23a7d4350e9e44d6ca58ef88e9f13842a48ef10a8650d431f81f11bce1d3c784913523ea3c3c32691631e220c4cb6c96171de6513c78051358e9e3c242629134a4031cc4780474f8a921d3c89acf112c9e3c3a3d9d1cb2ae51d3e59e8ef51de207d489a41f183e21ecc7848f0b089e)) (q (ReplayFast.packedGroup 6 0x1f4a8a4d1731cf61f548b287610f22472c22083a91dda452477e80c30f1d45ce3ea87931096110459e84591dea3c247818f0b0bc25b64c148efd0f1e574cca8514984fa3c3c22b947304b63c226d8cdb100e53bb6bcf8db1800e0a223eac27d1de21f540fa8ef5167a39ec0b4c27d1de2047ca3981688fab09f4778811f02d91e3e13e8ef100ba0ea408f80330faa0c6418d83171df23c0477d82010112483490b91f51e12644c21f863f2ae21e3cab947d584fa3bc41d4811f0066009401581f11bce03c4cb280f3022e39ec77a817b03ea05948fe9165010e000c3b08ef300e204d409b879e8fa7498c788865905311e8618c8031331110b61d4811f006247ec214c36505350dae1aa96c686cf1e74914824f06d20a2213ec3a9023e00cc6f3812f026204cc779808706ce0dac2168f11063a0ca419183271dfa3c0477d8ef929320e7402f827d1e0a152478699851e0e55fc26491e684fb0d9c2168f11064e3be41918efb049e007c18e8f0f025e3bcc1948f01073a04c41df836b0266047c0188de7283a09f40cd87a10faa0aac165931484fb007c1b380db085a3c441938ef9063a3bf41918efb0fa6093c1d4828b10da39ec02f949906d604bc779808704fa1d743ba84290eee5e7a13ec57106ce10b4788831d065204c40978323077e3bcc7808efb073a007c06d83271df2507412783a910da39ec07780330062486c40e82ab055e0b2c33c827d091e18947838f0307ea11bc223804108391f4e1b3842d1e220c9c77c805f025e3bcc1948f0106463bec1ce824f063a3bf4a4c836b01de021c1d4811f00661f0c914921b0f36485c157819b098e19e43e9442d9b621f0c1b3842d1dfa0c6477c83171df6093c77695971e093bb61b3842d1dfa04bc18d81310d5645cc39d4db1825e3bcc1b3842d1dfa0c6c78083171df60e7418c8ef9049e0dac07783a9023e00cc90d879b055e066c33c867b0fa715c42478f06885b10b477c8eff026204cc018837b23720a6a216d49906d60d9c077812f1de6021c019842d1e1a13443e98e7b1b623c14776863f1ea7653c21f4eed9b623c14a4c80db2b463bdcca792ac9b63526432195a31dee1b04c9a8f088fa70dac02f812f1de6021c1d4921724261dec8e587d31e0a190c43ad5b12b2d1f4e1b5812f1de6021c1d4836701de04cc09880331bce19843cfc44122c63c3a330c77724e110b6ca69499003e10b473d86c11e1e4524784442d86d6017c0978ef3010e0ea490b85491e0a4a4cc99436b86ce036c0978ef30752009401580bf03fe07cc0fe8f0d1dea3c049958b3d064a3c4473d8ef90a923c14949874486cf00ac01281f106d603c41b38ef528c610b4788963b32a90d9e2168f11329a04bc77981f30cc20d9c783842d1e2200ac01281f106d603c40798eed1df2017c04383a9023e00cc01892ab0ef61e7c43a95f30d663bec33c933a8cc31984782836b025e3bcc0438131075200cc31f843f1e1e45cc220845708b63c2c7868f031e1263fc73d4661885a3c44015802503e20dac07880f31dda3be40978ef3010e0ea432184cf1b623bd40f993b12b650d9e2168f11005600940f8836b01e203cc1b38f011dda3be40978ef30752132c3308f050c8636c477a81f30fa536c60798b3d28c665043a28e7a8cc310b478884cb005600940f8836b01e203cc7768ef900be04bc779808702620ea48b98f0d03fe19823e9c08723ee602c1b299168cc315ccc9392aa885b00cc097813102660dac015802503e203c46f38eed1df23c3ca76997f01e60d9c780805f1de6021c1d486eb0e623c340ff92ab10e610b4783868d332d11e61bc8efe885b07fc2b985be86d73bb477c866106d63bec0978ef3026610b478284e109b6138c78685971e0e3c440ff85730cf611e45d8442d8fa63c247768ef90cc20dac77d84bd00be04bc7798087075210b478884e509be3c3478381ff32824a72216c24f097a04bc77983a92b2e190c3e595f3105e07fc2168f0d07ea137478347d38cc20dac77d84bd01ba0d9c7808eed1df204bc77983a90056135496784d71e0a3c44786864303fe57ca330ceed025e04cc8fa94971e123c4426a84d709a63c142cb86611cf603fc07e8efd1dea513c78546619de647d478484d31e0e135c786857309aa3c4459e8ef502063bf43e9964d0cc11f4e77c91f51e1213547828643175d0dae1b38f0106d63bfc1bc8f5286d712f47768ef900be04bc779808707524aac3bd92170efa1e7c8e59213106e0dac78887d309b6134c7828f090c8664c4216c4bd328210b23e9c12f1de6021c1d484bd1dda3be402f92ab0f3e1df441b836b1e22485c90980dd023e007c0188f0708f20b241cc957f1e1a138426b8f051e12190c1fa9275085a39ec220807c88f33c1c78884bd010e0ea402f877d106e485c909867908f215cc78684e109ae3c14784864307ea10b4276847488f312f423c83f31e050dae25e811f0062138c27284df1e0a3c3478385732afe0fd494643679dda3be402f812f1de6021c09883a9023e00c41e481fd0fa6525c9bb879f06ce12f427184e509be1df47828f0d1e0e20dc2b9957f07ea0e74a52847886cf1f4c09981311bce65c49bb879f0fa6525c0978ef303fa0f247768ef9026604c408f8033006265fcccc83671e0e663c97091551df615c4cbe436780661f4ca4b812f1de6) (q (ReplayFast.packedGroup 6 0x3bf473d817b2c510a5e21482971de910a60038f053282096c78887d51e1a2cf473d827d1de20ea402e816d0852069c980820124010a5e0b6825b1e22069c3ea8f0d085209f477883a9023e07d4bde91da84b71f54786816d08520a7c77980071e0a09f4778801f004a096c77e92b31e120a5c77a938f22e239ea14bc16d04b644fc77e425b800e3c1414b8ef90c861f54786816d085209f477883a9004a00ac1b381f51dea2cf49cf8e7b325e3c220b6c2971df2001c782827d1de20ea40b6842d1e22190cb0b8f0106423bec90787cb105e64420b6c0ef052e3be43ea8f0d000e3c1413e8ef1023e02fc8fa94991e123bf412d831d062e05b47888efb0f22190c3d9442d852e3be413e8ef10752047c19483231e023bec100836925350a5e14b829f1de604dc09a91b8852f0a5c18c8efd293209f477883251e02080418f8efb011210b214bc29f1de604dc019801f004a00ac0188de7052e0a648c0940a8853009401581f101e647d407884d71e11069e14f8ef3006600c4044808b1df6069c783436b8d22610a0d3c4df0d220b240d3848e86cf4ec4c048432853f0a7c1b58f1104fa3bc404380071e0a0ea4012802b03e20c74a4b836701e2659408b811b1cf63bd4784817b098247721b3c36b1e2209f477881fb010e001c782805d075212f426f84d90efa3c1c784882f06cd0a7e1b58f1104fa3bc40fd8087000e3c1402e83a91dfa52643cf877d105e0a7c26f84d91e0e3c241b3c3f5328210aa14fcefd293209f477881fb0752021c02e879f0efa20343ba921b053e3be421483691e020d941b3836b1e221cc478687a11df60a7c77c824f04fa3bc40fd83a9006607c42df85710ae63c1c247867925b20aba3d0c27d1de20dac7888efd08520a7c77c83691e021cc4786949903f60ea4043805d0f3e1df440680330b7e15c42b98f070d22123a3cfc27d1de20a7c77c842906d23c041b58f11000e3c14266874f8e623c32214cefd06ce0a7c77c80071e0a09f47788025005607c42148f010e9e12f426092a101e2518c73d88a91de91d3e77e94990f3d10a61b39499053e3be413e8ef11192001c782827d1de2009401581f1097a13040788f09022a518c73d960b1de90d9ea4c836b1e220a7c77c827d1de207ec0038f050752047c01980ef06520c8c7808efb06d20e741b3879f0336131c2b88f070d72123a1b5c29f1df209f477881fb000e3c141d48643099e0dac2148efd29321d3c1b491491e0110a61b580071e0a0a7c77c864304fa3bc418b91ff1df50dae0038f05053e3be4321827d1de2047c012802b03e210a43d080f323ea0dac0788f0906d2135c2698f011e1a3c1c96c88c28f43001c78284cf053e3be4321827d1de207ec043805d07521dec3be91cb105e21d23a7c0070f423c12214c0071e0a133c14f8ef90c8609f477881fb010e0ea408f836523f60dae0038f0504fa3bc408f8025005607c407991f501e23c2426b84d31e1a4e74783429f80621d3c14f94992c7e3bf214fc18d0e9e0a7c01884290f3d0a7e0038f0504fa00c42678f11064e0dac14f474f80621d3c19287d3b2720a5a3a7c74f23ea52647848efd06324d7a3a7c63f1e023c3c325864f0e9e001c7828f110f43133c3cfc27d1de2021c0fd811f075247ea3a7c0071e0a3c44267827d1de207ec043805d0752047c019803106ca1e8477e9499052e60343ba877d01de3bec3cd882f073a066c2b89471091e3c1c1fa843282d3135478440078e9e39ec0b4863f000e0d9413e8ef1075200cc6f391351df20da478087d3017e080c0fd81631e1a3bcc2708135026e510477d824f051647bc3ad879f00ed1f4e89a8ef907521f4c0b4863f04fa3bc400383691e02452478781690c92001c1b28033003e0094015803103e2379c7a9514986360c8477e8efb293257ca89ad94b02d11d3e0b48439226a09f43a785270a991f4e13e8ef10fa639ec8b98f01254a45228b9c169000e0d9413e8ef100620da477c8659301a170414b51498fa639ec25e8169004a00ac0f8914901e2515c19485c0a293653c08a874f1e12130c786513584fa664a3e9c27d28e61f4a7a9d6cf07c51f4e06180cf02d218fc13e8ef10752047c3e9922484b709f47788025005607c47a94169806605a421f825b32dd3d4e996811b1e024a141b48ef884b705a413e8ef1004a00ac3ea8f0d04b607d41008ef51e025244cab8efc84b709f47a98e7b28e647d4778811f244a45943b0825a9ea700cc0b48f528fab149c13e878f8b5e15320b4c27d1de20ea408f84bd09c2136c26a8f0d1e0e3c24101808b23ea476c77892a528e639ea003c27d1de20ea408f8007097a138426d84d51e1a3c1c7848203011647d48fd4007803e1f540038f0902d25c5473d41698f1e3bf4a4c80330faa10fc31f827d075251cc0b487d3a2ca569c89a478f800e3c2401987d5087e009401581f10f1e046c455923125121702003c0330faa10fc31f827d1de20ea48fa91491e1a3c2c8fb8e7b22e605a4a3984551dfa1e448b287d323961d8477c8071000e0a3a8fbcb3d0e9e05f477a517384fa05a48b294730ec2479a8a4d1f500661f5421f863f0a4e09f477883a9023e379c10184c323f6021c9158ef31df204d4c8747d584fa1f548b2876122e639ec8a48ef90fa63bf4c898f0928e6479ea4c825a8fa700c40f8878f0632) (ReplayFast.packedGroup 6 0xaacb3c997b1ded0aae0088e7b1e06111c0208067064e3c44267831f1df602241928f01060205a4a4c80111cf6656c938429b80ce0c9c78884cf02d252640088e7b0c7e3c0c02083f1088e4e82033c06703e20a6c78492071e0e0ba41558f0485d30a6c784806703e21354078802f1e1e194422b936685570a6c784806702d2004473d81f105563c3426b97cb01e23bec2168f110cf60ba4220877d1dee52a4ac3893485d3004473d929312390aae0088e7b2526131c045829b1e1205a4a4c80111cf610b4788830907061d2c938863f007e52a477b429b9e1e05a414d829f8c9e4d1a14dc29b1e0a05a419581f132aa0a647769560853719446f2865103e2138cab04169802239ec77e8f0f11920a7c78481691df20c64328829a82d30a7c78491f51dfa2324034816903e23bfc1749289055612f427084db09c63bdc7868f071e22092404595990626472c25a87c885d33bfc14f8f0923ea3bf4464806902d23c3c0088e7b00b607c477d80890616483c91491cb07220ba407884bd09c21dec78684b5b24655f477842e99df6024c49982e91e0d0e4677d808923ea004473d805b063a0c6c7888f0126c25862174c6490c9a1a74788867b12690aae25a8efc853f3bf40f88f0f119213547a98ef900d24a2477d824f08ae142c14f842d1e2252240b4833d06725f6418d82cb1e020ba43e187c7243621cca2582ab1e0e3bcca138f110c9261fca2a992d0ae2232c78642e9867264a4ab98ef706ca0ba41c88efe9ea70c643289560919348ec78280111cf63c0c2238f0511923c0c1f8842d1e22133cb759761049e3bdc9bd8efa9b630044c8a4b3d86ca647477848c99e0a3c2426080111cf6112c8fa88c902d2016c59e8efb067a3bfc18d8f0126c26464cae4b3d83e220a6adb92888f9f60348e182fc8f1b112cca1416982d23be431f8f0f0f1a3c443218f050f9e509c4148f092912135419c829f270520a6b558828935765e477a48299e1e1e3478881691df2190c782863f0f9e509c78380111cf63bec4148f02919303bc19e48298cf6139c265804108a26414ac686250ce11f3e22081691df23c3c3c68f11062607c403484571e123c0c414928911923bec78680890f9d23260f8806925123bec0088e7b00823c248fa8f0b02d23be426288c9012603c42a4831b28e6527403848c99e1207c4c7e85d90bc2090c77a482989c2136c7868f0701161f3e7818f0b0882004473d990331fd05a618c816926be3c220b4c63f29723bec0f8878d1e220c64ab081691e0a004473d88290f9e3c320b4c319002239ec14d8168918f014c92a401180223c3a3b9c07d2886640225ac317331508ce46481a880230f3c78482331de236c478880111e0a116c326964f284e00d44d58f072e163c3477c87731e1500464638efd30560f3c78491f5167a3bd41198ef11e1613040fa817d089212d400891689b63231c77e83cf329112d60be84490969231e08980811e060f3c7848b3d1dea116c782983b31aa3c34b9d8f06846708cc78483cf88ba4902119cb3d1dea001c0f88de7046607e40fb81f31e1a3c0477985491e0a635478384dd3242162c24391b7076255ea119cb3d1dea07c41198efd0226659c6d88f53079e3c4478684dd118d36c659e8ef51e0e63546d88f04879f16bc7818b3d079e139c89a845b1e1617e42278b88a26b130c78183cf1e0a110c1f892f308553d4e26f831d32c936c61198efd022665aa119c00703e2379c1198f051dfe116c040817300fe03742a383750046458a119c2331e050f3e59e8ef50bc23c2a119c3f108862cf477a84c1305647d478585e11dfe018459e8ef5000e07c40b9922f06ca3c0421583e51056484c3db8809242e08cc1e780870366657a25ac1f5096920b6260844325cd1f567828ef9060a01848fa84bd0d823c4426f84e51e0e3c3404583f5328247a400381f103f2080c77a8ef1167a39ecbe3882d105e472c3b287d51b613bb678884df1e0e1394786994107ea022c03091f5097a096477d830323d20e0e9c48203040a0e0a14dc29b09c63c3c6f2d84533390a6e19b81f12ac105ae0f884e102d60c6419b956082d7379c77e854924463bc4a3991e70eb61e2414d829906ca0c940b582011e0123261cc83ce9187114c7854337866e5a0243ad34d1e190cde08b8ef502363c2477f836506f60ddc77883371e01201e0039473245e3bfa3f2c3052932001c0f8875f245201dc77694730fab0d940b947d38eca0c14a4c942732363c342a487b332ae3c023d9cef1040249fa3d0c4531e051e7e309863a8efb00fc18494990e8a01cc77c875b00ce1f340f88309288a1d1477d97cb1df110b6355842989ce0ea66f294e8853f141c2d1850a852f0c643e9427da36e3bca12dc1f9293d05b608d9230804b3bd473d802502da56dc77e4025834e07c4012831d2545069e003802d003a00bc0498f071e1e131c782864d08ae562a0b6c06702da3be2012cef51cf63bf401284bd03e203c40b68ef90e62201c78083e51cf600940bd80c301a24f5c7878ef70c9e1f94882995282db582c9004025864e0ca477c960b1e01001e6f38033000e3c1414f8ef3026a04dc01284bd099e13342638f111e1a3c1c2c59981091d009614f8ef304fa3bc41d4811f004a00ac0f887d51e1a05b412d8f11034e139407882971e12518c95981151dea)))) (q (q (ReplayFast.packedGroup 6 0x19a0d3c1631dfa01947788011252a39ea0b4c0651de2002407980111cf6022404380c51df63bccb1691d682c7019c0328ef1001203cc0088e7b022e3bd40fa91d706ca058c0448087326d058e0328ef10012045c77a81f501e6004473d805b2be9019e03380651de23c0410080111cf6016c00480f302c620c43ad81659e06004473d8041001203cc0088e7b000e07c413e806f28c626aa0b1c06700ca3bc478081631df20da448a4163b31a019e78080671df23c0c0b1800d00060d940328ef10402002407980111cf6059477e811b022e3c2477a845102f652dc038416582c6021c77980891df600341b280651de2080400480111cf6001c0f8816928c63bd40bd83e502ca490c3c881b3101608ca0b4cf0f053e52e20b1c36500ca3bc4100800901e6004473d805b1062485c3ad87b124060a6c0328ef10402002407980111cf6016c00381f11e12518c08d8ef51dfa48641f293951de6658c697406780ca3bc47808201001203cc0088e7b2bba004473d947300cb00240088e7b00ca045c77a8067030e3c2a034c2df0671019e0b18ef900d20d9403388050012019408b8ef502d20e6423c8f0103ee0c441e9416982c63be403391ef00d20d949478efb048a002403281171dea046c78480f3002239eca438ef723a6596c90580cd06263c0478887312b523c320b1d93f00d3058c0348ef882c7002403281171dea058c782854902363c2478585e1002239ec22a90fd02d22edc21c8b8882d3002403281171dea046c78481631e0a3c2c2f0854921fa3c3403380f3002239ec02d96e11e0e096c1438b5e82c7019c412800900ca045c77a811b1e1203cc0088e7b000e112c26094a32f8e10c47888f070c7e56fc77d830b22f207e443a406980ce2094004806502363c2406d80111cf6379c19b863f2b02151c782920b24e5019e3ad800900ca045c77a811b1e1203cc0088e7b1e1611540c3807680cb004473d8f0b00ca1d6c033829b1e11019e00480f3002239ec08c8ef5030e1e8403b40659e16004473d806508aa01a4784406580ca3c142a48f0d1e16004473d8efd00ce3be400480f30fca211c0348f090986176c27a947d0d823c0c7878f071e2209f432687d280d309140328f050a923c347858efd00ce3be418280111cf60024079805b02323bd40fc85dd04b63c1c2de85b909a2644c2b88f11284e1ad48b640659dfa019c77c830500d21d6c41291ef1b62058c032828b002e10ba0b1c0690eb620946d88efd00ce3be41828011001247bc0038f09023a1304215801705120d940f34069802239ec00480f31e1611343bb807280cf001c0f8993f02e500261558f0100d2058c784816900123bc4101995880130aac78081631e12069c0048f0500ce3be40b49499002239ec2a48f0b1e1a201c22a85db2dc21f94783884728fa13d2155c06900120c7c782406985563bec04881631e120024782806902d207c41c180f106464d1a1c1c16900123c140b18f0909c64d1a155c1631e12069c0b480671df20c140088e7b2932016c04492170ebe0a6e781827d80821144ca14163885a002478284d500d2004473d816900ce3be4a4c81f107220e0ca2b8efb1e06010413e88350ebe48a40378163251d09f615580091e0a135413e863f087e0fbc14d8f071e2207c403483910706515c77d867b034e4a4423a427d85363c1c78880091e0a13540f8806905560e441c194571df619ec0338ef9049e069c0b48305000e483c3e1921b10660abc1cc8507092211dc2b8819304f90e460b480671df20c14a4c829b1e0e022c0088e7b034e19843d08f0a87073c0418fc201040a64aa155c00932263c1214dc0091e0a0aac31f806700123c140b4829b1e02069c77c83052932585c77885490e750a6e0048f0509aa01a40088e7b02d2019c77c81f128ae3bec7878457284e18fc9078f0323de01043ad88c32f3d069e0048f0505363c240d3831f1e22132c78382abb226509a14dc2ab1e1a05a40338ef9060a52640088e7b05361ecc78080091e0a01a426284bf1e223c1c049932a863f07c40048f0500d2069c78884cb1e0e481c25e816900ce3be41829499002239ec14d87b31e02515c2e041a785563c340b480671df20c14a4c80111cf60a6c3d98f0100123c1403481a726550aae0b480671df20c14a4c80111cf60a6c3d98f0100123c1403481f1098613442648f091e223c1c19492068537002478285491e1a130c26883a882c70d9400381f102c665da032c643085100260088e7b25260024784816900ce3be418280111cf652643a28428801310940b480671df20c140088e7b293207c4c9787d50896130478880091df6024419180f100ca3bc415588d105350aae100831f1e0100260338ef9002239ec0b4992f1e2210943ea80091e020ca4155831f1de24d6c0478ef303fe1d3a18fc2030e9d0ba62c081aa8557019c77c80890982004473d844b02d20c14a4c829b80b64c02004c0671df2093c04484c1002239ec2258169060a526402d93010982004473d844b02d2019c77c830505360a243e591ef0eb65e7c004936a8537080459e406782d2019c1938f113292019c0b4829b08820c9c7889499002239ec78784571e0a3c0c26783f10082245c039429b9e1e379c14d8f050ca24d9c1fe896d2cf63bfa14dc0111cf63c0c223829b00ce0c7c77d81690656) (q (ReplayFast.packedGroup 6 0x53a407485e2a2e318943375169905e20b28a4c5ff0a9d098e1498262a26b168c96848938322224a882d4770e09339e09d8ce6a0cf1844be44fd1a9c60bfa23cc6f108f13f0e21c97ba9ea716842fb4f478d524f8a46cc6f711b13c4626c8066866f0cdc8784f0fb082141c2fb4f0d84ae18c49d14f0b828e14e2784c147037d3c1e2ce86a508fa12e2782c4d90a153c0e124805f05a6011404287c330a21da43de874723c609c41a4813d11f1173e2e7819e9e031ad49cb869d0d46447a77fc6ef0de2356277ec6190c3a0b2277dcfcb2cc53be608b82429def153c0938d3c9deb0afc1314ef387860694bd34ef1aa0e50e2776c38707120c94c1b4edfa06a3f4c0bd8ebe9d3741ec1ce908290cf11bc433867c9cf71bc49fd4de78d4244b26f2c3c90e7536d6a1087530bc226923cfc69f0f3d36c659985591421368e29888f89b3b173429194049897011c20d9815013531263798c4a910b09b444287ed189105a60b486e5274d30963798c2499871bcc6614d8b83ea08c26bfc18325f934be0c097d29a4310b431191872aed2e662e486bb8d761cca003c4cb000d2a2676c84951dad29265248a891731329e1929334967b036c99f4a9998e231a420a8c6a951352cc524840d171529c616982cf20cd2926b2e94b2941b28345388143028e2922538ca890282322a4efc4bb0b3a123c25948c785be231a061c56910ae216c41287b50856033c0618230899b13342ee842b1c2615a24d5d2eb0e6d266e89d8461132f134c2434935899217742db4927892649ea468c4532f86489ca4048cb83064c148e892fc9193048c3c048c3899251823c6c78d0982245a452c1eb00aa07a2451c05900ae07b243ac12d2e0d201e9e791a8900b04a40d547e58252081c0d547d582161f4e02a80b28f930ecc2c447b380a601fa3d0c6a305720f0417e4791880212323bec6f322611dde38c84ba8e9f2eac23bc477254d1d2e36993fa8cc30f140f4461b8c3610ec32d44bd8ace288223bc47717561af435d84bd0cc21714af693550e96355453886ed0abe5a623a5c3c9087215443a5892726b51d2e37685030bf21d1610e91988cc31cfc37e86d30b8a57b49aa8d250e8a329c1f0899b1a2655a439185a30cc234823a2d5ed1a4a157c5334661a98a105468995311a61170627385f8897b12f42d185a10d561bb4a7484ed1afe156cb7444bd8d761af437e84bd194e4d542e2873f07c2266c4cb984101e116e6aff83b6897b1aac9b784e70d86229440b93552eea533a23bc4770d561bec37e86ed13be33546da873f0b8a57b49aa8d9d07920ca469986bf09b212d46b2855b097a17f410e9238897b168ca7484ed1b1512d606e935507c2171439f95690bf2169411d447982864fea23bc6b50df62eba06bc5d701ad10b6019802302a910a62148b0f02823212214c143028a2b4a212cc3109de304a1fec4d3094e122a1d4ca991b450e4604984dd29150e0e10991b686d30d44a6e43379db6114476f431f8c32184c33642e18c3e25b216dc11b22850b5674d8fc285570d0ca87429f812e0b6a14dc2d525860d7214bc6ad0d850a1e353863a84671aacbd141f1acea60120d3c12524bd05ae35182b90d3505a6240934a82cf043c058416587861be49b941638de246aa08ec6a9249d0346373838480d3130c102883080cf0ca4a47406582525f52012c7191e8d0046253941f00465d02004c10526b9001e1f9945c800b00141b280691df2019477880250012001c8e18ef71fa26512003c01100ce00940038008800b0044033802500120014003cefd023a0c24214400580d23be401280651de200240028f01000e3bec7e88ef704a20a5a003c0051e0201a477c80651de2004473d80671dea05ec00480f3000e07c412c81631de647cc01c803f1dee0b7c13c40058012046c78480691df2019477880111cf6019c77a817b004a034406680f3062a0014788806f0eb6228caec41638766524ca1f91b70b3e5f8a034ceff00ca3bc40088e7b00ce3bd40bd800901e601a477b803f004a0c4478083051dfa0c2c77d800703e20ce4170838d06ca47cc77983b3292656748db4069804a0c1477e830b00d23bea033c0250012045c77e83071e020c0c77d83091e220c14cb98ef8804b019400480f3002239ec033802528c6130c262816b1e1a3c4477c87b32401009603380110466002408e80251e0e3bd40d38f0500ca3bc473d81691df2058c3ad878923de644ca13863f32da059a012c0651de2004426584c90049058e0b1816482d3058c00480db3276019477880111cf605ec1198efd02c6002407980db03e249943ad87630f9a1fa41438efb257605a4780428782c6019c0d38f0532964412119c16300ce0194778800901b6004473d81f10236045c9318f091dea3c44261816b02f63c3477c87311e020da478593550bc2294a0b1c06706ca058c77c80cf00ca3bc400480f3002239eca3991d682c70d9406780651de2002407980111cf6058c77b816b28c63bd40bd95a524c905ae0d38f05002239ec26184c51e1a3c4432c816a834f019477880090022130426784cd1e12518c012cf11004a3c320b1c2510012036c14c8f0f2b0a193ccd18f0480cf058c77c80671dfe0ddc1c64169849665d20b1c065002239eca3981631dfa019c0b481a70012019477881f51dea518c1018f0d32ae) (ReplayFast.packedGroup 6 0x2a8e1988aa2a74b148429f521587e248529d0c96d2a5d485603084cf242943ce29884cca1a71cfcb29452b8a5614a401b4657a1a61b04855465580a621b406d94a904a2195c32786553025195e87987730cad43ce029886d01b652a412890f304fd195e029886d01b652a4128865730254e7e59f833117014e7606a886ca72b4d7c0778b2493ef27dc8984f118e7e3c429c7d6630c754e260b584df27a14e0e02b827ea6f70cacc795061849e0c2c1564f5b82f606047ad50398d46188415b86969fdf05fc8304fb982fe40e27dacfb503f607d41008fee9f6b3ed40f981fd1f893ed67dc8fb4a6ef01cc914803d00094dce1e082b925ad2b8e3798ae28b7316e41df50f38cce43ca9b5c4df2ead1dce22d99690ca200d43b980db053124ee048893aa5a7021c969425b897e041412d92e2a6c708441d898eca68f112cb39533381b203b428552bb96722ccc2098b2ea5571be49995293a5764532945c55b0aae3002031c06300a261c28cac26d29f53e267c48004a15308540b94fb78e6a572c39b4f09a2ce0be2677c03d01fa06040374cab867242a25afc0890606485a592c11b0a152bc65af8b63154f155c5ad4a85a4864a2cbe3465d8dce197252dc5c32cc923862d7912a893716bc9ed849a8fbb1fd43ee47eb87be594a3aad1b30dca5f222dec2650ea914de1e0919511c21c9c93585370b7a1fac52d8a1d044e3c2450a8a5b9402330c5b44a0182824d1a3f5c3c1078a4654393926b0a6e16f455389fb31ba2ab22dec8e10a6e3edc95583c50e4e49ac8ca87eb161e08fc0ac8a07045605142de47eb8e4e49ac7db8b9f0a6e23847db92ab078a46540a382270e4e49ac11f81590b7b3e142ac8a1e8a6f3edc95583c5078223848ca82cb17561c9c9358b6d1562064429b85bd02822a122deccab150914de0c88511028e3c24b19821f0fd61fcc8c787ad10a64ed42bc93dd0a6e132424b8047252616f4122876691c34aac5bc88e11f6e2dda470c72707820f144708a01232a1bcc9358cef14ca05041128806940349ac57848e1878a46541e088e10ab2296c55481911e1258cc2ee8b250fd523861e291950de6506c16c8a0111c1465639383c1078a49ac9558fb726c62d3c5a68b431696284cc77855923294d8e1e28aa4a6c33174565819118994d760d781ad2de604dc01980ed087e154a9abc21303594d1eb0898e6a68b499421f534389de1b2299fc6ed2dc54cee093854ca62b155c470530188d24bce35a9396a5d74b6c01b86212d19179643d880f045617948d052e78c220a1a2f2c62d0bc947e607d91f8a5c306445cf52aba5560f04393871b25b3171439b94cf041626aa744c17d1d114b0e04682f4a5570f14393871b255617142fd929b02e2082cbf998f8a5570f1438d87210e4e17142fb92ab0bf54aceaf68158a5574cdc95997f30aa24a6c10592aaa57750d4af152b38bf6082494d52abafce50441fd845726ce19449b14f098322051c78452a588ae18d26dfc1911b7e48d2650d13b28f6153a192c54f2a360c94b384a3381c24b6c5194add98762b740a38ca0a3e3021c2b984c901a51f9e08183350fce08d2519d1f114652a0e07a94f0885310a4541814714854a8626591faa3f3125425f91f8a53b1104039529bb08208ec2fd4f118e6e4dbc78894cea52b48d411197fc90230fa440788110fda22c49f64caba46a088cbb44a4b949632ac0a18141191d292e5468a0f028e292a949c0f701394a161e5981a8ca71c9c38d85cd2cce1cdc32992848a2b0d1428a528f8dce3bb2944c147233549d637886f316953ede1e283c10ca64a22454d0011fd63fec7db88a91d49194e29187270e421c6c2e698af2cce1cdc93a83df0b1e137c9c2868d0ca6154a944c3c10e4e1c6c2e692892ccd3c26b088f089403051c500528dad621ea293dc5230b9a49ea329c6530d7d4a2639b9285842226aa186c311061a41ea93fca0315de08ac57f527ba7ce4e142a652758a461734b3387370dd60844c7652738dc61ba4cc852658baa519286ec1f321b93c0630c8f009e23046478845e39bce178a697c1f31a5d234602088d0a4c71004c92525f878260f292cc08930b1493e1069356a1eb00c487a511b8d4a446a921c4c72b9d490624992689e0b046c782516b898245aa23bc5d908ed48ee08d9342a4731864c2f523181ea607a914c03b308d489e2699428a43305e4be8520d836a5f1227ec74109f92e6639f8b988fab07643ea47e5838e1f92905c69f2689480604298168363083c0d851ff87b6581a8fec0632da947de2219638a3eb0fe4bc651f384b2579a87ac01f21e947a60fe925882ef05e40bb51e78ba65dda8eed6052c41247e34a869b09c6247a8ebc27b04fe094cc2551a3821658d286fc0592345437607b98cca18b50b40ac4edd859e60ca76dc21128ad0ba6109812903a60ba276cc58b22a93b561918691278916ee2dd82450f610cde19b8edb089a11242228ed8866f0cdc76a8453089e3b7276ad0dd08aa3b5219bc33721bd3b2e76590c4a3a7054c0a88160853b0c9414e51d18dda1d4c45787050daa23e409d853ca39710542ab93f8a3871bb42ab8926a3731bb43a694c311021b443f849278a222314bc08869124e15da8d5d6c90e1146a637d94c2a3030cbc35886c48bc7178c013517382863e122f1c6a9225903a63a984f310f6))) (q (ReplayFast.packedGroup 6 0xe6c6a48d531a8e353c37d839f02c654542d78d4b0b4a4d721cfc6fb0d390e6e6ad837d0cda2ba40d88415031a0e6c2c4813721da46dc9d594f3303a599482990eb0bbe0e7a1cdd4551aca1e3c0b1437d86fa1b841cd873d09362c0cc3186b525e631ac2358e810d465f5c8c14b03a9e20e6e1cd8a778cee20fa4d6d2a71d7120fec34923922763c021cdc39b18091a7600d89ad2a2a20fc6a584018b8a3c421cdcd5b06fa19b41cd871915d2100424dd47b0b0e4d221cdc37d0a1e33dc20a9455298a35ec2af8a7686fb0e6c391849b0d3a1864979913b06f91a76a78849b87361c7c38c87230936186435a92f30e6a44ecc37449b980a0e6c6ad866d19fa11a489d8d4d082a405c58184150d3a0644a2a849a9a9b3bfc6b18511313a44a267ec66d15d2100620a8401160751546b24401882a405c87293030ae633f40c8840089372c0c2d285051ada13bc8754401882a51546bd8b030b4a470c6b6439b873644ec24d873d2e1e121c200837d2aad1ace4a089ef22510df637a86eb0d6a198c1be940089370e6c89d84691dfe126c6a48d531a8e353437d86b31a9d35362889515225220fc6a585af0d6e1cfc787483faa2a4a9c6a5449b873644ec24d86b38cee61a224dc39b22b6356c28884691dfe33dc20a927728aa35b439f88c5225220fc24d469d99fa152a1cfd4551ad90e6e1cd846b29e20e6c2358c0508d60e7c8ad446b8c321ad434e439f9dfe19b467b8d5b0cf2144420a90a12606405c872846b19fa0e741cf90d90e621a7487786030c3e0c3c8e6943521c21904359982099fb341468086fb2396171467e4cf7803626f46ac8d771ae61beca8a8d6b18e7171478892a6980b354cb9b8d4e95d335dcb9b8d7287372ba41cd86f50e7a5004a5686b90d125674160439b95d231ac1cd8d531a8e353c37d951526aa352a1cdcae907363014635c6b51b8e4bca602cc6b1ab6105460246b3af121aca602d45522ba30141368c7298d735646bb8d730df654549aa8d6a87370a841cd91a907361a8c979915b0d464bcc33682a11dfe409429b8e7687371a8c979866d1dfe31ac6a48d5319ee351c6a68afb1a9e14441e286fb0c0a568c706839b1cbd568e96895151a9531ae35192f318d6456e6b18d551aca2f5ca2a4c6b8d464bcc29b866d1dfe31ac73bc6a325e639dc6adcd5f2e6e356a73bc6a3082a399498187290e561a54301915b2a3931ae3368eff1ab235dc6b98b010df60f1463587151ce2399439a849330d531ae96895151ad52ba615083c915d239dc37a98250d464bcc63591a99a9233dc9fc8c6898d73bfc6358d6323523552635ceff204a46a467c93f918d546a620a88bf28aa1fec680931318e5409667f93f918e139de574832107920a8477f91a9204a0b0412f95a51cee568aad2d7ab0e3a4bca73bc3210582188412f866d1cee1a5438e86ea9cef1cc4ca38e0d1ce215cc73b50259dfe0f248d485372049568e6b18d551aca50be20a9454a353352467b8191285d409635190250dbe1a5435a86b70cda39c47328497092637d4739810f0a0d40963518eff25a21ca4397872d0d2a4e5c18f90251ac63554ad18d64a04b14149818c19235233e46ab819109de40928d4c4151ae635ac2ab91a895d30c84574871d0d4660b2ad1cbd72db54c0e87690e50ae6405a574c32115d20b04130825f0e621ad4ca386f52b492ba61e482a11dfe0adcad186f50e7a1ca4c858ae9159a4c0c98955a3ab461b7c34a87310d6a56963368e711c1a39dc73285731ac62f5c6aa55a387920a84ace873f0e5a4e5c77f95a3117e1fec9898cff19f233f44e28d04ab4731d4b4b91a918e5567629b8728ab3355b429f55978172015c3cf5251a9a24942ac6c73d0e1a618c338558b878656d260ccd5f183235daac2c59929f155fe96286eaaafb0d640aa52c580364b12a7cc01b0b8653e47889570aaef0cc459755738d6a5dbaab8c5c3288d55a638396ad113955861ed86b90e6908ce1508232aa5f1ad439954038b9a5c724c9c6a30e5114ae00d899328060ad4295467f8e6e1ccc1e486ab07421b6433f551b8c321ad4b478696aa0f53cc0f754f18ce256e2a6ec207038e08eaa5bc377301904b63ea81d902aa056409691b2a9670ecc0d654a5822e5aaa740c6190d46570434e4a8995123a02a51c3f10835527e3518696a07b1be42d092d09f833ab47e0817f2079527633597e6a9330f0caf55497a3de1d6cbcf548f898210aaa45c571090d52263539876a20b1bec3569104a90f0f1405786a905fd51f605f8070a8ef1cfc39a54738c0a22343154ee38dfa3b8aa38cec32bde3b1a203c605080d519630c86b50cc5518e38b8694a8c30afc1de545d8e5a4f42a2ac6ef2db516ce37583b530590b7637386e90cbe16cc16e544f9aea52bc60154438d2a1a6c191982ca8670c84939543189e613bc67b5429a9725a1a4dbc9b707cd5076335870d0e2e1c64a1848798cd621e4a19541b892a226a44ad553112a33a2a02d6370b561c9425d4bb5976a2d3a798cf31037206dc7c14f31800a06d479853f983224f329f6c08f2d654f9e38a871f0bed195632a87b2a7b7162c9ed4f1f810a022c78f45878b0e1374a3d53db86d216e62dc91b684b7177c12d53d787820eda9e7c67b24814ec62a795e30dd24e8291fc4bf092a13d491f809ca74f0224042808b1e81) (q (ReplayFast.packedGroup 6 0xa9433f42a9a6fa164a153c1930b9a2e145c58eff032605a4ac297bf0d561d4c407971d07920a9cac694e9055213bc2f083e91a1d0aa66dd978b1add0a9e77f819302d25614bdf86ab0ea622741538d0f2e0a3452153c19316ce05a45c58eff2b0a5c741e49479054e2fec0c985231dfe2d9c0b482a71a965c741e497bf0d561cf437a85370552167cb4e8afa8553163c39484690d46558c6a842a7914e20f445f87fb0e9a213cb8e83c9082a531429c850f0db60e8c0c685970b2211a42cf9199112e06d457f416996ce064c77f839b054e0e8468e82a90b9a35c445f87fb09d605a438d8401181216742918d9d0b1e35f423482a52d4d10066af8401197a22fc43b87fb0e9a213c2ce85231b3a599c2c78d7d031a11a4303867d0d561cec1e483a30db614d409d83c907be0e7cb4e8b04873f006c057943b2ba2443490281ec82d31ccc39b86ab079231d42ce93132e7a0a840c681690b260e7c6be4401917e1fec2ce9285031a599a1d0c40103260aa4153439f88d2558a153c1931dfe0e7c6af9585054d0e7e1cd839f0742064c77f84011aa630646b8927709de11a4bf28b0509d65a4a200ceff054d0e866878d1d231a096c68a439fab0a064a1cdcd591aee31c42088a7486fb1054a0b887b113a1f844f7970485531674a7c425b882a472c36886d3111618a20f4c2c930860c8439a41958c32571a0c9cb85032a064c77f8b6704b60aa46b18d1318da2ffc1368941114e2c8c3558d670d4207a2154c51105520df45f68c6518ad0df658f8b2e8553345c6018c710d6625041a288bf08d21aac3fd94010792513c154931284b71bd439e912f04b631b49448afc84b71cf42488eff06fa064428888a7117e224c3ab918f0ff616bc9da97bf2e3a1aac1e494e90d8a5cf41d2830318ae255c12d919886fb1bd48978aaa85530a843508698854f13acb4c4195832a2e120f4c7df1112440c31582a10c061a5a0caceff032a358c6b4823718d9065677f819503d22e2c1538d7d2f160aa463a8da3118a214c63a85112f0e29e21a5c6a9015e0bf2153c1931dfe06545c582a71a36229c62b8b2317da1aa429b834b0d564a9c8c6879486971d5cc3c86c4854f07a477f8193032a2e2c28882a70e2e1aa41a586ab0e6a1ccc1e485af22521aac38988032d320df433d96fd07410df695396f486973bfc4a08c0725765e2a153c237054e5a649539696854f08dc453875711221aac4a094e90d8a139c1958b55178e33a46598469275108de4538889046e4fd4a5e4237a67e14c4b4c41e9832a064c77f8cff1a0a33ac68181e90d522f9c11b894083d333ac0f482378d5608da0f4c8a70eae22444f18265181633a44a094e90d8a0a842348be709ce0cac9d482f6832b3bfc0ca8d692e6e359435a81e92e261d3a0f4d515254e35820cac5111dfe064c0ca81e90d420a9c389880306960df46bd861925e61ad434b8469054244a42d7873b07920aa41d0437d8a223bfc1be839b114e2224b4c9697267e52f429893f48737006c350873f0b46547c39a873307be0f842d784f9225211a4258437d8d6a2e321a5d3ff17210aa61a28c74854f144435082a70ea61c4c457880305520d2c68e8d190dfa1ad438192a723190d2e88382a1298261ec6bd42a98e26200c65c8cbd0c324bcc35a869708d20a8489485af288e1cec65883c929861b541d042a78a221814153834b25990a9e65e86fb2a2a32d439f85a325b107a668281e91a021ad411bc9ad2d3107a600d89830df6530c75c85a3080226b20cacd6319fe345c11b8cb7054e35cc35a819500361a84979847b08d21ad430c86970a220e7c89493fb031a06442d7813b160254bc39d85ab0e360f84a2b82bb03d10a9e6bb86fb054e0654a6142a79aee1bec355951529d235ac27385a326dd08de6bb834b0dfa0f2ca3c8c030e0a22bc45c87fd102e0e8c1d083e703220a84195954316010656b5792a71ad5064e5c1837d1dfe08dc0c98d5517ae126a0c9c23706fa0e6c3c78eff054e13c468884f1135e26c423788bf114e558cb53918f10ee1d5c35586af05521fdcbdf8193032a16bc2bb8517254e355c93b934308320ccc3a48b5e854f0df45c7423786fa0e6c3c78eff1ab235d46b1846f0a2226ec4dc873d117e229c671912b0ff621dc41e87570322064c0ca85af2a8a2c04bdf8d730d5619fc11b867d05520a9c6b5860d24ee16c49de9343082e03e48f2484189de43223c7cd0319fe33e467d84f1882a11bc6d789ef11290e6e5c1837d1dfe0e6c6aa8cf9136235744d78d591a2211bc45f978b2d4e558c8c787fb0812106415482a70d561abc278878f19c615ec36d85af1bca0e8a3c7c193032a4792278c4f10666508224dd78b1acd0e6e77f837d0736126c3c788a70e9a222445884152aa654746be86d10e091e3e6ba8d771ac611bc28888bf19c6229c3a688c522561fec43b818d032220f4427887f0b5e2c0411b8d6b0aae4c542f493bd0276087434ec09503c908de00d89bd0e7e511c5cc96650cfe0ca4aa882a5046e6074283810f2ace300a24dcd0319fe33ec682846f082a144444a88410d5626b21cdc39b082a5154bc58d788737358c6ba8d771ae611bc9e0855f14e90df61be839b29e21bd4c3186190b12084ca2486ea873729dc1cd439f8d6a186445f8163231e16bc9da952f08d2518a1cdc37d031a) (ReplayFast.packedGroup 6 0x40ccb0400983f200226a3c1f92b51350e35198b89a231bccbb94c1789824c925fec1f930b5006604580188f0306143c04a6594ca4bda329d6e50ca51a0e1a5868322192b5657a8a0b04562c724ffc9ff15a929965fe928b0ac2305a531ca650abe156c5314a6594ca159c6884d27804602b498344bd8ac212f228bc3dd07b6145a57dc4390a363bdca0645138dda2becbff42a3aa720a8c2894d1d8e2e1c6c17b433f85d60cfa68dc5af1f8526d64da8b3299932d3c2ab8b4a954f2a9c6644d198e3213a268bd35527be4a9a32ec6e92b02197268ac217042a1cda670c6fd0df6338216ec6e305b9344e078935b0bae1532687c6fd2ee13326529855f1991340ebb68c8a999b336c2ab8ccc9a0316a421c851b1dee15022e7c5cf0a46251cb694cff80b200da588c55f162133f637b86a5226933ee2d2823699f35444a3c436986d20e2a67bc3c511b133ae08687d299d35e8c98d8cbd8d6e121a61fd4b9187d2f9e5f395aa9973015c02c81ee996f085c1c54cb1806e1acc4b64caf89d21cd4193838a98e75afc13c4c718b9a166c8d24c6f8a4e5552634c5cd270d30fe14c831905ed302e06d80ef0a11302637b8613250d301e7678f9d03024122602c6152525300e0dc91e897ff461c8934bed87c2172c39b4be78caa11925ebd187250d2e3e28d85528b9f148c2e7426184c21a625c6d7a516992e2e0c88ce2970f119c028853c96cf0f7c07843d780aa0bfa1eac3d507ae03c21c2c38507120f549ad4b238dd20e042a94b038a6e0bf257fc2f727060bea51ec55f0ab628f257dc1430e9506be09481ae916305bc45848978e7e225a53cc3d92931280e2b298de939f049c1c449c18b6222524ddc3c12e3d0e7e2d5839e932305d46a14983878a255e05785ab03d505ee7f08ed302f64132163d4ad058d202eb79838a900f1bbca72477b82765032323d55d0af913a65f8873482d305a45b842298d424aaa0b4c169100e08a439e92bf2b720e3433883d90e6a191cbd04229939e05a4403899109d21dec114851b0dde1d4c407874d231226ec53c8c751ae2050462491a106be5ecc4ab898289d308fc93f880b09d11dee3bd8afa900f201c5b849bf8a364742403c9cf02d22e2c5558b67100e4314a0948078dde28645c38223100e05045a34897912e1cca405cb051406159457f477b9aee5c946b544e98cee417a114c6ef07325a643a688c50ea627044df8a791ae2462443f880f04465a4c8d7969d04520fb42748205060e1dec63a880b2a0a0f4a580cdab0e692beeb748d7695df1ad439d4ae9a18e3d3c86791f7218108ee06e80ed04752b362ea80f095333a6454c903302fe3ef254cce991d5129de53b8a99092a124c7a44a99a17612647a54a8995123a1424984991d0529de7a690c9092e42f235dc5d50d7529d6a8381ec94674eacc3091b693df04ec4dc49cf958a05a24e1c3df21a526f644b97be937726ec2b291d1147926ee8e88c6e937350ecbb294869307260c63a434b878a0d2a4d8d2b705ed26b69c09578932357b40b4498384da30224abc18d06825b5a00dc01b274924ee00d893a923f006c9f648b180364ec244bc01b1e21225600d93a09127006c975488b8036437a43ac01b1f6d214e00d8a328fef006c48f47e38036474a3f0c01b1db50e4600d83908f1f006c43a4161803605821b6c01b06d91d1600d920682db006c0b640678036019a362c01b28151ace00d93f08d5f006cb67467f80365faa329c01b235918a600d8d268c1b006cae545fd8036534a2e0c01b250116c600d92da89ef006c27b457780365b1229cc01b2dcd14d600d948c8a43006ca2b4517803651fa27cc01b292113c600d93ac8963006c995449b80364cb223cc01b254503c600d80f0882f006c8884037803600da208c01b0a4108e60c697b282d32e145b881690472105c20844198bce27bca744417847e056420b8a191dfe231443f88530446050cc70818d08322e24661855911d646bc23c8c6d0b5e143ccca44199efa36ec6618a98882f2b3457f8cc31405104653a8c710472330c6b543a1844e586a1cdc5a3046d08e677f85c526aa4a9c1e486ab233253a410e85c0846f006c6394169846e1bd40b4873d0472178c5c583c31dfe0e843a6871323121f8c208841501ce0e6c8ae8bb51b6a0cc46d8441198d22fec13697592206370c65743a1846e1bd40b4873d0472178c5c58eff0e1a19c4ab98b83082a5e2c5c7439b882a0e6c4e7978109de35821cdc37d180108e60b482370e7a1714b9f8238846f2e445c5841100361714953839b0b4608dc4c88f10846f006c1cd85a302d24d541ee83db07921cfc2e292a71dfe08dc4e184f90e8a17f211bc73f02d25cfc77f83a1046e530461f43a18036168c1d0439ba54e105c6bb8c1907361ad4a2a8d7a882f05a477f873f0b8a5cfcb4c855f29822932208ceff082208dcb4b44119dfe5a62200d2c527a10e864de8f1087373bfc60c978b1af90a9e7a38de71a59064e2e198031b1a164a0b4cb8507362d9c77f816915de1c4c3fa963318ad05a60b481931dfe0e841cd8193054e16740b4873d0dea1aa43298728873705a439e82a716ce064c77f839b08021bd48978bed232a315a200ceff032605a4153873d0dea44bc1d0c3a107470f24a0143a1a8f22cba1cdc73d0dea44bc60188bf0ff621dc2e68d9d1aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc53192a706621aacc554acd8ca22c8a4bac3c31b6d146668b8acd0a320f144ba84af21dd25d65668fa08a33345c5628acd0dda5ba44ba8753297a227437d97ef173614645db50f582de3bb2566cd170b4a43d456650c7a18e30fa8d2c0fb247d43d687a8d1697c754a45f186ab2eb9345e68b940d02764cfc8cad4bd0df62d4a85ec0552179461e1e083d9285236da69dcc5926c2487c62e4d178f3e345c7d04975a97a1bec4ba8d3aa2c31a542c3873a9aeb1b946ba8bce86d306c41b4515b8dca4a3a740c6111d014486893938e84c70d4c1314ed39da646da654cca9070d4446bdc933ea20f0afc2e050f58b4a62ec11b50ef8b520a1c6ba9734a1db0f148764a57878a295a876c6f71c9543960a3933e95c35cdc57047438cce1d0a870c11305fd437e35382fe9997332ca744a83b14e2a0a3f3c30707ca1f9a86cc72705fd434e3cf84bca19f184c37b955aa18f52e414889b0a18b193489d9406a17b36b43e980db0591202e405959e82bf4e14924815e8a27157c28950bb84064772850d57b2219226644c846302d104769af858d02393e867d096e8a0bf1924af14fa1ae6e0ea268bc5c51a2e3e827a6d2371e9a0e2a829c091011a035407094eea09b03ac1f084e89f431cfc7d085f8a08762ec35b4a9587c22d9a17dd2b924420bea540ca9508de2a02819d4272b121a62812d10f2de6153280dcab7173a025c59f501789de286a58acb15035534de6918d4508de34da174d59f05d21cda35bc6b90d6e03c22e7d7e50b9a173a19fc057067d29762b28a5c994f186435186b5194e4bcc89d866296232c44b744ccda95a07a2588cccd2979297e2af8a5e940b28142b28b10994f1ad4c06987f194d3fc6c77904a9fc30a847e2c46926353ef6a85970490cf182c0c888668c03105c3004aa989ee12ca00dd41300352a8e5518aa89b4f369c20a8d909f0f1cfc35a987f2a5e51dc1598f869f6f1ab4a6c421b81e2175c1f0821a9f4308ec7d042a98ac60aa27d0cb3d2a49364e9ec86be9833364c60c4cbd997a1a6a2e7d7390b9d3e1e2e583e285074484141873494b329645354f6da756162439d4f558d2e1a6430f84869e9b149c2a2922f0e6d3d2e0d6821104261cda52cca61079629623c7c0370f1e4cea53ecd4300aa1e82536ca7d14d93d267c48f86958308ac56041a3a976068a4bfc6d11e010a5e14b897f27813cb63cc819a994f186435a911f2a361a5c6538dc6999b1bec37e8ccc9e3f166c93d4ac184462b02788cf111d6208ac5904eb194d63c4457c4e9d9d62061c0be8e9c9d633ac40bf8fc49e1f0edc10883bc953b2a745074eafae5e12e26e2ceaf1e1e4102297c8a72d6a5314444852e9b4362246d08dc49b5b62dc17b4d939e3e36b420684131b253c7e20784131b0d3c4611282231a7d2a7654e822714d53c3e22390429e031bbcb9947f98d6e1fe277fc47f26953b7623f931a9d0b3a142a64edb82c2198a69ed16d1a7a00ccbed4a9b953600cc2464ed384261542767ccdd17813ae68b08ef69a2f4a9c26c8d169cfb3cb473e84471fe2001475c81b71ed93b2ea139589280d3b26c8299071f413ae67be84471efd3a6630c968c8b8711442e14e8581da4762740c53b0e4618ea536ca6d09de29ca53ec4f309da29f273bd08d02fe3f4a72fd98724e203d47a64e0d86460b026f2d0631e720b4483d4dc38932532a438c2df10e12c9626a8b249b6b49b411e4daf807a00ec0024dab81fa08d2695d0cf1da2114486049219d96248498c8ecc99bb2e742378bb299b70a94a6c49219242110c7644ccf863a1afa52dd4670711170e223901a855313ccb94401bb18256ec2d386a529ae4c1c02b801b316602c406e810f091e45fa0c9cbed0b32296c2e195710552137c2448193006606a252dc3d914b511f6a43834b062e66420d1cc692cce11f40d180368d971b2ca614cb5892612647aa4ca5a9821c0457896e894ab2954b9a4afb81220234a704aa78276575252bc6f70d4e392a52ac27700352946048808d05f9293eac98ebe92eb155c69542a38cce0a8a471c6a52bc2613a25ed6e9097a530452b855f0aca333caf68cdc897b5ba4a608975097a2a9c47186ed297a229c3688891254e08dcac286ab0b46294433e846f149d293609d933e897b53044ba96e9297a1bec52a95ed097a2bec5264975a9825ba42af8975196a329456f8aa704461bb4afb4cb5add215942b394c12bda32d4a5e86fb15f6336a4bad6e90abe53045628aa712ea33ea6c6c53711b12fce1128bf29afb1844b464d7ba90e52941a54d7985fa5c5c17f4c118102564caac8c109aef6304be48d7582a605443594d2589e6303268fcd1f08de3492566c23701c6345a2ebc5d7159935ce3de8272948b028c0784991820a26424ffca4513fd2b5656a972d2d5234e26b7c5673071354607a8d50980b1844602452baa4614aa12dc55704b50a9e2d582a69adb03d476e4d4d818e35326a3c4c31a8d305e0828c1697fb04145fe4d6b842252ca6b3c119249d359601990f497db1cfc5f64d63810e3c7a6afc3af2865147e28f930c9abb1bcc9ff4d5b876661f26acc6f32d79355e377874c8e9700ccb2246cb8d961d2a25ac0e3096918a6b7286289aa703ac8ff4d51808e4d426a7c1ff2fd91e36225878c85571bf4155493583f224d2464c18511913536062922a9a97) (ReplayFast.packedGroup 6 0x4b54a004c778dee1b9430a8c6f8b6243d401b4c618d4e09dcb8d4c5f8d4e185c13a863a88231b94b5c841098b710b4ac84a4189c62902629c2071df1314635694e8989f1bd439e912e8c03168430042978e0622d43ab8296988f182ca6c42d185a2426a622d1c129520c9ca0047f789b61fda61ec6f316a130ee37886f319110b5e67a82d71a8930de2a3846097b70f0488a4bcba31607125e1c14717512e9e60f8147158d14be377852e974b3abc2824b97800a3e241698f909717286c20a8a1c95eb2bd45084b61832232525a1c50521cd2ca61aa95368a3f10b428f4b23aaf6123233fc67f08ff054c5e744038c3210ec23f8402963b11fc8864b0b84da3c02280c35116020f0428083d909d12c2630f9292960f52b46d64b0186a20f649e54af584da284a570c4f708c12b7e3128b2c95b36244a514aa99ab611fc17282b31551197e2d485410872054c3f1865f052619fa429c9e316a90c96429843506492b5e1ec968695a31ba444a4acf81224b0a53aca75074e12f4a8f85ab046d29fe15b834a94eb12f41d3862514fe02bcaa58acf2cfe02bc2d59327078a538ca2f81ed14ea067477c9372959f02bc35085ab0696521c159935f097529fe53f83a70b5649aa53fca7f0f292b26350847b09b2642255dd721236d2ae6208957e952f29a44454a7f8e022ae4c338cc894d300d4b614a5f84ca5fea52eca5d14be342a531c6b71375293691a8ce72e79282e1369116874f53041d39867097a220c5268a63110e099428b90e51415145e35083c105721e8405680a71ab602342bb86531e1e145c35b847b0d31282ec338a0b17b5298e25e8abb2ae62b82526ca63074e293444184bd0d42282c99f814715ba331c0c894bd279a290cbee4a639106367425e4a4d91064cfc77f8795027614c4aea8ade874f12f444186ef187a0e9c61d8a4d178655cc6a14a4d95920e84b0d8941044e1aac9538c46874f2b243508d9d188a52f445f81910daa343c3fd83a714870a84c3d4193868209940c94a3f8c0a3442505c5a72221280e30c86b530f610e4c3a49bfaa3e0e6a470c81925c5220e09e826512fd04f63138519027a31f4584933f028229fa369c35718dd1b2e1e490728c4f189c36586d311c2146409e888307424cfc0a08a970fde0f2409d86ed114e1d5c2a087191f79220e09e85191105238652694fc91072c74b74856514151b4e09e851916a11b2e28c813d15ae4cfc36546278a3204f46308af514d2189c5018d388c4f57b428c813d15ea34a48728c608a2714dc1e3441fa17a35e21d0c6ed232d04f609e841f074226fc63d96e90aca28fa20fd5ed0743107c09e8eff07421b4c63b864518f5107e09e841f0a26189c369d33f028e2e4a313cb0b07422f4a289cacf18ee144c51f441f827a3bfc1d0841f267e051c6ae8c8b1b05107e3768753115e5d6c6458c7e87432b3c583933f0a625ba20c9d3cb233e590a09ecb29032604f4174c3d906a249ac1d0940d0e320ba21d0c6f907b20d4428d926b0e321c9c580419383262ca4c33813d07b20d443768eff082a298c599959f27ae4f2c0c682a1155a334c5d396a70e26357424b87af0382324c68f846f044e36620c9c13d16521bb44bf8eff082a189c62d83a116aa52f445f96e910ee064c66443a195a20e8461b8cd3190d0e8619583312c862f2a09ec13d137e0e8209ec3a1027a1bb477f841514c62da4a5e8d5d0da62e9c5d296c1155a2e2c5cf41938da61bb42ec873f03261d3c237841f22550e8609e851916aa0e8444186ed17a652f438996e9081e1b4c37d87af02d250b459195ed15b22384648856514852c8e6288c5311c3346c89548838dda2f4ca5e841514c61b4c37d8c4f15a22c8cb608b8b19090e8609e8b55165214641d08c5b0dda2f4ca5e840f0da61bec0b48c63285a3f0c4708c5c87432d545cb825b1106317c8c781931a7504f65a183a11dfe10542078409137e14640b4933f110e09a413786a3059619e43768b69297a1c4cb748d5d100624f45568141027a2d846498ba530f60a8497093cc99275b041d496e896c31764ac285690e9e21640c8921b0e8e4f3406582ac96872d841d08ca716861bb4a5e87130daa1ebc401942d2bda2b6435a987f05420e9c552819116992b66a1686fb15b2325c649940d0276639a1d0c3a1137e619c77f841516650e865b086ed1f0e1c4c40b8aa5164e0e845a74f87abda329e77f8415169530de11384ef186d2d865b089bf16892d8677f841516e92d662b8913a968355cc7c34b29965253045ac4b2996823bfc99f8415298204ecc3384bd16b62ca4a098a7d194e35745b04eff8dda5d7c36894e49deb15848dc4a478d462f8a520d38b08c128f651e8a408d973224523855f0d95298e3128a6298df188477a44fb806631ba1cfc3c5073d12d627d84b48c3b00a4b9842638c3a098a6adc61f1dfd0eb61d68d5a97cf199c5f351af83fe47c28d6c5a7317d04b602a812ca35313049a34429836610a225ac0ef096943beb20838a9d0316ec5fe4d439a1e52f268bc89d2e09338692f8736968353045a04c8b8d6a4a9a5dbcce129792c5635a947694fb0ae46a18a7d003e008ca098b9b0dce2c54a044b9b82d64e24243497f92fe52f2591cc7f082a322a531c40f02d128bec63957a8a3314649738519145e146c7404a2f8a321d0cb74870109d6)) (q (ReplayFast.packedGroup 6 0x35ac844821f2116130c8e1907f022e03328e1d10d22e2211c8dcc75f245103366b59089019a087c84584c3221a03cc8c5875b0eca0914425966ea33f06dc7fe518ba06a00ec886919c9ad7087c84584c3221a462c42388450ebe20cc3b48d6b20fe043408b81131e7240d475f803b233b52048464d6b843e422c1838303210641ec8cb8f39210a594498885710ae606cc6b58ffca32f042475f821f2116464e13e9084a317443410f908b01e613d4249908481a7087c845908f0986034c79c8109021a042c75f907f231645c48448d992109462e75f9035043e422c88680f3066a462a8b8d10d043e422c07984f5092245c28c5c05b108e210c3af8009000601c28b8d13b043e422c71586c12126559420240d3843e422c84784c3221a034c81a81111d7e00ec7d58d7b89324212069d08f03f2021410f908b0986443407991711062034c421857109ea124424a8d7aa2e3087410f85f91251443610f908b211a43b622790849f6f41fc783c6c12125380e7c684d1211135ee89d90889adb06ec8f096229a97087c360908a8fd31b0483f476388a64212345c731210513fe2a4908689a306cc0db8ffd025258c210fc21f1c5253aa19ac1872119087e8469085023641fc18481151d7e016c0878f390076021408c903501e6114ca40875b043e423c26881f91061087e079811b022a043c79c8119206a421475f803b08a6520410f87610f6e1d743b4875f030e016c83f80dd01b638ac19a8ffd036e07cc6a88d6d0136026411788c92b06422483d849105960f947c684cf0b0e52149e2908300b2421c1d786930d1659641fc92a522c618d219ac75d0ed21d6c842811b20fe0c2408a8ebf00b6043c79c803b010a046481a80f3066a352c418908303ea3f4c09784ff092e42242c597c1036206cc6b68649876641ea27fc09d01360b3c0d9949320f50cd6079811b022a043c79c8119206a421410f875d0ed2035471584cf0996421c84483f92aea64b424884ff2c2a509c7c6854324721924893888a843f1d8c3f4875d0ed21d7c83f83091d7e016c831961d2c12478c1698f8d092e06cc0db833521123ff410f81292b065a2c268908e967b40d475f8edf030247647c64b1d8e7a5efc99a873494af380c39445e38dea1cf42f14957ad8213aa30ec20b04850eae38d85130b9a0eaa11dcaad1696050450e413984762cf448f92b102710e7e3058fb68697410c35f411d873e50ec1e289570252023c057811d0696550c7e892611e0e46dc30e945e823b0e7ca1d83c512ae04a452b808f015e1bdc08e8fd11e0e4434abd83b52dee512208ec39f28760f144ab812914ae023c08e96bf0d660a1a08ed487062e0f141cf8957287604a452b86f7034a0474cc8439fa1da0e7c52b86f70c26449a52bcb1d0c265bbcc5d8fd114fe00da1cfca57073e0f142d580af03da43b4c5d86f70c2635ec09b9192a1db1a9c8769125221a0e7c24795d10b56634c6b389471af50e7e88686a70066008c1ff82bb048603acaca839e9af73f446bd4a4d8de622fc8cc87130ff60874526513d87921cdc39a85af0d56179c1f286c6a2571bc4ba54a4d8fea293288bc4f72ba12f2e0a09505044a2f2a7e2c2a11f8a15f2873c6f329b21b6447c4f498e8217e49f395b92e3a4afc7a490e721eb0de42a850e78e824f9c2fc95b91e92439a877c33702d1439e2a585510a4e079a872c64f064e52a2861cae5028e33427a4d64f228e00cc292854d04124db40b94b178b165fd2461c3f3092e230c58b809a98771bbc61d44078df6101cbad4b97972e3d22857c021306941de044933c88634c8c21890c30c8642126a7c5731a9d3d4683b90af05a63d4265cccb904f142f638088e30a312136376884ca1374f4c9ee4a798786445453c81a1217a426a658c6f7196142f63cf96bea1371a94359863a909b1c4cbbf94bc8bcb467491a435f828a15642f287ed109a0d7a824c73d2911325e0a082252c4d0d7e1af86db2f0d2e6e5348b9a96f7325c5bd49218dd224841ba85529fa309dc13a80369f8736bc0384fbd8dce43ba7c8c0fd00ed0b76193983710be193c1b982dc9f130c14b014f878932110e221876b103e484c1f8882d083a18fc8b847778e2e1dda7aec2491e0662520f7c1ef03d604a46e64f318e4e1c8c17e82ff062e3bba31bc6650c6d12de0468093096d3c862a191628d071bbc4f188a704ca22443414f0fa8121b9c0b54ef9882a5d22757c6f32bf93a8675085650abe2e82750ca1d0aae288274ec54522ad3a5e2a191569d1b126489e882c9d13036c06c83e29b5b4afc5c890491b5a2e142af8a189b5b57b49938b891706141427790469b3312fc2498ee08967045408484b29b270ec4a244d8381125482252c04100e2623407e90368947128c252420b84160834b8e41779d423d746c1817703063a5a6c1cf5d1d123a320bdce9d02f5357615982fc9a8b35e49ac82f69a7703bc93c4c5383de314c0f64d39a6723be2694d57b090d349695c90e10101347e89296ec9a370c6ca00429d853a6004a004d0b89b231fa673c66d2095273e21681550b62273a5fac4ed1a4928e65fa8a39185525464b389f912a2331e37993e4994f024c048966113f1325e1988b38992728441988a16856b0ad41314c9185fa529417f4c87878a3f4263fcd932f7d31f67988ff71e623c847b84c7ba8ce) (q (ReplayFast.packedGroup 6 0x21243b487b7036e2ff404d8001008a00ec00490631d7e488483f832d013d06de1028f8d022e40d406980d9036606dc8c54205843e422c1d6908f022e40d42ef84c3221a03cc0dd8a8b2109045e1d6908f019a037406c80db09e2045c79c907f040a3e342db879d0b760b2c167849520f63ff40ff825f058206e409192f08b7716dc3b580d901b603742788f39043e422c9bf90848b6f08147c680d901b603742788f3902223afc886875f246214d60c2908c840b034c1d6908f0fca3ff40ff80cd040a095406c80db01ba13c479c808502223afc01d811720fe087c84583ad211e130c88692291cbe1d74183830906061da4841909320f6357c1d782c10d220b2ca0d9088840b036406d80dd09e23ce40888ebf0076045c83f821f21164434079906324520b4c3ae87691af602720aed24d26fd034e1d680cd0dd2087c845857101a608147fe85910e461c9c2ce815d1e7206dc0dc90351f1a045c83f853500b2418c17f908505a612645984535819a15c406982051ffa057479c81b91f1a04ac1d6965725f505761d680cd0ae20814b2b8ffd01a606cc0859035036a3e34095815c840b034c0d9821f21160eb484784c3019a036409a93630352420c1da8351040a41ec29a8f39021204340858ebf20fe40d492c85df07ca1edc59e8daa8a6b033406981b3026a03640d483b520f602249b19083061a0eb484782050a6a3afc088903503763e34028957c8a6b087c84583ad211e130c886803b330d034e10f908b075a423c0698535206a1e3479c83ad1a96423a29ac21f21160eb484784c3019a03cc06c85df03f216ec84185351fa616dc40687b9046205f48464a8b89322a2c98845bb875a423c10f908b0b762ff41f2907f02263afcbe1908c8b770eb484781f9043e422c2ef84c30b751e3610f908b075a423c26180cd01b20434085907f206a177c0fc84d10a6a420c1f28e808a6b04c41bf817289a3087c84583ad211e042c81a85df021203cc7e98edf1b161ed43af84d089ff04947e94495819a1b9c37480db1c560b2c16784fe875b033410f908b210a14d41d68ebf311a1d6c3b08765104a1e2440c87b7109645ac8438549211a3f4c24a82f921063ff4c478201026a3e343c69035100b1f942b8858b2ca242223c6c5e1259636640d9968b21110eb629a9085221a087c84580f302260424088878d20fe3ce481a90870a9242347e985e103ea35b43608f8d212601441d6876b0eda480c42d87b705f215a46c58ffd0a5a06ccb5043ad843e422c715931126fe06cc0db82cb059e3ff483d83ad2ca914d629a8111206a1e348438549211a05f47e9478da10a042479c8047043e422c24c916b104e20cc3b48e8c8a6b421410f908b1d7e14d4843804107e21e3229ac5491ced13fe2d9907a89a33afc8868f90892b033417c96911ff90336842908d09a23afc24a8f39021640d40c3821f21161784086907f019a44346b584a50ec21d943db884b0d823664849908922e2033c6d583e50d1512562688ebf211a033410f908b210a125473b963d09fd1256842849501aa037406680db100a40d429a907f09a23afc886821f211648c4a65875b05960b4c167881920c641ec36093c5212619e434892412111125606a80dd019a036c40290350a6a41fc10f908b1e0e1244066821f2116125484485871c5655aa402d08509a23afc846803b221a52043b2884b0eba1da410f908b0bc2033406c849926223664b0a8e0289a34234066910d043e422c07980d90212044479c90350bc2421424c9145036606ec0db8f8d1ffa134440290890ae212fc4709650a28b042479c821f2116421424c9145210e423408890350bc2033488680f326221db43b887b7109613d4067930502fa464e2a48fd2a28b42348a290849d1b042479c8111206a58547c680f301b2026c74681b3036e15c48c5c8051ff94516088903502123ce410f908b0932451460b4e8d81e60364b0a809b2486380a6b5c1091d7e421c88680f3008201c43ad821f21160dae412916a819b087c845908f019a034e2ed908c819b423c066908701a63ce41b590351a97044475f803b043e422c261910d1f5633fe10f8d7b21150dae0428061043e422c261910d01e60dac00488431d190dae6a5821f2116130c8868d6b1d7e044c83f83070606420c83d8cff108e2114909876906d65f1c844436b843e422c07980db0d2235ecb04906304a64f141b582cb0766467c04f4cffa21a087c84580f31c5613d4248849519fe42226b5c21f2116130c88680f31ad6211c746cd7b09e935ae01d910d0ebe46726a5d0931a9641fc089811700c235ac10f908b0986443407986b11d1a42126b5cebf007640d4042821f21164434004875b2339034e0669087211e034c84481091d7e087c845908f221a4214261804109263eaa069c10b206a07e4086907f00c2087c84584c3221a03cc8cb875b0eca1d7c412884b16be034c27a86c120f60fbc248936b212533feabd936a81a7443410f908b098610aa066c21f2116423c26180d31ad642240668f390212043475f907f22e2211c3af9192819b423c0698d6b2112087c84584c3019a1dac3b8875f109645c483f81170226462c75f40cda11e034c6b5908907f203540668ebf0226044483f903506120c0c849907b26d61a44248916d2c1258542ce90631f1a61341298cfe819b) (ReplayFast.packedGroup 6 0xcb4283421f836601942ec804522ca1edc17c8d8b1ffa071c81a411787e2111402385d9008a5f34be7842f08565f1c845908f0c7e033c26790890be2424c81a931f059648ec83f82cf2b7e41ea032c0450482110408b908500ca087c0d982c30922129c79c8047062e0dae91880f5269d0b0e08b82c300c9087e03281170002087c25387d2843f045c120821f062f081475f423d899e566a10fcf39043e04a47fe824108820114918875b0f12049c1d6421f822e01942698241043e598c2208f39008a48c43ae87690002418c2848491299658241658de520fe49bc414406580ca4232034c549211d0196848800100ca01e475f9089022e0904220804508ae421c11e90890482045c22b9087098e4214000806500f23afc020805b011611040468069036607640e790351ffa03f4a4088d103e61d6c847883109ae085c0abc30101e101a602a821f02ae01968449085022e0904220804500023f4c848845708ba42348438ebf00820c5c03497c71e7220ac41787d322ca1d9424882f929022a147fe90350ae2081c0324317a10a01041208441008a06cc6a88f3903b2073c81a8ffd2616520211ec0691e71045e08b9084841320943c4842b002a489208bd08d2116090422080450002045c84785db0986082481a823d1fa601e475f988d11a21d940d9884b06d63b8211ec4c30bb6351c082804510e6203442487b909ea12546c54209800208247fe81c72d3d082684582091fa6090402282f908a245948438761311a12b475f42098002082403c823d062e3afa08bc4a5206a4a0c0008241094a40d42688fd32116011475f988d0eb61e2440c8805022d134603c95c4895b116c84844a5a11642342f08045144112560d9836a88a33c248b5436b8002124424c87d31e710c5e02281b303b24d4c79c4241843e0904275908c84830c5c380908d210a011400091432116113c2288ebf311a1d6c3b088250f1221748b5856d210e17842a490351fa6083417c8241038e3ff218bc7010002451c38b87190e360c5cb2f8ebe862f423c8469085008a0004715804108a60c5c81a836b0bb6422c5d2933300aa0764960436b808a4234842845314e50c5e2ee946f2901087e10f8ebf062e422c846836b1fa643b42968045210a50b4c46875b0f1212942f08494894b0114c11988c843f087c228c0012cbd0dae8468317211643b4846831721160dac843821f008a152484785db14e50dae8468317211614b422484a508a2178481a921106d5129628d91b4892b40d417c87e51ff9114684683172116112410f804514e5087e56283172122087c84393270882422c29680010fa60dae79c836b21090eb617c8fd286d745ac023849915b1087e9938441211614b4022800108b63afc842942d158a0104c46913b0fa61d748448a77103a087a19dc62502d10cd6c46849307e656f43ae4317a64e141418b9089088242141f9852d008a49ac2568f39008e125c20d881b104620943b297c72462421c196c4591d7d0c5e99382c38002134c284425f9c2615aa10fc3f30835045e17c8ffc80d30fd42638917246101160008045206a087c75f8e770412090c022903500d2422c10f8ebf211a06147c680012566076c71595ed036653747af85f1211e17d47fe81171e7200ec07a9711210a230c84484a3132d087e034908b013e081622e9090836f4a0c81a4117808a40d495c811680d301a495c8069008a40d408bc1171f1a484473b8ebe80d301a484241178a6a3afa069d4db152d01a60008069088211440408ebe80d33ce40229035022e06dc03480e1227d01a6022903501a63afc24c806905964dfc3b8884b1dc2176469c4069808a40d48df908301a63afc02d80fb010a000410281b326221d9c40c833b24de0c0418b831d106201a483d9093040207f484793cf1fa63ff4844812f27b64e02102c045206a46fc84180d31d7e016c24c80fb010a00041028845108620cc19d8301062e0c74418806920f6424c10081fd211e4f3c7e98ffd2f824222102cee10bb236d20dbc1171d7e41fc79c81b709321dac41a889b2c121b0416582cf20c6424c83d82531daa0c8c16190890cf249a20dbd1b91d7d045e79c81172121060e1b5881a822f0004040845b211a58f484340d3898a130c849860d211d011600083351d7e01147e9817524fa3e32066c499189501160228f8d0306423204fc0010101011619a8ebf00f2000606a80d9022e40d40008f3902123afc02281b3013e060459e8f8d00aa273a04fc0011e72042475f805b021a41fc1d6908f022e40d40fc821f2116177c06984c3019a443407980d9036e41ec04f82cb1f221f9c3ad876121061edc6c982351ffa0cbc96941b780b607e42618b5f0ebe3e4204fc0011e72042475f805b021a41fc1d6908f022e40d40fc821f2116177c26180cd0dce1ba407980db1c56097c16085b3075e3ff4841808707ca477a022c0011e72042475f8117043e443402287b50ebe027c2529084813f03340008f3902123afc086907f043e422c1d6908f0986045c81a81f9008a1edc92c907b04be134409880d901b6060459e8f8d06a2015416080a302a901160008f3909a2043483f8109075a423c08b903503f2087c84585df019a03cc06c8bfd04620f94841837f167900061d6908f022e40d410f908b0bbe130c88680f3010a33fc27a88451086)))) (q (q (ReplayFast.packedGroup 6 0x106c00b815726ae072481a85e11321055e33c830107320af4157907a820f0024847858b09ba024c000812f03624d341a88384817b207c4238c168013030c84581391e7242340328f8d008a176c05e8107039240d40fc810504621ed490192191fa6083c84281050bb601140fc82310f6a216c3c187b1012611a40328f8d0002113c6bf800b001a0fdc0ab8008820f02f409c8f3908d2030c845819f211a01947c6938b210a57542988aac817b04e479c84690186422c0cf804f211a176c261809300ca3e34022800103664e2c2489085009614c422780bd09ea211c9099203103e216cbe792190836108c2b790871fa60fbc1d384db270a16c41c240bd8186422c84681391e7206cc234819f2716421422780651f1a012c24887c10bb6130c0c68045017a02ec0828107206a41fc8a982e3243a3f4c83d9063049642ec8be8646833f3afc080806e818704e479c8469000238ac26984a7047a423c06181b3271602ccb358ebf00de008c07f80fd091241fc81a86a305da44e4b4f40c38856163400081391e7208f484784a7211a030c0cf8207271640d475f88d12109030e215858500ca504c00081391e7208f484784a709a642342348f8d0e8a030c9c580b32cd65d4475f806f003e008c842813d01fe06a42448531163241fc1e086a32e12529a061c42b000204e479c823d211e129c269908d012611a40e48947206a07e4061848906523afc07e806e865319e4180804f2a2600dc16582b3048e40e483d82ad1b9e0ca2061c5dd00ca3e3402283ef07f242148438531088a030a215c00102723ce411e908f094e134c84680651f1a0114bd4913b090e0724842908707de40d42988445099908f625380930b16084c58b83fd0066008c30f91b7016a1adc9e84139a11a01947c680450002025409c9035037612b400a908f09a608f47fe858b04261d14842853108563f4c0908ff309223282215c58b2f8212540d883c32722302a11ec139206a12b484780651f1a06ec00a908d065a085c10187830855080e3da823c827311a410184cf211e08340008ebf211a024c03284a51ffa162c6b380150366443c0d581350271129607a80651f1a06e41d642038406129422c809e894b080c84284db012a01947c680012116005424c81b303723ff48a9891f1fa612948479575325a162c3bb956126ad129607d84c30949080e8438203098342340328f8d008a4214a0698ea8407081410142efa432459cbe74203a10e42340328f8d008a422c00a81b303723ff48a98fd32292423c2ed84c104060bba256c469099e01947c68043211a011400080f703f206ec2ee9321002a08c424887b5210a484cbe7908708b212b2267cebf01ea01ba256c4db0a0d11560ec988680df423484480651f1a3afc01e804500de422c22a85db00e21d8442e945121090fde12288250986176c844804509b6137c8439093327a1904a47856d0d621c142da83f725a622b2037d08d1d7e0004269806f0a1201947c6803d008a000424884a71e724214229836b036606ec0dc90352d3e3ff2066c53114dd01be2ec908d00ca3e3475f803d008a01bc3b0885d28a6421200ad08b210a0054227908c802b422c842804500ca3e3484693110ed61e0c07d853125fa0054066444988924232252c08500ca3e3402280010242080c8ed962106021e2c48f87692c2a40d224ad6f3323e06c2228cfd3086301947c696230f161da4b0a8497210910beb118fd2885701947c681b50246011484692fd210908f6000874509a601947c6879d258e08f483f882906363a6a11ec1f300021d141949093008a040c118908d210a01947c68123008a0cb497e85dd0efe423c4128549047a421a194c045063a0ca483f831721050eb64649084865b01947e98f8d0246011484292fd26121dfa18bc103253d0bbe09095fa858701947c68123008a0906842821faf9e250c97e4069b11a499c6cc406580d24acc03241d988ae42420d3c041290101a603280691e72069c0ec85a52c55069e84280691e72076481a81cf1ffa07cc03281b30bb201140d38ebf008203f411887b50ebe01c40dbc4532119069e0348f3900aa00049a080691e7201540328001210e4dc484283f1211a01840348f3903b240d40e78ffd03e6021c0f08055036601940008e2b016a069c17782eb292a17bc831907b211e013412597cf104e1d1c03c84fe834f1764022800120fe040c11887b524265f3c84784d7040a141a08bc44d211901a6842806901ea03dc0db8ebe80d342340d98001022e3f4c03481a71ffa011c03285d9008a114c1b593531aa248c4248908b21121d8426987b721ba40d42f8985d1ebe033e89d854a80d3045c7e981b300ca176402280011c56071c0e8903500d2421c222821f0922126424b908b211201e475f88d12462423c3ad87610bde162c41287b712d608c434380cf0861087e023804500020dac0d3c0791d7d01a60e39035022e3f4c02381b300ca176402281a70922026c3b687b7046207e403441a7838e40d40478047036601942ec80450002069c04d87670eda20643db8231019e07e40fb908f21061384aba87e109624224a9e9244834f126424b908b0482422208bc065008e06cc022821f10561db408b93110136421c8458491092e422489d857104823ff40fd81a6848313540d980012aea071c847903511a2) (q (ReplayFast.packedGroup 6 0x421c05a821f211902d60328f8d036606ecc548f38816700248448007099201947c6816d1e0a083c2ec8ffd036a353a037c001060e0c0c184908320f6424c04892ce80bb0024844908500ca3e34003962300ba3afc2188f392b2601947c6812100124224264804508821164037908680bb45943b0806519de3e32005c08f00020c0407884d921260c5418786492105001e004908900ca3e34847908d000e131c26590872126002c02e8ebf007a52043ad87890a9210ba02ed08f0012422400384c7210e12fc8458459210a1524009c0651f1a42342988009211201147e981212b26030c79c400ba11a000422087631d7e42448ea964e800f421484680070ec63afc84780092112111484380b51e72152422840078016424c003908303ee423484780092112022c0328f8d0002017475f803d01fa004c186893b04263ff40da83ac80bb002c84980072106423c00080bf00ba02cc183830d20fe24ec9ba80651f1a423c00590930002001c84180bf00ba02cc186893b04263ff40da812303ee423484588cb210901768478061210e01748c940b3a11e002c84984e5000e420c0fb908d0012422404580651f1a011400092170eea20c440f87690f62041c79c808d009e02f40d981b501663ff4248821301e20c7483f83e5046a17642f0908b2266421cb7d9084817b07dc004908901161dd43b488310f62041c79c8045260a02f4845410783ee01947c68045037602c49cd8317059648ec83f400b80164212009c05b238a5202005c00721060c540fb908d0012422404580651f1a011429880b71d7e004c02e800b00c23f4c84380c31e7202d4083849109264e2c845961308b226ba083c00921120fcc0328f8d0096011420d881b104220643c28473029a15c40d981b52de63ff2061c4971fe5004e004908901164234003908303ee0c5405b8ebf00ca3e3400980b51e7203dc24b98930ee9004e004908901164234003908303ee0c5405b8ebf002602fe08280f721163ce405ed56f2121004e0049089011607dc18a80b71d7e0fcc0328f8d0a62012c02292170eea4ebc3c1881f24361ec420d8491092e3ce4027938b2a2606cc165831725fa41fc0099495289641ea05bc05b08a603f48e281a6800f42348478009211201947c68001043202dc26b852120f64214025853107e6001c75f805b08a603f40d3875b0eba1d7c40c881d0836125c79c808d0962424c83b88cd03e607d42b88ffd1fa606c409783d52699001e0328f8d211a4214298908f001242240228001000e424c8a784b11e72023c24b8ff302463ff2003c0651f1a4214025908f0432000405b84d70a4241ec10e800921120c3c003849b011e02347fe81e51ed63ce446784972391001e004908920f619ec842800120fe424422e920920c651143eb88372522001a05bc0b11e724234845908f001242240328f8d016e421c8428493017a124cb7d40b780020234258909304321384078831b0fd102d62209592816301947c681bb002901beb0f8793105e4c8a004d085016e06cc05a83f909b601bc0048ffd0162423c0ff80651f1a048c09c8f39211a011497e877f0f121e6490c81991fa615c424384a72116232c05f40b782723ce4037804f0162423c0048ffd211a01947c68045000202cc253908b210a113c2ed85310ad201947c68123008a216442b91cf0f124bf490c81b5020d02d609c8f3900de013c84680651f1a000484380b501661244253908b0186421205ac0b1211e423484380651f1a00247fe8123008a06cc120406f8162423c0048ffd02723ce484684691d7e01bc0cf80ff211641fc2538455067e421c22680b503660b0a05ac0651f1a011409e90850a62097cbe740b180ca3e340048ffd024604e479c908d000202d4253908b210a02c405780b71d7e04043c081b5226e40d205bc0b502723ce484284a72116124484680651f1a02dc0619086820f3f4c05fd1bb206902de05a81391e7202c405684a707f2422c848845b1166593c7db40b180ca04e479c80b52baa42140008f8d00123ff40918491094e422c05b80b10366011484692fd0f0a1d84c468ebf0f0e208cb7d9087013f424422d809e816f01947c6908d0a62012c2278045009e015c75f9063311a1d7440e91cf0846328c0a740b589ba01947c680091ffa048c09c8f39211a01140009085020e02dc05a95130366008c75f92fd1192121c3bf80bf0ae24c5a083c0651f1a421402584dd00123ff4091808702723ce4846804500020b2c0838023009e015c243836f1d7e418c2b8867900b6114c697903507220c04159907b04960ab43e8875f0e9262341f8908b08aa421a083d0850b0e13740328f8d00123ff409181391e72423402280011c5602cc0d992fd0efe1e640ab903503be041c2458d652ff215c40cc81fb03fa3f4c841931d03cd055e0328f8d211a00247fe8123008a4bf43c181f31196422c10182170659041e33c83c503663ff403280011c5619844c98391056641ec998872f2105030e0c196fa801304e479c80930002002484784dd0b16084c07880c303665a2c0d68031003e00cc09a80b301623b649e584ab05620f04258831b2a922bfa061c0c32116423409c8f390012423c26e858b210a113c0328f8d0a62012c1098001012603c402281071fa6048497e877f0f0e1f3441288232f9a421c89d992d0922) (ReplayFast.packedGroup 6 0x4c5da833904f6244402ec04b046d004e596800906622c9c0278017138a004a004c017165a59f4a1083a107da0f9c1e4935500122ed2027c04f16f6005c13d8339072e41bc51185650abe2ed45d1804b24d5013eb7480168097168c2d2813c802f0ce413d939f1fba0e5c83740159892214a009d33f0ef62cca004c5e12dd1001e004801300020d9400384411da200547a7805d213d002600380130012012c59486f700ae1accc0891bd04f216c48ab83890a8e119200ac0071da2004c299800900020d94312844124ae3d3c90590c1007648a443890b90eb61d7485690cb23de2074182828d0512005c20e84912e7256fc00a404b802600041b28007011e0244041808d01263d3c768909f2196404c07a830b009e012c7ef90d703f60494950405d9fc648a2027c007002614cc49980010122427c1858ed1011a3d3c07a808f2026024c86598bb00be56e40258015194e59842a488f321a243542b291ae8097038c07080df01aa004c299834a8027004c004843917cd004e004825125aa47040098dc70c69004e0049679000e52a40708251297252d42208c7700ae016413b940d1e9e3b447cf9533145606cc45e818521a10026c2785192cea56e45e08743177e18f4391926b1752002466e9545112250aa004d84f0a3256e431e872324d62ea437886390c2e1b9cb3a8bc10e862efc356860b2b5e2cfc0f8818d00123bcc66d8b6e8013146480d8ab7284a2d5a003c0090026001c31c863d0e86185c38b92d528ce1cd2024c53721bd001e95c8013309e1464b3a95b90a662efc003886d0c7218f4ad7872324d6014419c8a2917822ea459f8b570d5a05147a89185172d001e5df80db01ba045435f8007173a5ce453b40138026195429980530dee21b406a80db01ba04543599811241618d435f87170e6609e474b845e808b2efc50683a91f39006601580311161001e0038015afc2435a009c65500122ca4905803300a656e495c886d01ba04547e586a713be1224005d2b9097a29dc5ce4009ab720e5a000d085211a002c22080651f1a001c75f803d0002002484480450a620cd40ec908a8017001c75f9085036e42140328f8d008a4234a0680cc800f027c000d0870002001c10284c0800f421c75f811700ca3e3401e80092112421c02297c7105e1d9403a40018002421c22084c08003000400390350366005479c908b0016006408080128033002484490872f8e20bc3b28001000e40d40d980151e72002c0328f8d008a4ff4009d1bb1d7d0006003903500024544005cfd3210e002c84780651f1a423417790848017421c00490891fa6002c02580190f161da43cd97c7002601740d9804f00923ff2027c1b3000e40d40328f8d011e07243068f3920fe010c07c809a8093001c81a820d000224ec83d80651f1a0484997868a8027421c004908907ea131c7e9800b009610cc00c878b106611d430592432f8e110400980651f1a0484030808b000238a48498641255a418c0248747049a013c2ba8ffc80bb001c02e9034809f01840049089011601947c6812107ea01243a38007206a013c02ed3370892422a027c0651f1a01248e78769000e40d402281b30392052c79c8267014100660049089210e3f4c005804b2f8e11041fa84c7002601947c6812100c2022c02280012c5e587c17c988f06ca423c7fe9083255a418c024801908ea20d43a4824b288241ea00cc001011e12c40048018809701947c68121001242241fa84c7008a0004413882b1066459423a962f2c3e0be4c478365211e3ff4841808f09620066a20953c80273f4c8438009211201947c680451d7e00f4a9f80132f8d002e0328f8d1fa600248449087098e01142489085092e3ce40058ebf2a7e012c9918013905620bc8b2876528fa5882005c0651f1a04840049089098e001c81a8045009e4e2c8d181b31ffa42340fd844525fa08243bf4007a10a004c00580b11e72001c84585df001242240228069149d004e003800b2116177c0828009211213240328f8d0882421402583f3092613d4423881f2f5a4232005c00b001242248428007099207e404580651f1a423429880b71d7e00647fe805d0ae201bc00996f32c2602cc2229087226642348428009211201947c6800700323ff4037808b099207e400580b71d7e004c02e85712de606c484883c3043a55bc9c840b3808a29ba037c0092112022c8428007099207e400580b71d7e01947c6853107e601142208459099a421a02ed085000e42340328f8d0a621774022805d10ae01bc220856880df423402e885700ca3e340049089000e421426485310bba0fcc0228001126a15a443784451066421c23984d5252101760049089000e091449a4019824606d42b98d7f2c1e4832005c0c100163afc00c8ebf210a001c0328f8d008a42342ee853108a629cca7e8a6e803301947c690850096001c022844100e21d8442e908d0bba5142005c009211242141f9800700ca3e34022800b0882116484390f32119002e02e8fd3000e16bc00480651f1a00640918ffd041e002c0d892dd2709006602e8fd300de41fc8a0906301960304842800703f2002484480651f1a011400080b320f60c34187824b2106424c00c92cf1e0a1edc047808d0bb2612411840b380ba3f4c037907f0602421400380651f1a011404880b321260c5484182151156))) (q (ReplayFast.packedGroup 6 0x3acc7558ea31d6e39fc75a804700be0924ac783f3031e45ea218c42d02b210fca1a851b1d090fc61f88158885f04c4b66406598221c8c032442b85fe014c8eb4423acfe517a20ed0f121fe190c84b441b8de65d32207c4f910e9100e3778c3c88030f3c08c817687ef1a3c35f43f5863a346a1f8c51b1ded0fbe1058dc0809f013c7df43d5a0a23acc0bf8fc6875b3aec7f78fcc87234994cc14385870a27f45168227146d0e165608bf315790df6aac940c86df0514895436ba4662db219fc4ef0de250ac898875722790cd69c69470865b1814585432984da51ca183c3c513250c0eb87848885db4624ba742c384ca213211dc6f30efa53ec389832b04ca200c83982f6840b1bcc67c42038476050c0a28aa4827f0b5407cc8dd0406081407c8a2905da33ec75040f981f2288c161820517162f4c5138a1d1436284c37788db11ae4574403826f016209a4895860931f6051c09f8749301e1dac51090172956478caa34205860608141764303942616a4102911114510bb651480f914460b0c44142038606080c09d80f914460b0c50d86ef040a28745c598fb2f0260fc2978a1f10f602c4ac2859f078a288480b85e9043a5e72102c73d01f2288c1618a1b14260bb45128759042a103c5e9915d144e02c4351820528450c0e07c8a230f2a28a2101c329281a03e451182c31436284c46e830314520c1c19482ed144a1f8c1018215081e57c45e994191422289c41d889f148d080e07c8a230586286c1768a2511ba19a4101432981f2288c1618a13143a2e2c8954307860628a407c8a2302b20b0c50d82ed144a284c1838a21202e1cf43ac8215081e2d0a183c6ef191a0854207972286075adc50942c394260b0c5148303184e285c1618a2901f2288c18187091172205c509986714220c1c52f89b886070b0c51480f914460c1c2d583030276150450e85311dfd0c1e19483070e325ee4181c2c306050ca61618a29142663ec99f430793f60b0c51480f91446284cc338a110d520c1c50a83c125562874c7d81592ea637f408b8ea0860f284c1a288f902765754c7d42c385860c1c51042c38dea284c07c873d06520a9c62782c314290ca650989fb065228541a28a1331ca23e45538a1c86531764c778a17142603e451186ef0ea6229c8cc880f079231241f6940104ca02c419586ab0a2e1aa41e08cb3144d0c5e3778712861f181c341430d8ab646aa177c5a519ed03e607c95ed01f2237450e82ef14520c3428c8265142633ec57189fa861b03e4183c5a311ba08da177ca1d0de203e40cb821511ba0bbc276839b14350bbe66580f985de1cf407c8a1d1442065c10a85550de203a207cc2ef283a56e43328ac5144a4c9c5368a130de653a435680f9144d0bbe177940d02760c0e514933f14250c06132813b3182146217cc7550a310bbe5148ea105de14641328a291b2e284a177ca291d4228745108a132eaa27ec08e83970672324c85542ed8c0a2b147808a1315ea124430286ef2bda288480b874d29d23c048c486ad04ca50345138a7d027648d450a42c3816253ea012c7171922009215ec03b06d5006600f80188567017c6c142af826a575a146c6a31ab90a2628d840284cf1864584425f8c2218da126c2111b25092e0489106848b1b7c8ad4241826e3db20d1c59d034508f662f8a54846b2f9c3a14233828e14440c88dbf0c5a6432118d4070025087e0a097b6842b286410a891d19f62e245b881b7168e085439e835f158a2e1210acaab043e2dc450c823f04622e240b481b70e7a08543aa8b8506be2d1a118cb89044e06dc39e8b830a0a13bc70a969d0ea6227489e421f836e0336bf385c5254e03347a44215955609945a386f314320504afe420f9b925e8a0dbc1b71722083c132851902d1083e5a3884d172106de1078b8902d233f429b820f17121cfc5b885a317221bb459781b731b6508410e9684841f17645c48b71143208ac107823f072e36b2107cb71171208ac5c88169023a636c5974209807e525c7c442078c16240a102c757107a22243f8840f0c062f8a101c7110cbe0e320ffc3410dd507d6c598411236507c639e850083cf440c119870683bf222caea41d9882a2b145d041cf8a3619fa0e4d8c705c106ee2ff98b0836f55dc5b8405b80b647e20dad7392bf1069e3568c38833f0e5c52d40fb81f62a2a0ccc0f528b64dda0c1ca3b17aa051460f415789222efc64e8157314251520abcc9d0d461be40ab83c51c96326cb568d1682af1ae462a8bbf15b63c7c64a8191193a1814b3e896728aa54ec38994e902d21ebc27384ef0932070464d821d0e7e3d4c2e58600829f256c66f414d8d6e100209cc141164104cebe48518824b12443134123872e2b5a090c73d2f260f641a88f4c822f168c7a3410789ce0994025936e81fb534495a40f98c26146c3cf968d22de14f206fc6f70c261e7cb77827505723b7435740cfaf7e342c7a440cda57e1bd42e29355019648bc09980332c9e152a065c5512fe61934b3b40c3828e44aa05fca81154102f602c8ebc816f0d4440540b592c253ec4c540b38c2a18ea058caf514450286c6295bb1ae9027e0c683c92b41026e02a8129039e055203ac6ef225101be2ac837c80d3617406740658f663492030d5410a31013e7dc8eaa802f0cc45a240138012013c4bf801680132cb40048331002e) (q (ReplayFast.packedGroup 6 0x5dc07c40d18c3e184c310853700be054c11f867301c1017e01b84af02a9011eb4686210c3e017c06881670c263a6435185370a360b2c37c80d3187e2944abf803900a2015429d95ed02a646cc1468b030e32057c347869302261c3c9af804724b6500208fcb4f142627fc1128aca80b73fa48158f251d5240bc813903103fa0c4402d4047847e0d94296826708820cf40cf80f3036a03e402783ad0626580c3e191ef0ed21d6c0398e7f1512011c04c4113827a08fc1cb80d52082411479484971739034629b851b0df26364abf815301a102d66b480f918ea34146b88c971609017e0b7968d04ce110428d854d0c3e0544a1691b32fea5fa427095ed0252047c00f802b0c42184c74c836505961be405a823f1f7a0c6cc5a849b1a261cc46b180f30226519c9d1819f036a03e41ea804f075a013402f82490626580c3e191ef0ed21ef43a3875b04e610241f98073013a3a0a0daca991e4a3aa48168dc32061067eaf698ee82cf1a8c29b851b0df241b4a0482b90252026c4458b0281c30e5c7f840d18d466364216888b07ae055205ac16f06aa00c429b851b0df20d94b3f80b5088257b493597e90ef208fc391871917ae035c61f870d15fe0bfcb46868f2572115cc7780f915320eb40278fc104121b0475b40b582de0d54019801f005600c428d86f9016a49ac38c97e90a7a1e3ca58870c816b007c03f95ed047e59fc0b783550df2035c1cb80d1070e5b2c05a813d01aa37140b440b5843259fc01885370baa02d206bc16f06aa00c40cf98f881ab3c4454e40d18a4e0d54c878b28816b1aa417f8aff014e1482047d3ab2fca06a2030c197008a633c03083c93176023c05a89a912ce263c4a885370d4e08ea047c94b2b76634c2d59475011e0e84a5e86fb13d6268c3f78906811f26a4c6b89f280c30114c5d80e100c2252c68c98d280c3065c02294bb319e038c06a80930122023c1b2850900c202d44b389f313ce263c4e58345284611bc27788f9107a428c80e93bd1806436a05ac23501690186c5d8b55131a01844fc40b58a320994a5e86fb0169011602287430f3e065c1cb8167036a03441a880271b1e5a1c1c38727075652e43d1816f02e216e2068c0450f3e1d0c0cb839702ce06d437b80d1250e18ec38b87230d4a413439b84e924d614642e683831952036c5ab83410486553452588f881a301143a18197072e059c0da83390dee1b9430b8615048a0344637816f02e260dc96a80db0e6a1cec12187190e3617341c188a524d605647d080d6836b14dc14386a7218e03420b3c0450e861e7c0cb83c907b2059c3538c5f290606d20b3c39705ae4c9c7d0816685af14640b341b58a6e35120b3c339273e39049cf91311701011602283d9036a00c437b802104ae00d42fe93ab04a214cc62f91570702065c1f083df05ae48bc2a3945f064a08fc1bf8f6b2572059c230437f9f42117a192c32508c24ae48a581e4864b13dc4e8941f03c90b5e0da825106a6065c1cb8388836b01140da82d70dee184c202869f2a620f7ca548c0907020f841ec8197072e0c94289967108a21cc439797a30e5260942d68aa91fa10b5e37b8613080a0f841ef83d906fe4c7444a854700a62b8416b4451afe6067a192c1b5008a0f841ef83d9064a015c16b84f722350c9602281b5181232c401b86e906fe115216bc02304ee0b0467441b5832e0e04a3a804507c20f7c1ec83c904ca0c940da845108ba116413b8397000e199c7d082d688b31bdc9438cb108b200da22ed11718e5114637b84058a46173498e854c836b1bdc0cb8381008a0f64192928707c206a422e84510a46173420298cb263a06d222ec3e107be065c37b894b0d4a13dc22e86eb112a067c0298c3688bb0f841ef84f70dd20dfcbf985d508ba008c02b89de88bb270422ac4350a9d114602283d90dee065c1c08451064a4a1c1f081a90792115465889c108b31ba41bf84351c9a25c42a94455847e51d4132827700ae0e5c7b582d7140a5ba2228c381032e1bdc192928728bd0e0602281970dee5034562851b00b2455c11a916f2b2a05bc0cf40458dee011437286e70c221854309838124d6503438c888b02de32ba1c0c045032e0c96a3a861304ca0c941c08a13169e1d4c40788af08a23324384445198ce33045ea4381a8ea0e04013884d149657f21c0c38129f629746cb4381870253ec6128a60864b184430b8277072e31da022c045032e09dc02c940d064a016411a940d08a10af60dc82bc88a30994b9b84512dd10c9619c805900a64e7c192441d8e321c6c4514381991e53ec6864325872e42ac8538f951d8214c40c28a8c808b1bdc0cb845512da46f435380452a6252a41c08373064901160cb8455086a1494022854a81af08fc5258f791f363e541f28eb0808b14cc37b9287086a39348de98110d4e14dc29280d712da0d440cb85af0b9a0e0c3a58397281a116438c872b223208fc02284652572117417d88c71ed6117c50286570839119623084e7244e3dac22f8a050df6301c43e8a0888bf292cc428f9c88b31a9c39a88d92b7e0bec230922702da612a22ac6f7250e16c401b825129a90b5e9cf82d688a3213468142d7914e44c43ef82d717f108d621c8234889f3e1c9bf444984a24e0a219cbb501620894b234431b01a5a0417b43f182b24ae494181ee831f10c41f840479ac6) (ReplayFast.packedGroup 6 0x1f62d495ed014d01ee29b80692bda16a400d8f430df2011c01281c90a3601ec03e847f1d16090c01b8151014f26b488c980680fb006c35180690df2011c01281c92bda14dc28d8bcf02a6054404d807900bd01ee03486f90a36521c08e93f305e501a600d807d1d3201a4023800b00561be401281c90a6e01ecc6c86b5207200dc09a8e8b014e1a8c9cb93272275029e351987b0d6a61a4c61867680fb011c005807c80f7011c005807b00fb146c0c7853c80f701a437c8047003600940e4802b0d4657b400585370d6a61ecac3861920720b7c01b842f224e0e5411f807d1d1e03e2034c0250056006caf6800b008e146c37c8021003e0d6c3758e9900d203449864069801600ac00d8047004a008400f835b0df2146c375861302d20c7caf6850500d2146c029805127163cc429f4069872a34aa012c01b057255cc35195ed0016011c29b851b0df200942d382291b3a145c6ad91572f2e194c81994cd0b821cbc03d8b8e804b006c15c86a30a6e01a4c3b802528120eec373945c804b006c03480e70486002caf68505005655cc014866d008e0e5429b85a91e860b2c0ce80250dce0abc0b58a632276028c574402580d2068400d85372bda16a47a186a330ee146c37c82e12afe059c0549797004901ee15c96f328120eec1ac83dd02e501a628d80690b3614ea034c01b0a3600bc38c853a805f0ae435187f919c23d541ee8731204a01a4787402ba57e011c1c6401b808e039402384bd008e146c37c801b0056173c07393f308fa455c0d1402b803616a4af6800b008e146c1ca802b1a3e57448808a9b02f62f3c964807b1fb63b340bf90cc805700ac00d95ed001600bc28280ad023a029a017c01b008e0e542d495ed0016146c0179101153602fc0bd90c91a6e08ac6e58db908de3642056d5ed0016146c37c93330a0a50ec4c19543290e054444591b7076a4282053d5ed0016146c19580a705b62c942a540a7803657b4005802f220259f4a10402f808e146c35480af1a7a545a015c01b0b5257b429b8f42803757b40058047072a08fc06a80bf008e0e54af6823f01aa006c015802f02aa5752017c1292ba900aeaf6800b0a36008405f85a70d5202d405684bb2f2e46b45d2401babda035411f8047072a3a2c00d95ed001602fc35480d2803757b406a823f008e0e5400585370df200ac00d86e7306200bc2bb851f017d00be29b95ed008e0e54015801b1d16035411f8fed00163de40179593014e04540a08a59022629aa08acb6118a9044e7089198814f0e545078ae515f22bb474783cb026242a481f402f9c223dac5728af929922bb2015c23f005e02340158f6b1219006e37c851b0dd63a2caf680d5047e011c1ca800b0226045428f8ce70b4e1aa4af6800b00361acc09393072b5a2e3c05391550baa142c8bf411581aa08fc1ca8a9b1d9e4112089c00b2bda011c1ca823f01aa02fc2d386f92bda0e5411f80d50a36150475c904a817f1414880904680f3497417f402b805a00ac02f400ba81a01e402c942d158a4c9c023851b085a565409388bb017e002c89d8f6480175034562916f0016119c318968c80175034935871928d20e54562916f264e433c00540bf958a01e4a0688bb0a360164aca8127085a011c935871928d20e54af6823f285a4c9c4cb8113017e0b5408a92ec82275034562807922de433a05fc395047e12f405f80d5208901e69358719008e51a4993940d158a0914af6942d085a044c89d97f5090e01e44cd411399d6044a122c53724d61c8c5629327281a1c6402382ff27161f4c3ea80d923b204fca34839480f3154406e8078848700d40da4235874e2eda0dac6a30c4206d20fec6a304fe095c0dac2b7033d055e01b857730d9011e023815700b250320abc51b0df2001c1798047958a146c29d940d264e011c29b851b0df21c8c1748156835f33341ec873482af055c20f40d38b4e349a003c00701a60e5a02dc51b286e0182003c05b2d1a146c20580d3008e1be40d79327281a50dca168ac51dda001c3c8816f02aa18c402a8112835f14dc37c805b0a36102cb4686170c2a1a9c0698c6115f631ba0bdcc69017e43220b8c73d0e5105b68cd8b6c82af008458340d380b6011c29b851b24d62b148d9940d285a1c8c38c870f0e1a5a348578f0d18b6107c0ab8d210c96034c82f41578a6e102c43c8c3f2526034e92d80b680b71b9c1aa80d32d72016a027c9710916137c02740d3958a0d541a98351008e14dc28d86f9264e503429d80d30e46107a05ac5370a361aa4056930d00b235e2027c35306aa00dc21d861b159a3b6a023c04f008e0d5402dd40d0a365652027d327281a011c1a8815300b21a8c373956d00aa3c7c0d7853705fe0cac14695ed00a200e409d82cb016a49ac38c870f06ea0dcc1b8935f2e1a44ec34a86ab009e539c56a404f847e3ed41b2805b01f205ec02783112cb609243e187c70f7a202413883d1287a0f4a05ad40d008e0d440a980590d461b9cab680551e3e14dc17f95ed00a2008c00e851b016a266c34a8157087210dca53866f170d055e2a7846102e205b205ac04706a2503402c86a30dce55b40a98f1f027a57b40288023068202d40ab913b0369055e351813b0d2a1aac35188f925e6055c64141b5afea265c490419f997a1a5a03ed59321c201f20afc3e130c1011e023940c81c3))))) (q (q (q (ReplayFast.packedGroup 6 0x3439e87d902ca248c379808701165be2084c08701164ed44328d80815f05145d040a7801a0f0c053400d815e1bd4041808701121cf4098970f02520034b8e97bf27b2498c084900f00223a2451780671fd65284900808701121a1c9139251201640042ef899d06622512008c3e10021042634882828023020c0788365010e0224900900309e20424086837906ee22a2006c00d280204a40578131026e4804b87873d0dea020c04380892806618456287d903ba3fac00881432dbe631c8aa41438d6e0724052848680230224043920128064014a0086f525723a94008868d24a24a1c80086dd192606047b440118112021c80192010176032406280c72dbe00448b6915506ea401c2e197111eb645e2006c129015e04c409b92012e1e1bd40418219001a1734b8c96dd22aa02945b398c6801b04c405781290e6204dc900970f0e7a1bd40d9800d018a021c04485cd200a1f640ee8f551fd616ac96f84a703c2402c7b488cb201904deb87873d0dea021c042911f05061a4c3489401043260942908587014a3c5479185430cc65a0c78e412982621cf405786f502520a0c34897bf28021f24c1241298262050cb87873d015e1bd40d980bb001a000c0628087010a02246f487d9026e162c109858903620e0ca248abb1a521bac78981290b564b7c34680050396500479383c92c4605d43c59203239e1ed40a5822f28f24f3449c4137ae1e1cf437a808501125c74bdf93d904220f8cb258f3d2c920dc478986eb0d1a2aecada81d103960014793817501f104c639e80af0dea04dc098814f015e1cf4043808b01124024141832102a21f6413041518116021c0449009015e053c39e81370dea1cc4891902103ba3fd480f85dd1259053e05781370e7a1bd4043808b011250040a79009202a0a0c891918503ba49447fa901107ca24620a7c0af026e050e39e86f5026307540eb8130826f1cf437a808b010a02247a08d63050604dcb8e94010b12448c8c29442826f021404580891e82358c8c182110062023a057c6f50116021404480af0286053c0b481511e82358cb8e97bf27b24eac1268031026e651c1644151ae1e05a40a78143015e05c40c783c52402068c0a8954324c206d20a8c151240106d68db8033025244fca1d8486834703ac18e92d71575063e0b497be82e305a40a7814327725efa0b4c143015e05a40768213041a085c6b18983194105a60a1814f015e1bd404380850112313c0b489712fea00ccabd81c907063c5c78c93b906e250020b4c6f5011602140448f411ac646dca24858900621bac015873d034607a430989e91342257c4e9835f11dd053e2f18143015e1bd40a7970f2e3234a415c8169076248020b4c7a1005226ecab28b9a829f02bc042814f000a050c04580891e82358c1d982b91ac60f1437a808701160214044873d2e3a50042d786ab0fb21ca40e68f2f02d223b44738a7b11e105a60458085261d053e0a780af1ac6074c1e286f50fb205c20a7c143015e05a426e814f0f4200a4241805903f905a624587a1048600a49d14143878a029e37a873d014d02be1e286f50e7a029c0b4873d028602bc1e286f5010e022c044818f034616a4c3b899305ce5c6480441a3810e02240d181b5130e4f344ae41b5810e022c62193b48347021c0448985279a25620c7c1690e7a021c045818f131227744af893d0fb22004c3b8869276a274a0c7c1690e7a050c05180af0dea1a9c62f81dd031e068c172879e8347317c0c786130d4e1bd4041931b033e527cabd970f0d72086cc63418f8e7a021c04580892e3207a480441698e7a050c05180a9015e0f1437a8083010e022c044817b031e5c648048e0b05ca05a412f8931073e271c9e489ec82d3020c37a81430e7a063c1e280a9014605ec043808b011205a44ee86cd13e9063e05180a9078a479cac5852b05ce17441dd83db01e105a604183c50152028c0bd873d015e021c04580892e324024173987702d105eea0482b906b20eec1ee814c82d31bbc043808b011222fcb53918f13aa4ed44f04167930224f44a941438e7a050a0a8c1b122761bd4afc85531a5203b4b25414fa3ea12320a1c1d7078a1bd4098c7d90e5104560418cfa82271f7c9f040e7810e02149ee81c30286284a069d785276903469da886127b902fe9ee8964816b1ffc49e40ad8c9e4b52053c7d92b69002e056801b00f6002c53a80a717be300437e8705116a1d5c5fa860f0d91029e053807b001629d405a8bfb17de2f6460686fd0ac21c1445b887f14622fd49fb40b5803602b653a80ad1742002c6dd8625061a05a2056c00b0c4a05a40568557082646aa056ca751726029e77a833b00171c0431284bd014e02b40058b10815b29d403d8b310e02189425e80a7015a01ec1d3973717a202d412d8c1a816b2a7c5f040ad94ea0e9c03d8c0d185a0764aaf40a794061a8c009409b859601f6380801280f701ecc3395350e121594509407bb0ce2d3a034c6250025017e0a78b4e804b2c3469182271b21006e00580470a6e1be4af6801b0d4600940e480690b5201ec03e938100be314c05782e32c1a61ec638819e80bf01f429b80692bda16a400d86a31e861be402380250392146c0a981510136017c44582b7160501f629b80692bda16a400d8f430df2011c01281c90a3611fc745807d02a2017c4458a7f0369) (q (ReplayFast.packedGroup 6 0x203c02783e707922c5401987090daa0214044829b04ca0be400c404f92320cc400840338022003405388af0e0a1bec49887090006322c03d80d08023003405388af0e0a1bec49887090006004464589450aca237a008c00d014e22bc00887050df624c400180471916003405388af0e12006649685571245004605388af001a540448a400f8d4211ec56486948007000c0078033138e00444578839009e02fc4ea401180220062027c863009e50dc00c404f8066021c045850f0a3a15f44f040198006003c01989c7001a12f403d89ed129a096c00c40338066000a007c003001e00ce04580892d4d003e00684bd006627b4008800f115d00ce00684bd00062d54c33894d00662424baa8018806700340018919110e09941d089ef267d006602389d4801f561466995ed00b9000e05a800d097a1c1438486fb12620044007800306a2003400c806101a1006694b8d7d2e4d003e380942d12ad000e00684bd0e0a1bec4988701010e0224027800304c6020c00780bb0212003425e80330e2a006205dc08b011245b4cce90a4801f003425e87050df60d940458089001e06c40198715003245b47eb8d4d20f9003e00684bd06ca003c0638087011602140448f1720123fec8b683fd051e4014803900b22d21f2a041c00d097a1c1437d8931010e022c04480eb01de0f7c35e829506d2039c8044003801a12f4b518003010603ac1ef8368810706c4b5182c924e600c49d5838a80075a8c027800d097a1c1437d893106ca020c1628efd000645b49dc866280070b2c0078003018e021c0458ff91ffe0a3c6b987c28107003425e87050df624c41b280bb019203140638087011603bc1ef86bd0e76039c7ff8d4d1f760d9c2a49018809f003425e87050df624c4027808304a65a8c9e191eb3086520c17280eb01de0da46b180e7a2da5c043314083801a12f438286fb1262020c045808901ce1c5408681b1003210ec8b690a5274e417c326805704821b1200cc1b100323b4a086c00d0e02021c0448109872e400a073c00d0e0a1bec49880870116021404486bb0066382478b900905e246f42474033801a1c1437d89310d76022c04481b1146604d4bf480330a4e45b421c8e3b22c64292027c011001a12f438286fb12621c2438087190e3e1fac8f5804f036228cc7a597e9250e16a421c86111b41013e38f800d097a1c1437d89310106021c045808501123c5c80480570952013c5914011801a12f438286fb1262020cac2935517da08dc2d28cd313862e640d6804b23da0042068c8ef0aca27a205fc08b010a505202ec8630ffa021c045805d01a224f405f40d190c61ff44c2893d00b902fe9da898680bb021c045805c816b22bc053d3ef001901764ac93b512b900be132805c801b2464017800d121d00be0868085011200bc113892d014e044c3d540a7821a021c04280a712464f7448940a7821a021c04280e6805f0cc408689a5010e02143d381c0801b029c015802f017e0034043808b010a02d44ae895311ee2d3c4ac8511044e191a05ac02f014e1cf405f86f5001a021c0458085011202d411f815901a227345d0899511d24eec1138bcb0282325c3d286471ece3dd47c08973130a463c2878da505725b7c0d740d181a2276c4cc835f11d90346043808b010a034205ac6f3017e0034043808b120a5be4480402f814e1cf405f86f50106021c04587d9005e16849f188970b5e0424435857b12ba261c08a80b482131f6401780a70e7a1bd42d093e3001a021c04287af1006059c084893d11ee07041118a128213021c04288fd01cf04540e1402f814e1cf405f800d0106021c045808901ce1ea43d587a5231222448c787fb02124ed42bd857d12b216bc36b893d2f7e2614355839b005e1a144ea4109817e0034482895d139a24f40a389872a06334c4bb40e7817e003404380850212039c482895d27ba2732084c00d010e021447f895327ba2652073c00d010e021408481c101ce088c474410991ee24044698109028a23ec05a8cd311f9045609d94fc817f02fc053800d2b0a23dc4a98b4f2776089c3d6881527aa500a05fc0bf014e021c042810d02521cf40988981078204544ca93dd028e4a32098c10d02621f64053873d025202fc37a808701164eec11387a90f5a462440a95032d365d141f683e90276099419583c92e3a504c4c283c127c60bfc2c0857f0bda3fd2098d58502520434043808502621fcc3d693dd17425ed40e14131ab0a540cba297b5174104a605f80a72b0a04a45b6897907b2500a094c0a70056029c39e80bf025226044c2835f11c904a608687d9014e1cf437a83c127c616740948969276625ba094d1150b025cfa08ac7d930a9043600688f4817f003405f88f7016a0434480814511a5043600680bf022a23da05fc10d017e56145a78115af6a02d205fc10d010e0214ac28b4f017e2e82086c10d014e021c04493bb0f4a1fec1d183a4821b0034043808511fe254c49e88010f5a4f740e197b5132902fe84d893c814f029c4d3800d121602fc46287ad277656144f840bf8de62592053c00d1216269c043808513ca029c9dd89f1038604ec05f94fd13b102fe006890b010e021405f80a7934e021c045808501121eac3d287df231e4f849da894f00362762006c937022a029c492800d0e7a1f640b2810d010e022c0698958821b) (ReplayFast.packedGroup 6 0x220e0c20906ca63da0dbcaff04f506d637a83971caa06bc37b86f51c8637640208e5b0cee19bc22b84410c7e395cbcf875b104a59b20d8d79516c506be0e081af036e1c7439086f503621bdc36f86e106364ad43e79881036a1cc4bb141c1835e06dc69d871d0e422bec93081b10e2a1cdcb29847932ca06d421c8460836f1bd41c786f70df209ec70d802f1fb906be37186f5035e0c6c18c94d4835f06c437b86f500264d7c95a82cb035e1bd421c83971bda396472b91f71ca906d637a81af8dee19dc0d741b18dee1bd433786f5035f0e5c72d41ad8df200ba0d1cfdd1bf1064e7398de1314a08520c7d72b169d0606a7f83011dc505eeaf6802e82e3006c01741698f3e09944269194819f033c25e41678b56029415d81ea82cb0d5ca30414d8786023405180a902f606840ce814c805f00bc0678ca4801f1a7c30983c306a23074c6785ab14f2003c07880a50576538a0a8c55b30c9053e2d29518805f00bc0679535097a322c382897b19f500be0178701029e054466983c719fa004a0a8c4bd137e053e0a780cf097a52f46458d0e829f0b0c09e402f819e00bc25e8b41046900be25e8b412982350c25e879f04ca1bb48ac98bb24660d8c1ae8add068200ba09cc139169d04de92a819e826b0dac5a741078e4608da082c3e1196e1cda022c5610aaa367a019c0450c220d447b786f700662252067d535000500be309802e80f71cf4bdf80cf135601ec82140df8b8a01f67a492a680f7043c9b9404f81760e32025c8f90db639ea022c275056900be1e086f705724e240b580df2ed634a2001c0032bda000c02387090dda00bc9938061008a2d3c2b0972b026e5c0c5e34045800600bc16182f8805f000c023807c80071c24750807b19161cfc2e28bed000614dc027929b00960994022807b0e1228f45098b55005e157c4f18c8880f71c2438286fb07521c1437d804516a500ce13b96ef0a3100bebbc80038dda00bc00193550b8a4a9c64583c90d5600cc02294e907422f14273978307d100ce9aa83c919a600cc022d2a70d561bb4a748107109900ce38286d50dda2d54a3c94af1899000e38487010066000c09a403394ca018400940038e1201ec02287050daa1bb445388f90eae000c01998da808b1c048c680612fe1000e03d87090e022e842af81470006267c8c680452fe1000e37694791282636c88481f7062a13140828929000500be38487050df61c04376802f029e0184532918d0662636c9169420829f1c1437d85d92b0a4d549538cd30e7e1d3c1e486ab02a2053c60d8be9129208cc67d8ac2829f1bb438998ab28f2213440182cd262633ca017c7050df61c2436a86d10dda053c9aa83c902a200bc6a094791865054638286fb0dda2f44a3c8c62805f619c4438949005d053e3808da91a06053c6d18806829f1c046d4807b1835052e37c9157232214f20a1c6a5097504d616580130dda005c09a88c1169e1bb43848561026e0e84a1085e107d904de4aa804518ad04d600b86ed0e7e04d41d083e70792542c4a041358dda2304382975b0daa318c6458cd326aa2d54a958c4c82631bdc890400380064bfa094c0032429045600191e48227000c3a4410d800647ea084d43116d903ae3fd918f03223f149e340e9acf210c2073c4ef127e229c3cf86ab0fbe099410740d18e9a0bb43cf40cb8a4a10d42a540c78e7a1bd41c840c58422084cb8e40bf8416171a05dc6f528224d542e292a72fce0de40658f48816b02d45cf8b77169a022420980b501762ee41b78a93017e03145478429301e281a062c089082644aa05fc6ef0e7a155407440bb8176025c0448413111a2e3431740bb990a02ec60a40b5803602d205dc331110a55a440789b6816b02d45c68c48816b284caf68b7701122eac2b180870036025a053ca9106be366a044cb4d016a031406380bf01120f04353811d014e252c57d80df097a0f646db94b9016d029e5a6811d014e26cc6b08afd2eaa07d46aa4089814e2d3405d811d0112358457e97550036355205dcb4d014e022c0db851904ca02ec38288af0fda03269198b6a81771bf405d8667107e0342044c0890e3203443cf8265019253fc05d894b0cce20fa044c0890dfa5de405d40898d4e1bdc38288af0fda36343938afb01a2184c3cf826504ea02241ae841103fd034603084bc81931c1445787ed0f3e62ec132808906c604ec11e40898e0a22bc3f692330111031e05a80c5014e031c00d8db30c8a366a063cbab0f2a155c00d8b9e81132bac0448d08818b022c5d940b581162ecc5a6808b036e004c04b80b5017f0b0c28c40b592962134132879f016902ee37d847700c2335205acbb1220a2eba053c4772979022e5a6808b042a2ddc07c873d173e05141af8bab191a4afca4e8baf071a2eb47788b8d03e22dac1a2942f31ca2e546278aae812f25f459a408b80362cd40458c6d0de64c9caf68d491ac225f4a55408b8e7a50743ac8b4d12fa2eb45d7832916ed02260a3975506c61d3ca5f408789e63102042c227197d020e16782d320d101765e18b56809f1694a8c823680330d14379874d23125d0c3cf4011b1ca064c571400d99062b6c04b8bd48007003448c8003014e203c44e88af0e0a1c2437d89310022013c1f383c9162a00641f68b4f006717848844019801a029c45789190e0a1bec49880030022))) (q (ReplayFast.packedGroup 6 0xf49df41cd807a0b1a0e4c03d054d071601e9134838700f4a2141c1807a2252031c03d00c506fe01e8de6837b00f491141b7807a217a0dac03d29d906be01e86c4835b00f496841a3807a1aba0cdc03d2ed5066601e982e832700f4897418b807a47f20c4c03d0bf9060601e912682f700f4896415d807a47ca09ec03d236104a601e83fa824b00f417840c9807a17ba05ec03d227102d601e8728814f00f4375409b92b62d8a04bc03d0dca2b42044c0210046188a00ec01d2739021e01e92f90dd5002e017800b29fa0224043801b0179002eb74800b042a159c2b08a130252294a045c03d29ea09e433a825506d9022604485a90e0208541ca95ed0a0a15046b79559217d02260058087023a3f2c8de803d2b76146c0ef4087a1a6002e01780872bda002a043c09b02f600bc10a801b185628e40ae4073807a5e5c140402b80562dda032c3c500c900ae0158b4c808b158c10a402b80e602d40728089014e0324039808b0056308404b8087146900ae039808b008a0474824812500e61cf4015835f01f104965d08d89151e10341b740a79b6601cc39e80c91846006c05340c998f201ca044c089088202ec039c073019e2eca039cbb300e603245ae81291699032601e8bb300e62eb400580451cde004a039c073175a011409280291766000c45787ed008a047428c826501922d32092cb3517662ddc0098003116a1d5c45787db013f079c04ec2650f3d01ce312801302e22eca036c38f1955011607c80450111013e1119199013e638a022c04f176601cc5a68141030201142ec874f0ace01b404e82232da22044929870305565804a878265115e22dc1a38349024a1e9c3cb81890f7e08040c981bc813b01142ec874f0b4234c4b688265027a419c09986a51a66184c14b8d3480db159c02285d90e9e01cc5a68141074e000ca8688af116e1e9c3f688852bb61e5cc56826504de0494036822319a633c2036c18b031201b40e281bf013a07ec796876683274bd40cd4181809e00bc5d94073809e2b4c58d8567030201cca7b8b0e830357b4022404f808a5044220804e808b2eac022808918ba1bcc57982a914cd01165a68bab008a2aba043c563010d0116113808902ba011427986f3030100ae5cf802b166906061138418808b13cc11386f3010a5164614801b0089057627985610a1904a60c0802e822f00f408b4101b1763024309851b0b4e5664449407382820514587403d807a1c7439080730dee09ec029939904a60bea039c07311aa06b401e81af0dee1c8437a871d1c423f7495c82fe80e700f438f87210df20fc438e81af0e4201cc17f81ad0dee1bd40d14073a57200f608081b5035e1bdc37a81290c7e05740c98dd71c6e389cc4f920f23de1d6c01e84410cee394201ec1af0dee1be49bc80731c3200e401e967f02b637ea0c9c6f502ba04a431f8101036a06bc37b87210e3a064c13d967f15fe00841238199313e0704718989523de1d6c0db84410cee39ca0e0c1af313e070437a871d035e1c8437b827b15fe091c010967f0c7e06dc3ad91ef312a0e5c00041c18dee1bd42208677314906de37c8073007a056c6fe419982ba1c740d787210dee064c13d8aff048e04a431f8101036a377c6ea86c1038262520aec1b724ae06d4129939900b200e437b827b059604a408086f502ba06646ef8dd11bb61b049bf84991bc2378c221864d1bb9066638e871f09761bdc37a86f9038637cc7318e01149211040cc805d805e01720e1c63f0d82070c7328e2d1cce46a43268e60838718fc13e875b0eba20943b4882d26fe37d46fb864d1bdd05760d78e4f1bae37ac723815d04f906de0d781931ca206bc0c98e190202389c1248dd7007e06d4c4f8e4f0dea04a431f86f70cee11049bc875b23de0a2cc4c864d253239220c9c101025218fc0da8193036e377c6ea86c1312e07066f08de30f9619344178ddd105a376a0dbc1290dea04040c9863f036a06bc37b989f036e38c43608e331c6a19dc32684411c5e4de43ad8825105a38b20dbc1290dea064c01f863f036a1bdcc4b91ef0eb65e7c22086771ce609f473241938c7e04040da8dd31c2e387c8d486c11c3a388c3268e24825304040da81af0dee1bd43378de11ca239cc71986c11cf2064c22081292b7e39c40db81c11c4506de37b827b24ae0b2c6fa9229249a506a094c6f50dee19bc0d7989f0e3e1c8438a86f90e3a38fc0e498f706ca4bbc01e842314ad04060da81af0dee1c8437a871d050a040433794b91ca239cc09481b71c460bdc7ee8b3b16721b0420341b7835e1bdc390871d04a206da094c6f7059609ec0d78e511c460b3471f4101825204040da86510cb239cc3608e78825304040da81291bc2193c6f186c11bbd04a608081b5025239a4735864f0d8239b2094c1b50252193cc518463042904a6080863f036a1bdc36f86f50cb619dc22081290386399c020882d105e1d94bcf41c38d820402094c1af313e1bd473a8e63061204a472c839306ee0dec72e82011c0d040631f81b5035e1c8438e8e511c9e375c328864f02023924729844b039a070c17b980d1c8652dc1bd8e451c0a0c5410081291c8d070e0d781b51ca219447248e4f039a070c70c41cd835e1bdc37a92af089209ec72380391bd60b2c22741cb8a62466a0e4c1af0e421c7417b86f70dea004a0e1c6f70dea) (q (ReplayFast.packedGroup 6 0x85621382148643111c10a431f889a085218dc45304290c562ae8214862713cc10a4311888a0852186c55504290c262b885ac860f15c424543018ae246da015c59100550bee2c9802a85f3165401542f38b2e00aa178c48100550bb6242802a85d3160c01542e78ba600aa172c5d100550b8e2bf802a834b069401542e18a5200aa16ec59f00550b6e2cd802a8423166401541eb8a4600aa094c12903d502de58080b6811f084404742d786460fda16ac04307dd0b4e021861c8287169c0a142d18dde570a167c6e522c10b3614d969527ed0b1e113888e8513090c14a82a328aa5c14144903d169d0adea3a894080db13bc121405f8cce1414140827900d90036379800d1be1000e02f8003169d08e611c824080fb256c1264025848608f41178241004a01f211cc23d045e08e45ed4083856e020c79f82cd1e89020e04182d08113022405342c5a8ea229a161cbb5165a5a74b2342bd969e2db45da94fa8577173401542b7a0d23ccc1679070856b256c0ca400984f600241cb9074855f44c412042abad3a03ea154c2510486330c11e42a7882a03f2001c00331150a8e0018bbc8137000c04d41b1800606c209cc00302710036001800c834f000c0d3429b800628a2012c0030049017e001805e8307000c0c140d58006035214bc00321850a560018bbe851f000c64f428b80062e9a144c00331410a160018da68503000c880427d8006306213cc003273d09c60018a4a84cf000c212426380062afa130c00312cd097e001896284b7000c2b64257800633d212ac0031a7d09460018d86849b000c66242458006304a121c003190509060018d22847b000c6c8423580062722119c003156d08be0018b0c8453000c590421780062b1a109c00318cd083e0018c8e841b000c6564209800633420ffc0031775073e0018c1e838b000c61841b980062fe20dbc00319bd06ae0018d06833f000c5f5419b800634320cac00317c906260018af882e3000c576416980062dba0a8c003173904f60018bd4826f000c59f413580062b6a099c00316ad04960018b808217000c5b1410180062b9207ec003175103ee0018b18819f000c4eb40b787b251dc5f6873f2b0a0d44acf8209016e443c0db84e8812f000c5e04073928e00aa019c51d005500be1a880a6801716a428d81cf00e604f4369400382e2000c067870102d2004a001c0030e0205c40094007814e4e240b5947b078205ac15c819a8007033c64580cf241603f428c8003000e5e64017400781fa1464001827700460084067869f00161864862819f005e5e847068194800703f428c80cf0d3e002ca9886190006040407d813680071464132869f317654c410a8003116e21fc45787ed181200cc00382751fa204d40a880970876469c2a540fd819e002c07e802e820346f485e40fd8d3e0a24080400b8016184409982a304a214ca07dc63129ea46f40c440df808e004a066c6a305ee03f417e40cb8b4e12ea05fc58f005502ee206821480fb35646c2407b8de622fa033c14d0f41010e03395b9008656143a095ed0b8a4d5495393d90d5602ec066866b28d2032c201833900f62fb425a8487082e2a5467d85f9021601f205dd3550b8a4afc3a085a309fa533cc2080bb28d502f6136801680fb05641018ec9166225045b9407b9222246cab4892e80cf010c13d949d01be019c02195b904f6527410a83390c661d049f591bd1f9656149049367066a01ec81e81c5017a45d4c0e81ab1df639f4551407b808653d4393823680cf010c13d949d0e824fac8de8fcb29ea015cac9803704aa031c10c839b283d010e3a0820d257e010c033808d04260492033d2a70b8a019c02184d9257e1d04b3285fb0e461c9c57d807b0a06083a03dc0670e8217ec02195b92cca4da403d87230e4e01e4c2593d90ce2618c164973f01c901ee03387410bf6168c021966526d24faca4e981d017601ea033c04309b208343a0820b0be217cc08c93d9137a536c9f5834a8087083405f822f046a1714bdf93d90bf2138ca6d84f1045e083495f95b9046a1714bdf84e30c9a4f6435f867900fa11042fc96892cca1d047a9967f2b0a08cc89d80bf042e0b2c01587010bb2225c2d2985300ce598c8eb80f3245e00e40dc804304063ebc0ff80f88087130c02180fb0ae6469478d40fba1c608f476b4043848208a411e8e911d06010c07d423d9ec215b4a368fc2845308a465a8faa837308f41218241037243e2121cfa50407080cc7d41b9848240847738fad1eae06e44644241a48212fc24988e0847b3bac87d8fe721d23ec47ac90f7204605fc24b82bc846b527406f42338b461aa425b8236845f085c10c42299d0e3a541148ee4808706e402191a51d4d08a602191a484330cdc2308214842f0834adc92a9241259a2106c20d042e171487e4217841a0fd419e420d959e08341008236841b4afc10687230e4e0bdc2d285a3159e084c05f8219042e1724bdf8a4100f9086695f8acf041a084c0859668842f03c42908c0e8427043c2f596652f7e1364107ca9507190836567823684130f046a942018e4643620ffcf6302fe3a4a0fed585005500f601e8ab883ef00f45ff41bb807a06ea0fac03d060d07c601e82dc83d700f479041e7807a128a0efc03d1d39077601e899283b300f4abd41d7807a4b7a0eac03d1c95074e01e865c83a3) (ReplayFast.packedGroup 6 0x41e181d5004e0024234800b006600bca3a800f114e1d4c45f8757101e00ac1dc83c900521aac396817b012601d4092894101a204f2014c295280e1a541518603014a017c055810b147e00a409e405f83720cb4109402b801651d41e181d5118a21a4000802700be0afc60e906d001211a4019818d287e15e42d7873b0e6e1adc38c802b07860004005947503aa00cc02f8027057e50fc4628869031a15e42d7873b0d56049400083c303aa002ca3a8941013d01d60ca8075036d017e00484690002002c019802f052a0f0c0ea9475001e009c98d869b0d320edc1de82a30c061aac39683c9031a02940e488a70ea6231445f8757101e21a4144805f0af100260048001001600cc01783c303aa51d400780272252229c3a98713118a22fc3ab880f0fea21a42be818d07760ef41e483410dce1a5c355872d02f602cc09e8b4f0426090c073828881670a5439c82a30c0a029402fca3f01560832004c001001600cc1e181d528ea009c46288690afa06340048023009a45dc3cf404d8002004a004c00b28ea000401983c303aa44a42d788c510d215f40c6804d0122009c02f83af0aee1cdc20e879f0011017e0059475000200cc1e181d5225216bc46288690afa06340268753101e229c3ab88bf005e0a54007802707720f2402f817b0e5a501c34a82a30c060294055820d1a22084a055c2950156042c688813c81570fac2ef9108814b07141968b4e80bf0f0c0ea800b000200cca3a88c510d215f40c683b9225216bc026802700be1c6439986ab28ea229c3ab809f056e0cea04fc26729d1024e4538757117e0a541518289147e042a02fc0b50e5a08c2026c02f00020f0c0ea8027057e5f7c04895bf0d261cec39983dd075e1c640ec805f29160ca4076804d11461d443cf866f1131017e23d816701e101368af818127d100ce28880fc805f0004009800107860754013987b057e5f7c35a92f3001e630c017805f2bca48e2017c3f9004e18640769329078616ac4a581a301561e7cb768cb88017003c00083c303aa009c019800b30f6186497986b5005e630c07683f904964274a45402f80020a8c017813d169e084cb56889d1a020c4c884402f813604ecb09400b8786075400080270b52003c14a802f001606541a186ff007a0a8c18b87dd2a4d002e01786f3078607540008027001e002c15181ff264e013403ac20d01ce0932026c3c303aa00bc00582a30002009c01ec09d2f29002e0008027078612bc312800a80670f0c25785a9034a00cc17c816508fe0bb42e0400b8002002a017c001078607542578027027a2d3c10983310536127c40788130fb61d5c04f800a80530a5437f833104be0a8cb3e952728aa0b4403a95c912820d3c1a683f3009a132c11682210d620452007c001078607544ba98d1001e009c15f911503420d4401e81532c25003e1e181d5000200a40139475001e5bfc355802f114e1d5c049806105021b0a049c3c303aa00041ec800f2dfe009c014802f15de0a8ca3a88a711120a6c15482a7052a577c151402f878663441a88c1d0d6e25d4348802b814a12e2007c3c303aa51d40008029016a44540d289752fbe0a840c680270b5e1cac015800f0546058c0e78b75041e0cc4505402b87b20b3c0b1802f039e083c3098c65054500a61e19115034a063438c85a92e7e16bc0b180fc800300ac0008029061e0a8a015c01b005600a400080b3011b069416e832480e70234522402b8b8a006c01585a50786053c44b402b800219e401483c3003602cc0d282dd00560d1c03982e10126055c2449125114902ce151806780ce0542054c30d2f01019e377874d1102019c142955280cf11bc37782a724ed000601482cb078606cc04b86a32ae6019c58082b9029a03a43379373071e000484f8f4f0616093c91e92211da1028e23786f30e9a231445f918910d221dc33e911d0dae1b64150911306ba063413283bb248e26c2024c4df060d00a60998029050e012409180a312ea5bfc15080a925ce0a52054c6ab0de6311c04b40a3871e048c1e186a7026600a404b80a31a760bdc15092e7052a1bcc1cf40a382460f0c35380a3023a0bfa051c6a7050e012409181b10786038c05480a301e206741ee80b30a7104761e186a702460a1c0248029023a0c1c0ea8133012e0caca5382750792070213ac6f3055e1df4237884104a9070639d92e7199d06c61e181d52fbe0f6c17b831d0e75048e1e186a703aa04cc09197df2f360b92091c27704ea0f0c07181330246184417283510381048e13a826502660a6409181b081c71a9c57d40498092038c07780dd0bad0126014809706a611bc08e833707861a9c0ea8049012a023405480a305ce0a0424e883d00360b12173c3c303aa175cbef83db0c5210d4329404986a600a408e833707861a9c0ea8133072e1a9c53b8505294e54c4024918705cb09940d84287826600a404b811d0786069416e8bdb11b20d2c17282e70e5e1cac8e383bb07720a8415886e906821b9c07882f9014611a4b9c81ed31860a1c09d829504ca0d843058b1286970b740d2834700e600ac04986e507fe0d2a1a9c11d02a10d2e3538fd10c750d1e0d282dd05f50cee12a9705048103b607680dd01c61fda19bc4dd060d0cd61218141045d0ca6269948a864b07ac15d802a80e311040384077888201da12dc44104b5)))) (q (q (ReplayFast.packedGroup 6 0x404b8009000609c41e08db705420f6409990e70d560aec39d4003800204cc004801b00065ce40f582bb0a95000e00081fd000604cc37987130fea23143d6801500ba098c14b80fb05765e5413281eb017e0bcc1e087230e320cfc39b832b07660bda00ac00102660f040138015031208341a181eb05760d8405f82f304ca1c6439b8723031a0eccba393dc802b540c08096a503d60aec00a4027aa060822004c1330de6000404b8009004e11bc02382390035009e00081330de6229c44883090782019c15188d900a2006c026802680a30f0457b8bda809b1aac396867d223a1b5c150977b19c5009e000800302661bcc01385af114e22441e0873b07920f6c02680d3031a00bc028911d040e0a8414a83bd0cce074a028c02f0d4e54c43568294809b2e841558b74804f2314434936500062dd416380fa801300040998097016e002435382a31932006e023807c8013000405b83c1012e06b4004813307824a9c35580a28013006c126400785961a8c0b481330782003400385d9002206b2003c6a3001204ccab986f316021c4c3fa80070546054414a860502661bcc453800309de009a01cc415285e49dc9808294804f22243ab862b26f61b22005c00b0002009a012ccb104fd00560c682f280271d0c14a400f801a003c00580270786053c0838008801f04cc00a800f19a6003407e801300c209c4009912b0176009447182651d5d005601c8014808f09440a3822e80730034138400f801a04cc14582b5001a04cc14581cf19a6004c0e2804b00c20c32006c00f281a04ec0068015813604ca007c0e5001b0054006941d001e199427d8047264e146c1be95ed158a49ac62d940d0a0a08fc391871905b604ec0aa82190e1e2d64ab694351d9610fc3738c05313603bc1bc98272d760efc01c98ef00bd00e6084919b031d003e006870d0e3249aa006c015008e0134af6940d00a2016402a815300b6003427381430501003606a823f0f3e00e401186250a5a003424885a70d4a032c83398c909722e9414a84d301b6046cb5d86bf001e085403684210642207c7568e7f1d521dacb04406da07641547958a71034d003e82b8083034d0036282800d209e3adc389831b102e003a026c51b009a2f3c02695d529fa016c023823f01aa02e4036829b0a0a0a047c1800d1d6e0cd409c818519ad01b602d807e809b005428d804d0256102c06b804c80bf417482c85731fed013602d8015008e146c0aa804d2b7635dc04580a0809b0054023804d31761e7c8de8892809b05540238cd9027657b4023829b00b6146c02685050502017c1098b4f051e08ac02281cd1c7a335a02fc6f323361c4c0cf8b6d04ae205c660405b80b60056023851b24d61c8c38c87270b4216a416d85a701be1c3c02f86ef118a1c4c3d68817002a2cb405882c307922ed403a843307d9005678080150c0601b40534075ac8e0cc45938a01043e2cac0c695e880bf49ac2d085a9047e011c28d814b15aa0ce45bd90291c1e017a036c6e706a2021c5ac81c280bf2cb45da8c81016101361228243035608f4120822b066250f2007d459001e071201ecb4f041e51d4462887f092201b4166400b8016013200dc133005651d438987f504e2540a008c01b007a59f4151802b0e26017c40b87f5045e09441229633002206aa02fc02b00f61d348c7884f011a017c03a82d10529023610b8ef9039d01d6134826f04ca00ac38987f5114e1d5c444807b231e19e438c805f052a577ca17918108120a1407d80cf042262b408987d1055a4fe40cd8ce12ece590a02fc7190e464bcca97957308d216bc171807526ca066a00dc2410056062401e967d05461c8c00d81b904da017c14f8a430529006e120802b031200f4151801b08362dd201ec02b006600f40c482410426095437987130f3e02343fa81b9000e550412b408d914e1e7c41e826519ca3f8414f403d826600cc309802b0e4e1c6400c803d013a02340b88093020102765b681b701275cfc88a81bb1b6d0236113808d0de61c4c40b827907d9023600c80330c2662ec015801b06120234c5e879f02d60bb47e8408d805600cc00d83090c261c9c38c817116da024c11381eb0576029c399873705e60d041e486910b7a0232019c5a1042204940198133013e1684052947500561c4c3fa809d000e05c40a3819a800f184c00388510f3d0276a3a87130fea02741b140a58266027c01585a128ea1c4c3fa87230c2604c438c80a50e6e0f24a3c802b0e32085c0e7819f2e8a5cfc0ca40a58056565c10885a10e4e1c8c2d780c9225211a4a0386ab1282091410b81cf05166414061409f826600ac11982110b4251d445f803301d5024e38c98f505d21cdc9b180a6811b184c0664075a6ca15ec0c880fa805716a407e85a50b520b7403a8133011a51d40158723001207fc0b1818d124e179c10e81692336072c09d869d2a8d023603a85a505ba16a4a3a88bf231e00ac2d5808d26ca124c036836f053501b60368b4e811b13bc5d040758b560542015c7190b5e16a439b83c928ea0b742d587130e9a231440b884f10fe00ac14d807523422dd203ac29b05b2084c03682cc805f02ec054402b8b5251d42d2872300121c9c12a8b6d169e51e411d81c48053150c10c400fac360952005c69f00130234026800b28ea002438987f50dce0d0439c81328013) (q (ReplayFast.packedGroup 6 0x3401380110082000407c804517ba05640358007084619ac2334007836600641b280ff20f200e40bf81db025a071ca848fcf1e6a496c1ba803b000e1dbc1dc875d20d61da4bbe82c0808b00040ac806b0e8252742d284230bee41e40bf8fcf0a920862021c70d000101061c68018807341e40c39030804f003403584670002009c01c80ff002219a4021909520ca010494e875d0ed2425c07c8159030e06cc81b91e3025a3cea021cc7b000100e65ee8010804f00440198422802300040268047008a00e401e86690cd600647d7870b29b629a4b3f80431f1e009c749845b03163e9c7d18053104e5f3c7d880111f5201443b387cd009d0046c3985870d46004429b84a90855014e0008047007200f4335866900863e3c0138e9300a609fc1298f93048e29a4b3f94db031601347cb8305008a0b2c90d8769055a19e40288fa92e1e61cc63f4051800201347cb8047007200f433480431f1e009c7498fa3008a0b2c9c992b90009013e000804d1f2e00e401e8669008e010c7c783050cd6009c749805304fe091c02282cb04a63e4c9258399055a19e49548f8302063e8c22d8fa714d259fca6d818b1f5e2094be78fb10b1261cc7b88fa903e6131c1594043988a0002013c04d1f2e03fc02380450596006401e8faf007237fc013875d0ed2010c0278f92808700043358a690cd21c2c92b800511363b2424895bf2fed009e000804300ee4a740138daf04164eda027c24f0eb61f348f7906118a26252026c001008e01141658039007a19a433580191f5e1c2ca6f92611a760b7c17594b51f2600147c7824f0616103c1fa967f1f063bbc07b8e931b5e009c038875b0eba1f343b4924b01320e640d981a918f9011e023804520a6000401c803d1f2e34ec02282cb00323ebc3858dff081e0fd477792b5067a3a4c0028daf01e64a74013876115062174a55825a808f000401c803d1f160114165866900321c2c0238e9301fe00fc94e875b0eba1f348f787bd00923e3ca5c829d18f63e4c1bb8291288a19e427440499f12256ca4d404780020cac01c803d008a3e2c33480191bfe011c7c7838d06ca3e2495c8f030009011ea5c92b905e901160008039007a19ac7d7800d06723e5c5bd827b1f162cb41988b271b62010cbd7403dab72000201ccfaf1f460c6c749807f000200e47cb80191f663ebc7d1831b1d26564c00283111f4e1dcc7c7870b1bfe008c0298f8b1eba18fc9a240399f463ebc18d98e91d2500ce0cb8000805f000c556401b80363f92015cfc920b605e40be8f82804f061c0c28f82803705d47d74019a57e000200ac43f001a5c42007c315008a2e82001c00f17462dd40098ba1044e00040098ba116ea065c93a9199000249d439e83c90e6a1aac001401380860002007c001001e010c5d040118a6e0772007c00116ea089c377873d001e02148cc841916b62d2c59983c9062613bc62489f7299214dc39b87350eb22e4c132832b16d2497c5f882b12579003e1018b750dde355c0429189169603e45999235009e2da2005c00d17b900260578b4e800f03d494e4003862653a2000c00d0266001c39f80010006045c0074003800609c400381fd05360024379851502e2095c9aa82232b9900260cd8b75252a03ea001c007053603f4000873f0326000c3798515033e33e412b4007853603f4004800b000d0026004829b01fa0514379804b16fe1564578800f0452013c12a4009853603f4003c145233605145b685590095000e0df8d2c800300340a880fd002a0004a3a80030e9a4624004923304ca0d1447c801109de001c4538757112220f4009809700320a8c54380390e2e1c8c39286a3227a29341454015800251d4001874d231200249198265002213bc00388a7112220f45ba8015012e004e5e6846f082a551400982a2802b2dd4000947500061d348c4800924660064151803904da1a8c0dc4011800200240088b750a2a0a6a008c00100120d14008827111f1004615d802b000613bc0008009068a51d43898817114e1d5c41e801111f204ec00a818d05f611a49de809503ca07b410e871b227a0fa200ac00128ea000c3a69189001248cc13288bf0ff6229c3ab973d279a0f2489e82a10e761aac49f86c7039e0cac68e40118012000c661829a8013000c2ec8213007a090a003c133000251d400185d90502001c04b815101fa22fc3fd874d109e229c41e802f061a02ec66b8c352d6a3c2c93b84a1298a07e407b85af029211a423685bf0a1e21bc1798769031a620c04c40078006176400382a90535001e0008019000617641408505000251d445f87fb04fa43ac93b866d08d231ac365846a8007001c001809703fe07f400482a319320542004c73f00020bbc00482432336003402340098e7e0bbc000809700120a5409986110d4e550431d400983fa11bc00086ad2a8a2244a1188a7026a1b3c4334007800607fc00080070012466c00681828013001c0fe873f012e000415286f328465e449e68cc70e261f7c448880f07921fd4a85911d0d0208d41208471079a4f84b0d826b2391001e10981fd012e090c237800107320a3c09e873f0506001c71c8049066e1cca003d40f2a5a51e2001c1ff02661cfc00182cb001a14dc00881dc8007000c1308b4f00d20a8c0198236800707fc0928205026d0006000800f02d100060038169001a) (ReplayFast.packedGroup 6 0x45ca002c019000e005c1bc8013047e000407c8177007a0f3c95c8015000a008a003c019002e0de4009823f000203e40bb8371006e01c402f40058282001c002816d044a3e147be963d1efd008e00c801706f203e40098015006e0034008802f00462db41af8ae680470d1442a8ab080230aec8a68010802f00640238039002e0b5c016800d002a00ecc0c8037064613a434495bf0122004c11f8001003a0aec2898031043602d4053830906ea12cc0704017803200e401d8013047e000400e803d002e00d40138031014e021c1ba964f004601fc0704035807a19c400b80190076004c11f8001003a00f401880a7010e0dd422d80e080631514b12402d803a0d540e8838a802f03e40068013002a0074373838b270a08fc0008365040663c47b38f731eea1f147bd4015803a00f401b835107b25cfc0298105008e00e41c586e5036a0b5cbc789752de1000600e8037001a056400a80450002005c1ec805312ea1fe416b8038802f00dc006813b002e466c03a80f8802f005c009800d002a00cc15e800102b204ec01b80310b56075c0f0802d0d420bc425c4031802e004c00a8033057a00540198a13001a2d445a5805b007e2f22016ca1318761d3442788eb1695005e000800d002a00cc2118c3b006e01140ac801302761a8c02683c503ea078c100828d05fa0cac69d935f0542001c00b82d700720f240188b4f226200b2018c5e50efa2db42778cec802f00340ac804d000200dc0fa82dd2e220054019842303c6080469d948b0d461a54355800d02b2000401b81f5002a00cc21181e304020cac61d88a08003003400a8033084600dc022971102b22f7400e862303ee014c36e81e9002e01341e282f500aa0bf40008031011e13a200bc015006600dc022800d187604ec07c8021002e019c5a28b75165a309200bcc3b0e9a220407c804316f626d4a1c8adf0ab2012c0274015801a5c440ac8013027600dcaac803504324e5428280150326324c00789b50096005c5934035803200f403d80348063004c69c92b530ad00b62778c58803b006401e83770072193c01b832709d202b412e82590062439401d8013001a01dc15d815d17ba0c0400e823f0a260124066838514563d9c7ba8f7b073a2caa00ec019007a0ddc01c80ad005a00ec19385d7057601dc018815d060200345ee81bd003a086403cc119021e0792008c019057607ac0084077806e057a035c0131a72000495a81e480c74ae4391872503dd007600c805d2572007403583770dca00ec2c481e517ba5c44031406d80023bba035c01906ee07c401c404f86622c9a024c1590406013c07c806d005e01dc5528079009201ac55a832d156501e61658339066200bc18a8f9880ef088cc1f8cba80db013c101815906620b2c19c823f31de3dda027c0f9002608fc0ac820316ea63c45bc85591f09010e59d833116f901061158b74807f31945a44035a86a01da010c013166e01a45bc400b8016008403f40158086013c0428ec6801700f401f8671006e01b401880d9002a00d4020800b06ee0572036c03101b2005401a8041004200b43598052808305cc1c6813e806b00f406e8035007e10fc10c80d9006200d4010802d007e010433886b3035e07ac180800d0032056c01b8013002a036c08d810f0a0a0794036851303ce01e431d825325ca03e427483790801021619090b481072d2c4da910a80fb01a4599403f807a00b4018802102c20104149807d003200fc331873121e901f60208293004200d401685b1006205841c580a70a8a00ea027c31106363b12021cec321620c7c85940158232044400c803d002a086401fc0dd01b600d4016802100f6593c027803f0aee04a200ac1190222037401a843f0431004601d8371014d001e00a80370032001c0089559008608641c6807b8c9a00fc01c843d06e204a200ac0070022556410c801509c2138c01f4077ab1200fa036c6a50ce1001e003806d001a004c774807d00f62dd403b8b7880f700340369275000e004400c807b12b6019c47c94e9231e0ccc19786db06921aac01f80390b5e0aec92d91290af23a7c26581fb021901f6774801316962d3c03bc55901f101b6006806c80eb004c5b48b6506be2db2038c45b008501be115855916e901b60088dcd024e00dc021845b2fd100061fa800080d752740004069963e0002033c9f700010186062800080bf031c000405d85aa000202dc06f0001016620c800080ab0c0c000405382420002028c2d30001013e58e8000809b313c0004049991a0002023cbf7000101163ac8000807f5efc000403bae3a000201cd401000100de39e80008053199400040278cd60002005d1470001001e00095b90002001c00880190cd2009c020802906f6002c01b80f880170c640058298806f42dc0bf8fd88053000400c80410cd219ac840909729be0ce4014819901f2061c0bf800d0a6e40dc7ea971117ba04b489f812706ea00dc14680888053425c0358219212a151cb12800d005246fc0ac9099206e06cc4684027800219a43358007004e00e4aed954e80732d4c5a88c2f2871009e00c803f0492009c3dd87bd23de1d7494e80c125d1009e124803f000e00e401382728073001c495402785960ce46ca4007800203fc0138007007e092494e875b0eba47bc3de803d0cd600e405e8048807309cc1658b7a800f))) (q (ReplayFast.packedGroup 4 0xdc001804501f2004c02e800d001e1ecc95c801d000a51943f580150102002c1648f3705ea000451583851f09001600c80370006011403d803c800703e40068005043a000c0048013169e00dc93a8b4b168a156466b80691692064c5934009800a08740018015006e005c026807523361bcc0098009028a2e4c2778058802f005c0a28015006e466c03a401796ea1bcc03e40058006000401e80050036005c95c83cf00460794a028007005600343798015006e01d4010851509de2e4a00dc0050006000401e801725720f3c0f29405000e006a011c0012c26018c03692b9078a321c03280330855006e0018001007a584c1e780150026008c5b6822b00de33b4277801a8047466c28a80410011005e00c8001002636f400a803702ee0de468a8007008e00e403581e50d56005c011800d00ea1454041402383ca19841e280730e465ec200bc01906f200ec1ba8016800b004c5a7800504562d1200bc05702de077c0124005803200040098003007a001427383cf02ee0de40038047007201e435585090a164c9c01986c31876531a002c0190006000400292b902ee08641bc85490075001600081e5280a0014003c01900c200541bc812f289a00ea002c013169e000401584ef1691000e0008013047e03e40028b4f023e2a9400680030ab2) (q (ReplayFast.packedGroup 1 0x14408c90ee80130064001803d06f20dd401c803b0a8a06d2003c003006e011400a800125720174040807f01b2007c00481e5000e0c04008400980da) (ReplayFast.packedGroup 0 0x320e3401b803d0002000c0148045000a03e4003800902ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38426 : (runProg 6 (evenMask 217) (s38426,get4 s38426 0) p38426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h98 h107 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7332,(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R (R Z4738 u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5251,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u108 108),Z6150,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3763,Z7583,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z915 u90 90),(R Z4857 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,(R Z5369 u90 90),Z1905,Z1905⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6723 u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z4996,Z1129,Z1129⟩,⟨Z2071,Z5527,Z2071,Z2071⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4371 u96 96),Z557,Z557⟩,⟨Z1381,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1381,Z1381⟩,⟨Z2325,Z5710,Z2325,Z2325⟩,⟨Z3413,Z7076,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3637,Z7385,(R u65 Z22 65)⟩,⟨Z768,(R (R (R Z4761 u20 20) u76 76) u84 84),Z768,Z768⟩,⟨Z1737,Z5285,Z1737,Z1737⟩,⟨(R u121 Z2551 121),(R Z6386 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z272,Z3829,(R (R Z7665 u52 52) u98 98),Z272⟩,⟨Z1023,(R Z4899 u76 76),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z5421,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z6760 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4150 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5600 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z6927,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z631,(R Z4447 u96 96),Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5150 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5768,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7146 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R (R Z7445 u28 28) u98 98),(R u1 Z39 1)⟩,⟨(R Z808 u96 96),(R (R Z4789 u76 76) u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1818,(R Z5316 u90 90),Z1818,Z1818⟩,⟨Z2630,(R Z6493 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z305 7),Z3874,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 Z305 7)⟩,⟨Z1070,Z4930,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5457,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2888 56),(R Z6829 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z452,Z4215,Z452,Z452⟩,⟨Z1235,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5638 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3302 126),Z6976,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4507,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R (R Z5188 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2428 107),Z5838,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R Z7485 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R Z4824 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5346 u90 90) u96 96),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2664 u123 123),(R Z6602 u98 98),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3988 u76 76) u90 90),(R (R Z7801 u52 52) u98 98),(R u71 Z325 71)⟩,⟨Z1104,Z4961,Z1104,Z1104⟩,⟨(R u71 Z2021 71),Z5494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),(R Z6867 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4296 u90 90),Z493,Z493⟩,⟨(R Z1312 u28 28),(R (R Z5097 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨Z3355,Z7047,Z3355,Z3355⟩⟩,⟨⟨Z695,Z4635,Z695,Z695⟩,⟨(R u127 Z1598 127),Z5217,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2472,(R Z6022 u52 52),Z2472,Z2472⟩,⟨Z3533,(R Z7261 u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,Z7337,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4744 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,Z5256,Z1718,Z1718⟩,⟨(R u57 Z2515 57),Z6246,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),(R Z4863 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,(R Z5376 u90 90),Z1920,Z1920⟩,⟨Z2749,Z6731,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z361 71),Z4107,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5006,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),Z5543,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6896,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4399,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1391 u123 123),(R (R Z5131 u20 20) u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2334,Z5725,Z2334,Z2334⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7400,(R u65 Z27 65)⟩,⟨Z775,(R (R (R Z4766 u20 20) u76 76) u84 84),Z775,Z775⟩,⟨Z1771,Z5290,Z1771,Z1771⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6409 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z290,Z3837,(R Z7692 u28 28),Z290⟩,⟨Z1041,(R (R (R Z4908 u20 20) u84 84) u96 96),Z1041,Z1041⟩,⟨Z1959,(R Z5438 u96 96),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z6779,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4161 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5611 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6936 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z646,(R Z4464 u96 96),Z646,Z646⟩,⟨Z1475,(R (R Z5155 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u126 Z2393 126),Z5774,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R (R Z7449 u28 28) u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R (R Z4794 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5322 u90 90),Z1823,Z1823⟩,⟨Z2642,Z6506,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z310 7),Z3878,(R Z7754 u28 28),(R u7 Z310 7)⟩,⟨Z1075,(R Z4937 u90 90),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z5466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z6840 u28 28) u98 98),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,Z4236,Z460,Z460⟩,⟨(R u57 Z1245 57),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),Z5655,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R (R Z6993 u28 28) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4545,Z680,Z680⟩,⟨Z1553,(R Z5197 u90 90),Z1553,Z1553⟩,⟨(R u127 Z2435 127),Z5845,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,Z7505,(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R (R Z4832 u76 76) u96 96),Z873,Z873⟩,⟨Z1871,(R Z5352 u90 90),Z1871,Z1871⟩,⟨Z2700,Z6634,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),(R Z4011 u76 76),(R Z7809 u98 98),(R u71 Z329 71)⟩,⟨Z1113,Z4967,Z1113,Z1113⟩,⟨(R u56 Z2038 56),Z5504,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2963 121),(R Z6874 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4319 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1358,(R (R Z5105 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2264 u43 43),Z5685,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,Z7056,Z3373,Z3373⟩⟩,⟨⟨Z701,Z4651,Z701,Z701⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5230,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6053,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3550,Z7293,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7347,(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,Z5264,Z1725,Z1725⟩,⟨(R u121 Z2535 121),(R Z6309 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,(R Z4877 u76 76),Z954,Z954⟩,⟨Z1924,(R Z5390 u90 90),Z1924,Z1924⟩,⟨Z2761,Z6742,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4124 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5014,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5588 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6900,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z609,(R Z4424 u96 96),Z609,Z609⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5136 u20 20) u84 84),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2344 u125 125),Z5736,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,Z7107,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7406,(R u65 Z31 65)⟩,⟨Z780,(R Z4773 u76 76),Z780,Z780⟩,⟨(R Z1790 u43 43),Z5296,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2590,Z6430,Z2590,Z2590⟩⟩,⟨⟨Z294,Z3860,(R Z7705 u98 98),Z294⟩,⟨Z1051,(R (R Z4914 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1971 u98 98),Z5444,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2832 56),Z6784,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4171 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1197 56),(R (R Z5062 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2151,(R Z5626 u96 96),Z2151,Z2151⟩,⟨(R u127 Z3257 127),Z6941,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z651,Z4475,Z651,Z651⟩,⟨Z1485,(R (R Z5168 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2403,Z5784,Z2403,Z2403⟩,⟨Z3469,Z7164,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R (R Z7464 u98 98) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z4805 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5332 u90 90),Z1831,Z1831⟩,⟨Z2649,(R Z6526 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3903 u20 20) u84 84),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 Z316 7)⟩,⟨Z1082,(R Z4942 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,Z4248,Z473,Z473⟩,⟨(R u121 Z1274 121),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5659,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3328,(R Z7000 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z684,Z4563,Z684,Z684⟩,⟨(R Z1578 u63 63),(R Z5203 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),Z5954,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3521,(R Z7211 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z3753,Z7515,Z163⟩,⟨(R Z885 u20 20),(R Z4841 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R Z5357 u90 90),Z1885,Z1885⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6666 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4035 u76 76),(R Z7823 u108 108),(R u71 Z333 71)⟩,⟨Z1119,(R Z4981 u96 96),Z1119,Z1119⟩,⟨(R u56 Z2046 56),(R Z5513 u96 96),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6884,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4329,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1368,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1368,Z1368⟩,⟨Z2295,Z5691,Z2295,Z2295⟩,⟨Z3380,Z7063,Z3380,Z3380⟩⟩,⟨⟨Z705,Z4667,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5237 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z6081,Z2489,Z2489⟩,⟨Z3568,(R Z7299 u98 98),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7377,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1731,Z5271,Z1731,Z1731⟩,⟨(R u121 Z2544 121),Z6358,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3823,Z7624,Z268⟩,⟨(R Z966 u84 84),(R Z4884 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z5399 u90 90),Z1937,Z1937⟩,⟨(R Z2769 u125 125),Z6750,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5019,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R Z5593 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3202 126),(R Z6922 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z621,(R Z4439 u96 96),Z621,Z621⟩,⟨Z1447,(R (R Z5142 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z5761,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7124 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7419 u108 108),Z35⟩,⟨Z799,(R Z4778 u76 76),Z799,Z799⟩,⟨(R u107 Z1799 107),Z5308,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2610 u98 98),Z6469,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨Z298,Z3864,(R (R Z7741 u28 28) u98 98),Z298⟩,⟨Z1058,(R Z4921 u90 90),Z1058,Z1058⟩,⟨(R Z1975 u98 98),Z5449,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u127 Z2866 127),(R Z6789 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z436,Z4199,Z436,Z436⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5067 u20 20) u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2162 u46 46),(R Z5632 u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6961 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z657,Z4489,Z657,Z657⟩,⟨(R Z1496 u125 125),(R (R Z5174 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2424 u43 43) u63 63),Z5821,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3475,Z7179,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,Z7474,(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z4811 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R (R Z5341 u90 90) u96 96),Z1851,Z1851⟩,⟨Z2658,(R Z6550 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7774 u52 52) u98 98),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4947 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5486,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z6858 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4275 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5091 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z5666,Z2255,Z2255⟩,⟨Z3337,Z7028,Z3337,Z3337⟩⟩,⟨⟨Z689,Z4583,Z689,Z689⟩,⟨(R u127 Z1592 127),Z5211,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,(R Z5990 u28 28),Z2454,Z2454⟩,⟨Z3527,Z7243,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3758,(R Z7557 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4847 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R Z5365 u90 90),Z1897,Z1897⟩,⟨Z2719,(R Z6710 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R Z4060 u90 90),(R Z7837 u108 108),(R u7 Z337 7)⟩,⟨Z1125,(R Z4989 u96 96),Z1125,Z1125⟩,⟨Z2058,Z5522,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,Z4343,Z550,Z550⟩,⟨Z1373,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z5698,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4716,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5245 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u108 108),Z6114,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3574,Z7314,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7333 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4739 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u98 98),Z5252,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2507,(R Z6162 u52 52),Z2507,Z2507⟩⟩,⟨⟨Z194,Z3775,(R Z7588 u28 28),Z194⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4860 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1909,(R Z5371 u90 90),Z1909,Z1909⟩,⟨(R (R Z2744 u54 54) u61 61),Z6725,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z4997,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,Z5528,Z2074,Z2074⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6893 u98 98),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z559,Z4376,Z559,Z559⟩,⟨Z1384,(R (R Z5127 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2328,Z5712,Z2328,Z2328⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3641,Z7389,(R u65 Z23 65)⟩,⟨Z770,(R (R (R Z4762 u20 20) u76 76) u84 84),Z770,Z770⟩,⟨Z1738,Z5286,Z1738,Z1738⟩,⟨Z2556,(R Z6394 u52 52),Z2556,Z2556⟩⟩,⟨⟨Z287,Z3830,Z7673,Z287⟩,⟨Z1030,(R (R Z4904 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1952,(R Z5432 u96 96),Z1952,Z1952⟩,⟨(R u126 Z2807 126),Z6764,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4151 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5043,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5606 u96 96),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3207 126),Z6931,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R Z4452 u96 96),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5151 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z5769,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R Z7147 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z4791 u76 76) u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1819,(R Z5317 u90 90),Z1819,Z1819⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R (R Z7747 u28 28) u98 98),(R u7 Z306 7)⟩,⟨Z1072,Z4932,Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5460,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6831 u98 98),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z453,Z4223,Z453,Z453⟩,⟨(R u57 Z1239 57),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z5639 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R Z6978 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4508,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z5193 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2430 127),Z5839,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3500,(R Z7192 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R (R Z4826 u76 76) u96 96),Z859,Z859⟩,⟨(R Z1867 u98 98),(R (R Z5347 u90 90) u96 96),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2665 u123 123),(R Z6610 u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3992 u76 76),(R (R Z7804 u98 98) u108 108),(R u71 Z326 71)⟩,⟨Z1105,Z4962,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5495,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6869,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z499,(R Z4305 u90 90),Z499,Z499⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5100 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2260,Z5681,Z2260,Z2260⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩,⟨⟨Z696,Z4641,Z696,Z696⟩,⟨(R Z1600 u96 96),Z5218,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6026,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,(R Z7279 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,Z7338,(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R Z4745 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,Z5258,Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z6269,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R Z4864 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,(R Z5377 u90 90),Z1921,Z1921⟩,⟨Z2755,Z6732,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z362 71),Z4115,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5008,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u120 120),Z5544,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,(R Z6897 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z572 u28 28),Z4404,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1393 u123 123),(R (R Z5132 u20 20) u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2336,Z5727,Z2336,Z2336⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7402,(R u65 Z28 65)⟩,⟨Z777,(R (R Z4768 u76 76) u90 90),Z777,Z777⟩,⟨(R Z1787 u43 43),Z5292,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6410 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z291,Z3854,(R (R Z7693 u28 28) u108 108),Z291⟩,⟨Z1044,(R (R Z4909 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1960,(R Z5439 u96 96),Z1960,Z1960⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4162 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5059 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5612 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3245 127),(R Z6938 u98 98),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z647,Z4469,Z647,Z647⟩,⟨Z1476,(R (R Z5165 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u126 Z2394 126),Z5775,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3455,(R Z7159 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R (R Z7451 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R (R Z4797 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z5323 u90 90),Z1825,Z1825⟩,⟨Z2643,Z6509,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z312 7),Z3879,(R (R Z7757 u28 28) u52 52),(R u7 Z312 7)⟩,⟨Z1076,(R (R Z4939 u90 90) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2933 57),(R Z6841 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z461,Z4237,Z461,Z461⟩,⟨(R u57 Z1248 57),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5656,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨Z1554,(R Z5198 u90 90),Z1554,Z1554⟩,⟨(R u127 Z2437 127),Z5848,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3506,(R Z7198 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7507,Z141⟩,⟨Z881,(R (R Z4836 u76 76) u96 96),Z881,Z881⟩,⟨Z1873,(R Z5353 u90 90),Z1873,Z1873⟩,⟨Z2706,(R Z6646 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z330 71),(R Z4012 u76 76),(R (R Z7810 u52 52) u98 98),(R u71 Z330 71)⟩,⟨Z1114,Z4971,Z1114,Z1114⟩,⟨Z2041,(R Z5509 u96 96),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6875,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z4321,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1359,(R (R Z5107 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2266 u43 43),Z5687,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3375,(R Z7058 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z702,Z4656,Z702,Z702⟩,⟨(R (R Z1630 u30 30) u64 64),Z5233,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2482,Z6058,Z2482,Z2482⟩,⟨Z3563,Z7295,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R (R Z7360 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5266,Z1726,Z1726⟩,⟨(R u121 Z2538 121),(R Z6310 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z4879 u76 76),Z958,Z958⟩,⟨Z1925,(R Z5392 u90 90),Z1925,Z1925⟩,⟨Z2764,Z6743,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5015,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z5590 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6905,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4427 u96 96),Z615,Z615⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5138 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z5741,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z7113,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7407 u108 108),(R u65 Z32 65)⟩,⟨Z782,(R Z4774 u76 76),Z782,Z782⟩,⟨(R Z1791 u43 43),Z5298,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2599,(R Z6442 u52 52),Z2599,Z2599⟩⟩,⟨⟨Z295,Z3861,(R (R Z7708 u98 98) u108 108),Z295⟩,⟨Z1053,(R (R Z4915 u20 20) u84 84),Z1053,Z1053⟩,⟨(R Z1972 u98 98),Z5446,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2851 u63 63),(R Z6785 u98 98),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4172 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1202 56),(R (R Z5063 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2157 u46 46),(R Z5627 u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6952,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z652,Z4484,Z652,Z652⟩,⟨Z1487,(R (R Z5170 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2405,Z5817,Z2405,Z2405⟩,⟨Z3470,(R Z7165 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R (R Z7466 u52 52) u98 98),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R Z4806 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5335 u90 90),Z1833,Z1833⟩,⟨Z2651,Z6530,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),(R Z3975 u76 76),(R (R Z7765 u28 28) u108 108),(R u7 Z317 7)⟩,⟨Z1088,(R Z4944 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5481,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z6852 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R (R Z4263 u90 90) u96 96),Z484,Z484⟩,⟨(R u121 Z1276 121),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5661,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3331,Z7017,Z3331,Z3331⟩⟩,⟨⟨Z685,Z4567,Z685,Z685⟩,⟨(R Z1579 u63 63),(R Z5204 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2443 127),Z5974,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3754,(R Z7518 u108 108),(R Z164 u20 20)⟩,⟨(R Z887 u20 20),(R Z4842 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5358 u90 90),Z1893,Z1893⟩,⟨(R Z2716 u84 84),(R Z6682 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z334,(R Z4036 u76 76),(R Z7825 u52 52),Z334⟩,⟨Z1121,(R Z4983 u96 96),Z1121,Z1121⟩,⟨(R u56 Z2047 56),(R Z5516 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6885,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4331,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1369,Z1369⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨Z3382,Z7069,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5240 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,Z6082,Z2495,Z2495⟩,⟨Z3569,Z7300,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7378,(R u65 Z19 65)⟩,⟨Z754,(R (R (R Z4757 u20 20) u76 76) u84 84),Z754,Z754⟩,⟨Z1734,Z5272,Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3824,Z7636,Z269⟩,⟨(R Z967 u84 84),(R Z4885 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5401 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),(R Z6754 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5594 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6924 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,(R Z4440 u96 96),Z625,Z625⟩,⟨Z1459,(R (R Z5143 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u126 Z2380 126),Z5762,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R Z7436 u98 98),(R u1 Z36 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4782 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u107 Z1805 107),(R Z5313 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u98 98),Z6470,(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R (R Z7742 u28 28) u98 98),(R u7 Z302 7)⟩,⟨Z1060,Z4922,Z1060,Z1060⟩,⟨(R Z1976 u98 98),Z5450,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u127 Z2868 127),Z6792,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z440,(R Z4203 u96 96),Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5633 u96 96),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6966,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z663,Z4491,Z663,Z663⟩,⟨(R Z1497 u125 125),(R (R Z5176 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),Z5824,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3488,Z7182,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3727,(R Z7479 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z4813 u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R (R Z5342 u90 90) u96 96),Z1854,Z1854⟩,⟨(R Z2660 u123 123),(R (R Z6562 u28 28) u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7782,(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4950 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5489,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R (R Z6859 u98 98) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4276 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R (R Z5092 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z5667,Z2256,Z2256⟩,⟨Z3351,Z7037,Z3351,Z3351⟩⟩,⟨⟨Z690,Z4623,Z690,Z690⟩,⟨(R u127 Z1594 127),Z5212,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,(R Z5998 u98 98),Z2459,Z2459⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3759,(R Z7568 u28 28),(R Z189 u76 76)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4849 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1900,(R Z5366 u90 90),Z1900,Z1900⟩,⟨Z2735,Z6713,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z4063,(R Z7843 u108 108),(R u7 Z338 7)⟩,⟨Z1126,Z4991,Z1126,Z1126⟩,⟨Z2061,Z5524,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1375,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z5700,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z7073,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5247,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u108 108),Z6126,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,Z7320,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R Z7335 u98 98),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4741 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z5253,Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6190,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R (R Z7589 u28 28) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z4861 u76 76),Z917,Z917⟩,⟨Z1914,(R Z5374 u90 90),Z1914,Z1914⟩,⟨(R Z2745 u61 61),Z6726,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5000,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z5530,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6894,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z561,Z4383,Z561,Z561⟩,⟨(R Z1389 u123 123),(R (R Z5128 u20 20) u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2330,Z5713,Z2330,Z2330⟩,⟨Z3417,(R Z7078 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7390 u52 52),(R u65 Z25 65)⟩,⟨Z771,(R (R (R Z4763 u20 20) u76 76) u84 84),Z771,Z771⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨Z2560,Z6398,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3832,(R Z7676 u52 52),Z288⟩,⟨Z1032,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1032,Z1032⟩,⟨Z1953,(R Z5433 u96 96),Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z6767,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4159 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5052,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5609 u96 96),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3208 126),Z6932,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,(R Z4455 u96 96),Z635,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5152 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z5770,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R Z7149 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7447 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4792 u76 76) u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1820,(R Z5319 u90 90),Z1820,Z1820⟩,⟨(R Z2635 u52 52),Z6498,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3876,(R Z7749 u28 28),(R u7 Z308 7)⟩,⟨Z1073,Z4933,Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z5462,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6832,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z456,Z4227,Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5075 u20 20) u84 84) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z5648 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z6985,Z3318,Z3318⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4531,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5195 u90 90) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5841,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3501,Z7193,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,Z7496,(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R (R Z4828 u76 76) u96 96),Z864,Z864⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5348 u90 90) u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2694,(R (R Z6622 u52 52) u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),(R Z3995 u76 76),(R (R Z7806 u52 52) u98 98),(R u71 Z327 71)⟩,⟨Z1108,Z4964,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5499,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6870 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R Z4307 u90 90),Z514,Z514⟩,⟨Z1341,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨Z2261,Z5682,Z2261,Z2261⟩,⟨Z3359,(R Z7049 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z699,Z4643,Z699,Z699⟩,⟨Z1614,Z5220,Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),Z6029,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3547,(R Z7283 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7339 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4746 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨(R u57 Z2524 57),(R Z6286 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3783,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R Z4866 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1922,(R Z5378 u90 90),Z1922,Z1922⟩,⟨Z2757,Z6733,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u120 120),Z5549,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6898,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z599,Z4408,Z599,Z599⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5133 u20 20) u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7403 u98 98),(R u65 Z29 65)⟩,⟨Z778,(R (R Z4771 u76 76) u96 96),Z778,Z778⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨(R Z2585 u54 54),(R Z6418 u98 98),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z292,Z3858,(R (R Z7695 u28 28) u52 52),Z292⟩,⟨Z1046,(R (R Z4911 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1965,(R Z5441 u96 96),Z1965,Z1965⟩,⟨(R u56 Z2826 56),Z6782,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4163 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R (R (R Z5060 u20 20) u84 84) u96 96),Z1184,Z1184⟩,⟨Z2136,(R Z5613 u96 96),Z2136,Z2136⟩,⟨(R u127 Z3246 127),Z6939,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z649,Z4472,Z649,Z649⟩,⟨Z1481,(R (R Z5166 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2396,Z5777,Z2396,Z2396⟩,⟨Z3456,Z7160,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7457 u108 108),(R u1 Z45 1)⟩,⟨(R u1 Z819 1),(R Z4801 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1827,(R (R Z5327 u90 90) u96 96),Z1827,Z1827⟩,⟨Z2645,Z6513,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R (R Z7759 u28 28) u108 108),(R u7 Z314 7)⟩,⟨Z1077,(R Z4940 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2935 57),(R Z6843 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z462,Z4239,Z462,Z462⟩,⟨(R u57 Z1250 57),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5657,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3323,(R Z6996 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z682,Z4559,Z682,Z682⟩,⟨Z1555,(R Z5200 u90 90),Z1555,Z1555⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5855,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3750,(R Z7508 u108 108),Z159⟩,⟨Z882,(R Z4838 u76 76),Z882,Z882⟩,⟨Z1874,(R Z5355 u90 90),Z1874,Z1874⟩,⟨(R Z2713 u120 120),Z6650,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4019 u76 76),(R (R Z7815 u52 52) u98 98),(R u71 Z331 71)⟩,⟨Z1116,Z4977,Z1116,Z1116⟩,⟨(R u56 Z2042 56),(R Z5510 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4323,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),(R (R Z5108 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u43 43),Z5688,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3376,(R Z7060 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z703,Z4659,Z703,Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5235 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z6062 u28 28),Z2484,Z2484⟩,⟨Z3564,(R Z7297 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z7364,(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5269,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6329,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3805,(R Z7607 u98 98),Z247⟩,⟨Z961,(R Z4881 u76 76),Z961,Z961⟩,⟨Z1928,(R Z5395 u90 90),Z1928,Z1928⟩,⟨(R Z2766 u125 125),(R Z6744 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4131 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5016,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5591 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3200 126),Z6919,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z618,(R Z4431 u96 96),Z618,Z618⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5140 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2346 u125 125),Z5745,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3433,(R Z7118 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨Z783,(R Z4776 u76 76),Z783,Z783⟩,⟨(R u107 Z1793 107),Z5299,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2607 u98 98),Z6446,(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨Z296,Z3862,(R Z7714 u108 108),Z296⟩,⟨Z1054,(R (R Z4916 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1973 u98 98),Z5447,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u127 Z2862 127),Z6787,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4176 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R (R Z5065 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5628 u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6954,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z653,Z4485,Z653,Z653⟩,⟨Z1490,(R (R Z5172 u20 20) u84 84),Z1490,Z1490⟩,⟨(R (R Z2422 u43 43) u63 63),Z5818,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3471,Z7173,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7467 u98 98),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R Z4808 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z5338 u90 90),Z1836,Z1836⟩,⟨Z2652,(R (R Z6538 u28 28) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),(R Z3976 u76 76),(R (R Z7766 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R Z1097 u30 30),(R Z4945 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),Z5483,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R Z6856 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4264 u90 90) u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z5664,Z2253,Z2253⟩,⟨Z3333,(R Z7023 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z686,Z4575,Z686,Z686⟩,⟨Z1590,(R Z5206 u90 90),Z1590,Z1590⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5978,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3524,Z7222,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,(R Z7525 u28 28),(R Z165 u20 20)⟩,⟨Z897,(R Z4843 u76 76),Z897,Z897⟩,⟨Z1894,(R Z5361 u90 90),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),Z6686,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4051 u20 20) u84 84),(R (R Z7828 u52 52) u108 108),(R u7 Z335 7)⟩,⟨Z1123,(R Z4985 u96 96),Z1123,Z1123⟩,⟨Z2052,(R Z5519 u96 96),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,Z4332,Z547,Z547⟩,⟨Z1370,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨Z2313,Z5694,Z2313,Z2313⟩,⟨Z3384,Z7070,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4679,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5241 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,(R Z6094 u52 52),Z2500,Z2500⟩,⟨Z3570,Z7301,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7383,(R u65 Z20 65)⟩,⟨Z758,(R (R (R Z4758 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1735,Z5273,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3827,(R Z7639 u108 108),Z270⟩,⟨(R Z968 u84 84),(R Z4887 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5406 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6755,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4144 u20 20) u84 84),Z386,Z386⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z5596 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),Z6925,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,(R Z4443 u96 96),Z628,Z628⟩,⟨Z1461,(R (R Z5146 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z5763,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z7133 u28 28) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7440 u108 108),(R u1 Z37 1)⟩,⟨(R Z806 u76 76),(R (R Z4787 u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u107 Z1808 107),(R (R Z5314 u90 90) u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2612 u98 98),Z6473,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u7 Z303 7),Z3868,(R (R Z7743 u28 28) u98 98),(R u7 Z303 7)⟩,⟨Z1064,(R Z4924 u96 96),Z1064,Z1064⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨(R u127 Z2869 127),(R Z6802 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z446,Z4211,Z446,Z446⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5069 u20 20) u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5634 u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6972 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z673 u30 30),Z4492,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1498 u125 125),(R (R Z5181 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5826,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3489,Z7188,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3729,Z7480,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4816 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R (R Z5344 u90 90) u96 96),Z1863,Z1863⟩,⟨(R Z2661 u123 123),Z6582,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7798 u98 98),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4952,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5490,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6864,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4283 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5094 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2257,Z5668,Z2257,Z2257⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩,⟨⟨Z692,Z4627,Z692,Z692⟩,⟨(R u127 Z1595 127),Z5214,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2461,Z6002,Z2461,Z2461⟩,⟨Z3530,(R (R Z7253 u28 28) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3760,Z7572,(R Z190 u84 84)⟩,⟨(R Z913 u84 84),(R Z4852 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,(R Z5367 u90 90),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6715,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4067,(R (R Z7844 u52 52) u108 108),(R u7 Z339 7)⟩,⟨Z1127,Z4994,Z1127,Z1127⟩,⟨Z2067,Z5525,Z2067,Z2067⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4361,Z553,Z553⟩,⟨Z1378,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z5703,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R Z7074 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4734 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5248,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2504,(R Z6130 u28 28),Z2504,Z2504⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7336,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4743 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,Z5254,Z1717,Z1717⟩,⟨(R u57 Z2512 57),Z6214,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R Z4862 u76 76),Z935,Z935⟩,⟨Z1919,(R Z5375 u90 90),Z1919,Z1919⟩,⟨Z2748,(R Z6727 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z4104,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5002,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u120 120),Z5540,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6895,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z564,Z4391,Z564,Z564⟩,⟨(R Z1390 u123 123),(R (R Z5130 u20 20) u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2332,Z5715,Z2332,Z2332⟩,⟨Z3420,Z7083,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7398,(R u65 Z26 65)⟩,⟨Z774,(R (R (R Z4764 u20 20) u76 76) u84 84),Z774,Z774⟩,⟨Z1768,Z5288,Z1768,Z1768⟩,⟨Z2570,Z6406,Z2570,Z2570⟩⟩,⟨⟨Z289,Z3833,(R (R Z7689 u28 28) u98 98),Z289⟩,⟨Z1038,(R (R Z4907 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1954,(R Z5435 u96 96),Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z6773,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4160 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5610 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3209 126),Z6934,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z644,(R Z4463 u96 96),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5153 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z5772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7448 u28 28),(R u1 Z42 1)⟩,⟨Z811,(R (R Z4793 u76 76) u90 90),Z811,Z811⟩,⟨Z1822,(R Z5320 u90 90),Z1822,Z1822⟩,⟨Z2640,(R Z6502 u98 98),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z3877,(R (R Z7752 u28 28) u52 52),(R u7 Z309 7)⟩,⟨Z1074,Z4935,Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z5465,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6835 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨(R u57 Z1244 57),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),Z5653,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z6988 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z679,Z4539,Z679,Z679⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5196 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u107 Z2434 107),Z5843,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3503,(R Z7194 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,(R Z7504 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R (R Z4830 u76 76) u96 96),Z869,Z869⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5350 u90 90) u96 96),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2695,(R Z6626 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),(R Z4007 u76 76),(R (R Z7808 u98 98) u108 108),(R u71 Z328 71)⟩,⟨Z1112,(R Z4966 u96 96),Z1112,Z1112⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6871,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4308 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1352,(R (R Z5103 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2262,Z5683,Z2262,Z2262⟩,⟨Z3372,Z7053,Z3372,Z3372⟩⟩,⟨⟨Z700,Z4644,Z700,Z700⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5223,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6030,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3548,Z7284,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7340,(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4749 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5263,Z1724,Z1724⟩,⟨(R u57 Z2525 57),Z6305,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z4876 u76 76),Z943,Z943⟩,⟨Z1923,(R Z5380 u90 90),Z1923,Z1923⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4123 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5013,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5587 u96 96),Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6899 u52 52),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z606,Z4416,Z606,Z606⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5134 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2342 u125 125),Z5734,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z7102,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7405,(R u65 Z30 65)⟩,⟨Z779,(R Z4772 u76 76),Z779,Z779⟩,⟨(R Z1789 u43 43),Z5294,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6422,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z293,Z3859,(R Z7696 u28 28),Z293⟩,⟨Z1049,(R (R Z4913 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1966,Z5443,Z1966,Z1966⟩,⟨(R u56 Z2828 56),(R Z6783 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4168 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1191 56),(R (R Z5061 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,(R Z5615 u96 96),Z2145,Z2145⟩,⟨(R u127 Z3247 127),Z6940,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z650,Z4473,Z650,Z650⟩,⟨Z1484,(R (R Z5167 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2401,Z5781,Z2401,Z2401⟩,⟨Z3458,(R Z7163 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R Z7463 u98 98),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R Z4802 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z5330 u90 90),Z1829,Z1829⟩,⟨Z2646,Z6514,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z315 7),Z3898,(R (R Z7761 u28 28) u52 52),(R u7 Z315 7)⟩,⟨Z1079,(R Z4941 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5469,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z464,Z4247,Z464,Z464⟩,⟨(R u57 Z1251 57),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5658,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3326,(R (R Z6999 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z683,Z4561,Z683,Z683⟩,⟨Z1574,(R Z5201 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2440 107),Z5858,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z7210,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3752,(R Z7512 u28 28),(R Z162 u20 20)⟩,⟨Z884,(R Z4839 u76 76),Z884,Z884⟩,⟨Z1879,(R Z5356 u90 90),Z1879,Z1879⟩,⟨(R (R Z2714 u84 84) u120 120),Z6653,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4027 u76 76),(R (R Z7817 u52 52) u98 98),(R u71 Z332 71)⟩,⟨Z1118,(R Z4979 u96 96),Z1118,Z1118⟩,⟨(R u56 Z2044 56),(R Z5511 u96 96),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6879 u52 52) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4327,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1365 u28 28),(R (R Z5113 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2268,Z5689,Z2268,Z2268⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨Z704,Z4665,Z704,Z704⟩,⟨Z1659,(R Z5236 u96 96),Z1659,Z1659⟩,⟨Z2488,Z6074,Z2488,Z2488⟩,⟨Z3566,Z7298,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R (R Z7375 u52 52) u98 98),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1730,Z5270,Z1730,Z1730⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3806,(R Z7623 u108 108),Z267⟩,⟨(R Z964 u84 84),(R Z4883 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z5398 u90 90),Z1931,Z1931⟩,⟨(R Z2767 u125 125),Z6749,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5017,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z5592 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,(R Z4438 u96 96),Z620,Z620⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5141 u20 20) u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2347 u125 125),Z5748,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,Z7123,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7418,(R u65 Z34 65)⟩,⟨Z788,(R Z4777 u76 76),Z788,Z788⟩,⟨(R u107 Z1796 107),Z5305,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2608,Z6450,Z2608,Z2608⟩⟩,⟨⟨Z297,Z3863,(R Z7723 u108 108),Z297⟩,⟨Z1056,(R (R Z4919 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨(R u127 Z2865 127),Z6788,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4183 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5066 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2161 u46 46),(R Z5630 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z6955 u108 108),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z654,Z4487,Z654,Z654⟩,⟨(R Z1495 u125 125),(R (R Z5173 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2423 u43 43),Z5819,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,Z7176,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7473,(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R Z4809 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R (R Z5340 u90 90) u96 96),Z1850,Z1850⟩,⟨Z2655,(R Z6542 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R Z7768 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4946 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5484,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),(R Z6857 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4265 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5665,Z2254,Z2254⟩,⟨Z3335,Z7024,Z3335,Z3335⟩⟩,⟨⟨Z687,Z4581,Z687,Z687⟩,⟨Z1591,Z5210,Z1591,Z1591⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5986,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3525,Z7232,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3757,(R Z7530 u28 28),(R Z166 u20 20)⟩,⟨Z909,(R Z4844 u76 76),Z909,Z909⟩,⟨Z1895,(R Z5363 u90 90),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6702 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4059 u90 90),Z7834,(R u7 Z336 7)⟩,⟨Z1124,(R Z4987 u96 96),Z1124,Z1124⟩,⟨Z2057,Z5521,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4339,Z548,Z548⟩,⟨Z1372,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z5696,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z7071,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4701,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R Z5243 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2501 u108 108),Z6098,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7384 u108 108),(R u65 Z21 65)⟩,⟨Z761,(R (R (R Z4760 u20 20) u76 76) u84 84),Z761,Z761⟩,⟨Z1736,Z5275,Z1736,Z1736⟩,⟨(R u121 Z2550 121),Z6382,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z271,Z3828,(R (R Z7650 u28 28) u52 52),Z271⟩,⟨Z969,(R Z4892 u76 76),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5413 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6759,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,(R (R Z4147 u20 20) u84 84),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5598 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,(R Z4444 u96 96),Z629,Z629⟩,⟨Z1464,(R (R Z5149 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z5766,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R (R Z7135 u28 28) u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7444 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4788 u76 76) u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1814,(R Z5315 u90 90),Z1814,Z1814⟩,⟨Z2613,(R Z6486 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3873,(R (R (R Z7744 u28 28) u98 98) u108 108),(R u7 Z304 7)⟩,⟨Z1067,Z4927,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z5454,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u120 120),(R Z6808 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z450,Z4213,Z450,Z450⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5071 u20 20) u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2187 u98 98),(R Z5636 u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6975,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4505,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R (R Z5185 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5833,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3732,(R (R Z7484 u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z4819 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5345 u90 90) u96 96),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2663 u123 123),(R Z6594 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3983 u76 76),(R (R Z7799 u98 98) u108 108),(R u71 Z324 71)⟩,⟨Z1103,Z4956,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6865 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4291 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5095 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2258,Z5670,Z2258,Z2258⟩,⟨Z3353,(R Z7043 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z693,Z4632,Z693,Z693⟩,⟨(R u127 Z1597 127),Z5215,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3531,(R (R Z7255 u28 28) u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3762,(R Z7578 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4853 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1903,(R Z5368 u90 90),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z6716,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4071 u96 96),(R Z7845 u108 108),(R u7 Z340 7)⟩,⟨Z1128,Z4995,Z1128,Z1128⟩,⟨Z2069,Z5526,Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1379,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1379,Z1379⟩,⟨Z2323,Z5709,Z2323,Z2323⟩,⟨Z3412,Z7075,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4735 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5250,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),Z6149,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3593,Z7326,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38426 ok38426)
